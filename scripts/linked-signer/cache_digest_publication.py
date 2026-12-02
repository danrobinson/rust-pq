"""Follow the pinned initializer, backend and indirect digest callback in one machine state."""
from dataclasses import dataclass

from wots_chains import KEY, RETURN, STACK, agrees, angr, blob, c, integer, load, put, require, unsigned, wrbytes


@dataclass(frozen=True)
class FreshPublication:
    """Effects and input domain of one successfully checked linked initializer."""
    image: object
    width: int
    setter: int
    stack_size: int
    method_slots: tuple
    inputs: tuple
    domain: tuple
    sites: tuple
    writes: tuple
    flag_updates: tuple
    returned_tag: object
    returned_digest: object

    def apply(self, env, state, destination, option, expected, old_flag):
        require(env.image is self.image and env.n == self.width and state.addr == self.setter,
                'worker publication contract does not match the linked call')
        agrees(state,old_flag,3,'fresh publication flag at entry')
        agrees(state,state.regs.x0,destination,'worker publication address')
        agrees(state,state.regs.x1,option,'worker publication option')
        agrees(state,unsigned(state,option,1),1,'worker option presence')
        digest = load(state,option+1,self.width)
        agrees(state,digest,expected,'worker publication payload')
        values = (state.regs.x0,state.regs.x1,state.regs.sp,digest)
        substitution = {key.hash():value for key,value in zip(self.inputs,values,strict=True)}
        def instantiate(expr):
            return c.replace_dict(expr,substitution)
        agrees(state,c.And(*(instantiate(expr) for expr in self.domain)),True,
               'worker arguments outside verified initializer domain')
        # Only the option tag changes in the caller frame. Cell effects
        # retain their physical address and instruction order across the call.
        put(state,option,instantiate(self.returned_tag),1)
        updates = tuple((pc,word,instantiate(address),instantiate(before),instantiate(after))
                        for pc,word,address,before,after in self.flag_updates)
        return (destination,updates,instantiate(self.returned_digest),
                tuple((site,destination+offset,instantiate(data)) for site,offset,data in self.writes))


    def check_effects(self,env,t,effects,destination,expected_digest):
        at,updates,digest,writes = effects
        n = self.width
        agrees(t,at,destination,'returned worker cell')
        require(len(updates)==2,'wrong number of worker flag updates')
        for update,(opcode,old,new) in zip(updates,((0xc8ea7e69,3,1),(0xf8e88268,1,0)),strict=True):
            site,word,address,observed,written = update
            require(word==opcode and env.image.read(b'__text',site,4)==word.to_bytes(4,'little'),
                    'worker flag instruction')
            agrees(t,address,destination+(0 if n==24 else n),'worker flag update address')
            agrees(t,observed,old,'worker flag read half')
            agrees(t,written,new,'worker flag write half')
        agrees(t,digest,expected_digest,'returned worker digest')
        require(tuple(site for site,_,_ in writes)==self.sites,'worker callback instruction order')
        covered = set()
        for _,addr,data in writes:
            offset = integer(t,addr-at-(8 if n==24 else 0))
            width = data.size()//8
            lanes = set(range(offset,offset+width))
            require(0<=offset and offset+width<=n and not covered & lanes,'worker store footprint')
            agrees(t,data,expected_digest.get_bytes(offset,width),'worker stored digest bytes')
            covered.update(lanes)
        require(len(covered)==n,'incomplete worker digest publication')


def verify(env, setter, backend, callback, rebases, stores, fresh):
    n = env.n
    cell, option = KEY+0x1140000, KEY+0x1141000
    flag = cell if n == 24 else cell+n
    payload = cell+8 if n == 24 else cell
    s = env.blank(setter)
    # Keep machine pointers symbolic. The backing addresses below are keys
    # for three disjoint live objects. On every access prove the effective
    # address equals the symbolic base plus the chosen backing offset.
    cell_ptr, option_ptr, stack_ptr = [blob(name,8) for name in ('once_cell','once_option','once_sp')]
    s.regs.x0, s.regs.x1, s.regs.sp = cell_ptr, option_ptr, stack_ptr
    stack_size = 208 if fresh else 0  # 64-byte initializer, 128-byte backend, 16-byte callback
    regions = [(cell_ptr,cell,n+8),(option_ptr,option,n+1)]
    if stack_size:
        regions.append((stack_ptr-stack_size,STACK-stack_size,stack_size))
    s.add_constraints(cell_ptr != 0, option_ptr != 0, cell_ptr % 8 == 0, stack_ptr % 16 == 0,
                      c.UGE(stack_ptr,stack_size))
    method_slots = [addr for addr,target in rebases.items() if target == callback]
    for idx,(base,_,size) in enumerate(regions):
        s.add_constraints(c.UGT(base+size,base))
        for start,length,_ in env.image.sections.values():
            if length:
                s.add_constraints(c.Or(c.ULE(base+size,start),c.UGE(base,start+length)))
        for addr in method_slots:
            s.add_constraints(c.Or(c.ULE(base+size,addr),c.UGE(base,addr+8)))
        for other,_,length in regions[:idx]:
            s.add_constraints(c.Or(c.ULE(base+size,other),c.ULE(other+length,base)))
    require(s.solver.satisfiable(),'inconsistent publication placement constraints')

    def stack_key(st, ptr):
        return STACK-integer(st,stack_ptr-ptr)

    def backing(st, expr, size):
        sample = expr
        for sym,at in ((cell_ptr,cell),(option_ptr,option),(stack_ptr,STACK)):
            sample = c.replace(sample,sym,c.BVV(at,64))
        at = integer(st,sample)
        for base,start,length in regions:
            if start <= at and at+size <= start+length:
                agrees(st,expr,base+at-start,'publication effective address')
                return at
        require(slot is not None and at == slot and size == 8,'unrecognized publication address')
        agrees(st,expr,slot,'resolved vtable slot address')
        return at

    incoming, original = blob('once_digest_input',n), blob('once_original_payload',n)
    put(s,flag,3 if fresh else 0,8)
    put(s,option,1,1)
    wrbytes(s,option+1,incoming)
    wrbytes(s,payload,original)
    saved = [(reg,getattr(s.regs,reg)) for reg in
             [*(f'x{i}' for i in range(18,31)),*(f'd{i}' for i in range(8,16))]]
    phase = 'entry'
    writes = []
    store_bytes = []
    flag_updates = []
    slot = None
    capture = None
    backend_calls = 0
    executing = False
    route_pc = None
    entry_state = s.copy()
    initial_constraints = set(s.solver.constraints)

    def access(st, event):
        if not executing:
            return
        expr = getattr(st.inspect,event+'_address')
        length = getattr(st.inspect,event+'_length')
        if length is None:
            length = getattr(st.inspect,event+'_expr').size()//8
        at = backing(st,expr,length)
        setattr(st.inspect,event+'_address',c.BVV(at,64))
        floor = stack_key(st,st.regs.sp)
        require(STACK-stack_size <= floor <= STACK,'publication stack extent')
        spans = [(floor,STACK)]
        if event == 'mem_read':
            spans += [(option,option+1+n),(flag,flag+8)]
            if slot is not None:
                spans.append((slot,slot+8))
        else:
            if phase == 'callback':
                spans += [(option,option+1),(payload,payload+n)]
                if payload <= at < payload+n:
                    agrees(st,st.inspect.mem_write_expr,incoming.get_bytes(at-payload,length).reversed,
                           'callback register bytes at store')
                    part = writes[-1][0][1]+1 if writes and writes[-1][0][0] == st.addr else 0
                    site = (st.addr,part)
                    writes.append((site,at-payload,length))
                    word = int.from_bytes(env.image.read(b'__text',st.addr,4),'little')
                    store_bytes.append(((site,word),at-cell,st.inspect.mem_write_expr.reversed))
        require(any(lo <= at and at+length <= hi for lo,hi in spans),
                f'digest publication {event} outside live storage at {st.addr:#x}')

    # Only native instruction accesses enter the write trace.
    for event in ('mem_read','mem_write'):
        s.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:access(st,e))
    for _ in range(220):
        pc = s.addr
        if pc == RETURN:
            require(phase == ('published' if fresh else 'observed') and backend_calls == int(fresh),
                    'initializer returned without the expected publication')
            agrees(s,unsigned(s,flag),0,'returned Once flag')
            agrees(s,unsigned(s,option,1),0 if fresh else 1,'returned digest option tag')
            agrees(s,load(s,option+1,n),incoming,'caller input bytes')
            agrees(s,load(s,payload,n),incoming if fresh else original,'returned digest bytes')
            agrees(s,s.regs.sp,stack_ptr,'initializer return stack')
            for reg,v in saved:
                agrees(s,getattr(s.regs,reg),v,'initializer return '+reg)
            require(writes == (stores if fresh else []),'callback store PCs, addresses or widths changed')
            for condition in set(s.solver.constraints)-initial_constraints:
                require(not entry_state.solver.satisfiable(extra_constraints=[c.Not(condition)]),
                        'normal path excluded an admissible input')
            if not fresh:
                return None
            contract = FreshPublication(env.image,n,setter,stack_size,tuple(method_slots),
                                        (cell_ptr,option_ptr,stack_ptr,incoming),tuple(initial_constraints),
                                        tuple((site,int.from_bytes(env.image.read(b'__text',site[0],4),'little'))
                                              for site,_,_ in stores),
                                        tuple(store_bytes),tuple(flag_updates),unsigned(s,option,1),load(s,payload,n))
            return (route_pc,slot-32),contract
        if pc == backend:
            require(phase == 'observed' and fresh and not backend_calls,'unexpected Once backend')
            backend_calls += 1
            agrees(s,s.regs.x0,cell_ptr+flag-cell,'initializer flag argument')
            agrees(s,s.regs.w1,1,'initializer force argument')
            closure_ptr = s.regs.x2
            closure = stack_key(s,closure_ptr)
            capture = stack_key(s,unsigned(s,closure))
            floor = stack_key(s,s.regs.sp)
            require(floor <= closure <= STACK-8 and floor <= capture <= STACK-24 and
                    (closure+8 <= capture or capture+24 <= closure),'initializer closure storage')
            agrees(s,unsigned(s,capture),option_ptr,'captured option')
            agrees(s,unsigned(s,capture+8),cell_ptr+payload-cell,'captured payload')
            scratch = stack_key(s,unsigned(s,capture+16))
            require(floor <= scratch < STACK and not capture <= scratch < capture+24 and
                    not closure <= scratch < closure+8,'initializer result byte storage')
            slot = integer(s,s.regs.x3)+32
            require(rebases.get(slot) == callback,'indirect callback rebase')
            put(s,slot,callback,8)
        if pc == callback:
            require(phase == 'claimed','indirect callback before claim')
            agrees(s,s.regs.x0,closure_ptr,'callback closure argument')
            agrees(s,unsigned(s,capture),option_ptr,'live option at callback')
            state = stack_key(s,s.regs.x1)
            require(stack_key(s,s.regs.sp) <= state and state+9 <= floor,'backend callback state extent')
            agrees(s,unsigned(s,state),0,'OnceState word at callback')
            agrees(s,unsigned(s,state+8,1),0,'OnceState poison byte at callback')
            phase = 'callback'
        w = int.from_bytes(env.image.read(b'__text',pc,4),'little')
        if w == 0xd63f0100:
            require(phase == 'claimed' and route_pc is None,'unexpected indirect call')
            agrees(s,s.regs.x8,callback,'backend indirect target')
            route_pc = pc-12
        # Single-owner full-width atomic operations on the captured live cell.
        if (w & 0xfffffc00 == 0xf8bfc000 or w & 0xffe00c00 == 0xd9400000):
            imm = 0 if w & 0xfffffc00 == 0xf8bfc000 else (w >> 12) & 511
            require(imm < 256 and phase in ('entry','observed'),'unexpected flag acquire')
            agrees(s,getattr(s.regs,f'x{(w>>5)&31}')+imm,cell_ptr+flag-cell,'acquire address')
            setattr(s.regs,f'x{w&31}',unsigned(s,flag))
            phase = 'observed'
        elif w == 0xc8ea7e69:
            require(backend_calls == 1 and phase == 'observed','misplaced claim')
            agrees(s,s.regs.x19,cell_ptr+flag-cell,'CASA address')
            agrees(s,s.regs.x10,unsigned(s,flag),'CASA compare')
            agrees(s,s.regs.x10,3,'CASA old value')
            agrees(s,s.regs.x9,1,'CASA desired value')
            flag_updates.append((pc,w,s.regs.x19,unsigned(s,flag),s.regs.x9))
            put(s,flag,s.regs.x9,8)
            phase = 'claimed'
        elif w == 0xf8e88268:
            require(phase == 'callback','release without callback')
            agrees(s,s.regs.x19,cell_ptr+flag-cell,'SWPAL address')
            agrees(s,s.regs.x8,0,'SWPAL release value')
            agrees(s,unsigned(s,flag),1,'SWPAL old value')
            agrees(s,load(s,payload,n),incoming,'digest before release')
            agrees(s,unsigned(s,capture),0,'consumed callback capture')
            flag_updates.append((pc,w,s.regs.x19,unsigned(s,flag),s.regs.x8))
            put(s,flag,s.regs.x8,8)
            s.regs.x8 = 1
            phase = 'published'
        else:
            executing = True
            nx = env.project.factory.successors(s,num_inst=1)
            executing = False
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,
                    f'unresolved digest initializer instruction at {pc:#x}')
            s = nx.flat_successors[0]
            continue
        s.regs.pc = pc+4
    raise ValueError('digest initializer did not return')
