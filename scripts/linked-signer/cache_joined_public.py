"""Carry a public immutable cache call across the linked parallel signer."""
from dataclasses import dataclass

from cache_public_digest import replay as replay_digest
from wots_chains import KEY,RESULT,RETURN,STACK,agrees,angr,blob,c,integer,load,put,require,return_call,unsigned,wrbytes


@dataclass
class PublicCall:
    start: int
    end: int
    stack: int
    saved: dict
    digest: int
    capacity: object
    generated_top: tuple
    eager_subtrees: tuple

    def finish(self,env,t,signature,size,parts,shake_fors_count,layer_height):
        free = env.fun(b'___rust_dealloc',b'___rustc')[0]
        freed = False
        def access(st,event):
            at = integer(st,getattr(st.inspect,event+'_address'))
            width = integer(st,getattr(st.inspect,event+'_length'))
            require(STACK<=at and at+width<=self.stack or RESULT<=at and at+width<=RESULT+24,
                    'public continuation escaped its frame or return descriptor')
        guards = []
        for event in ('mem_read','mem_write'):
            bp = t.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:access(st,e))
            guards.append((event,bp))
        for _ in range(24):
            if t.addr==RETURN:
                require(freed,'public signing leaked its digest')
                for event,bp in guards:
                    t.inspect.remove_breakpoint(event,bp=bp)
                agrees(t,t.regs.sp,self.stack,'public signature return SP')
                for name,value in self.saved.items():
                    agrees(t,getattr(t.regs,name),value,'public signature return '+name)
                for j,value in enumerate((size,signature,size)):
                    agrees(t,unsigned(t,RESULT+8*j),value,'joined public signature descriptor')
                instantiate = None
                if shake_fors_count:
                    bound = env.wots_leaf_calls.keys() | env.fors_child_calls.keys() | env.shake_absorbs.keys()
                    instantiate = env.packed_lanes.public_return(t,bound)
                offset = 0
                for position,part in enumerate(parts):
                    length = part.size()//8
                    actual = load(t,signature+offset,length)
                    agrees(t,actual,part,'joined public signature bytes')
                    if instantiate is not None:
                        layer_offset = position-(1+shake_fors_count)
                        wots = layer_offset>=0 and layer_offset%(layer_height+1)==0
                        if wots:
                            require(length==env.n*(2*env.n+3),'incorrect public WOTS extent')
                            for i in range(0,length,env.n):
                                instantiate(actual.get_bytes(i,env.n),part.get_bytes(i,env.n),required=True)
                        else:
                            instantiate(actual,part,required=position<=shake_fors_count)
                    offset += length
                require(offset==size,'incomplete public signature readback')
                return
            if t.addr==free:
                require(not freed and self.digest!=signature,'wrong public digest ownership')
                for j,arg in enumerate((self.digest,self.capacity,1)):
                    agrees(t,getattr(t.regs,f'x{j}'),arg,'public digest release after signing')
                freed = True
                return_call(t)
            else:
                require(self.start<=t.addr<self.end,'public signature missed its caller continuation')
                nx = env.project.factory.successors(t)
                require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'ambiguous public return')
                t = nx.flat_successors[0]
        raise ValueError('public signature did not return')


def enter(env,geometry,shake,hit,signer,params,dig,top,sub,secret,public,randomizer,digest,cache_root,*,fresh_key=False):
    n = env.n
    h,d,hp,a,k = geometry
    m = digest.size()//8
    cache,key,msg,ctx,rnd,entries = [KEY+0xb00000+i*65536 for i in range(6)]
    wrapper,end = env.fun(f'12TopTreeCacheKj{n:x}_E4signB4_'.encode(),b'5cache')
    compatibility,compat_end = env.fun(f'12TopTreeCacheKj{n:x}_E17assert_compatibleB4_'.encode(),b'5cache')
    pure = env.fun(f'11pure_digestKj{n:x}_EB6_'.encode(),b'9shake_ops' if shake else b'8sha2_ops')[0]
    first = int.from_bytes(env.image.read(b'__text',wrapper,4),'little')
    require(first&0xffc003ff==0xd10003ff,'public frame is not a fixed SP subtraction')
    stack = STACK+((first>>10)&4095)
    t = env.blank(wrapper)
    prf = blob('joined_sk_prf',n)
    eager_subtrees = ()
    if fresh_key:
        from cache_keygen import verify as generate
        require(shake and hp<4,'unsupported generated cache session')
        generation = generate(env,d,hp,generated=(params,cache,key,top,c.Concat(secret,prf,public),m,geometry))
        if hit:
            from cache_precompute import verify as warm
            generation = warm(env,d,hp,True,build_rows=True,generated=(generation,params,cache,key,top,entries))
            eager_subtrees = tuple((integer(generation,unsigned(generation,entries+32*j+8)),row)
                                   for j,row in enumerate(generation.globals['eager_rows']))
        t = env.next_public_call(wrapper,generation)
    t.regs.sp = stack
    saved = {name:getattr(t.regs,name) for name in
             (*(f'x{i}' for i in range(18,31)),*(f'd{i}' for i in range(8,16)))}
    msglen = blob('joined_public_message_length',8)
    if shake:
        t.add_constraints(c.ULT(msglen,1<<63))
    ctxlen = blob('joined_public_context_length',1).zero_extend(56)
    for j,v in enumerate((cache,params,msg,msglen,ctx,ctxlen,key,4*n)):
        setattr(t.regs,f'x{j}',v)
    t.regs.x8 = RESULT
    put(t,stack,rnd,8)
    keys = (secret,prf,public,load(t,key+3*n,n) if fresh_key else blob('joined_pk_root',n))
    nodes = (2<<hp)-1
    generated_top = tuple(load(t,top+i*n,n) for i in range(nodes)) if fresh_key else ()
    if generated_top:
        agrees(t,keys[3],generated_top[-1],'generated secret key root differs from its top tree')
    for off,width,value in ((0,8,n),(8,8,m),*((16+4*j,4,v) for j,v in enumerate(geometry))):
        if fresh_key:
            agrees(t,unsigned(t,params+off,width),value,'keygen changed the signing parameter record')
        else:
            put(t,params+off,value,width)
    if not fresh_key:
        wrbytes(t,key,c.Concat(*keys))
        cache_length = 1 if hit else c.BVS('public_cache_length',1).zero_extend(63)
        for off,v in ((0,nodes),(8,top),(16,nodes),(24,1),(32,entries),(40,cache_length)):
            put(t,cache+off,v,8)
        wrbytes(t,cache+48,public)
        put(t,cache+56+n,hp,4)
        put(t,cache+60+n,d,4)
        put(t,cache+n+64,int(shake),1)
        wrbytes(t,top+(nodes-1)*n,keys[3])
        wrbytes(t,sub+(nodes-1)*n,cache_root)
        for off,v in ((0,nodes),(8,sub),(16,nodes)):
            put(t,entries+off,v,8)
    md = (k*a+7)//8
    stage = 0
    # Successful allocations are disjoint; a digest Vec may have spare capacity.
    cap = m if shake else blob('joined_public_digest_capacity',8)
    if not shake:
        t.add_constraints(c.UGE(cap,m),c.ULE(cap,65536))
    def access(st,event):
        addr = getattr(st.inspect,event+'_address')
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        width = integer(st,size)
        at = integer(st,addr)
        in_compat = compatibility<=st.addr<compat_end
        ranges = [(integer(st,st.regs.sp),STACK)] if in_compat else [(STACK,stack)]
        if in_compat and event=='mem_read':
            ranges.append((top+(nodes-1)*n,top+nodes*n))
        table_length = len(eager_subtrees) or 1
        if event=='mem_read' and stage==2 and entries<=at<entries+32*table_length:
            agrees(st,st.memory.load(cache+40,8,endness='Iend_LE',inspect=False),table_length,'public lookup table length')
            row = entries+32*((at-entries)//32)
            ranges.append((row+8,row+32))
        if event=='mem_read':
            ranges += [(stack,stack+8),(cache,cache+n+65),(params,params+36),(key,key+4*n),(dig,dig+m)]
        require(any(lo<=at and at+width<=hi for lo,hi in ranges),'public signing accessed outside live inputs')
    def guard_wrapper(st):
        return [(ev,st.inspect.b(ev,when=angr.BP_BEFORE,action=lambda t,e=ev:access(t,e)))
                for ev in ('mem_read','mem_write')]
    guards = guard_wrapper(t)
    pending,ends = [],[]
    for _ in range(240):
        if t.addr==compatibility:
            require(stage==0,'public signer repeated compatibility')
            for j,arg in enumerate((cache,params,key,4*n)):
                agrees(t,getattr(t.regs,f'x{j}'),arg,'joined public compatibility arguments')
            from cache_compatible import replay_matching
            t = replay_matching(env,t,compatibility,compat_end)
            stage = 1
        elif t.addr==pure:
            require(stage==1,'public digest bypassed cache compatibility')
            for j,arg in ((0,params),(4,rnd),(5,ctx),(6,ctxlen),(7,msg)):
                agrees(t,getattr(t.regs,f'x{j}'),arg,'joined public digest arguments')
            agrees(t,unsigned(t,t.regs.sp),msglen,'public digest message length')
            for j in (1,2,3):
                agrees(t,load(t,getattr(t.regs,f'x{j}'),n),keys[j],'public digest key component')
            out = integer(t,t.regs.x8)
            require(STACK<=out and out+n+24<=stack,'digest output outside public frame')
            for event,bp in guards:
                t.inspect.remove_breakpoint(event,bp=bp)
            t = replay_digest(env,t,shake,m,KEY+0xbc0000,dig,cap,randomizer,digest)
            randomizer = t.globals['public_randomizer']
            # The wrapper guard forbids reading the entry before this point.
            # Select the hit/miss fixture using the bytes returned by pure_digest.
            digest = load(t,dig,m)
            if shake:
                require(len(digest.variables)==1 and digest.variables<=env.packed_lanes.definitions.keys(),
                        'public SHAKE digest lacks a final permutation')
            tree = digest.get_bytes(md,(h-hp+7)//8)[h-hp-1:0].zero_extend(64-h+hp)
            target = c.LShR(tree,(d-2)*hp)
            if not fresh_key:
                put(t,entries+24,target if hit else target^1,8)
            guards = guard_wrapper(t)
            stage = 2
            domain = t.copy()
            if eager_subtrees:
                agrees(t,c.ULT(target,len(eager_subtrees)),True,'digest exceeds the precomputed table')
                for idx in range(len(eager_subtrees)):
                    case = t.copy()
                    case.add_constraints(target==idx)
                    require(case.solver.satisfiable(),'unreachable eager cache index')
                    pending.append(case)
                t = pending.pop()
        elif t.addr==signer:
            require(stage==2,'public signer bypassed original digest')
            for j,arg in ((0,params),(4,dig),(5,m),(6,top),(7,nodes)):
                agrees(t,getattr(t.regs,f'x{j}'),arg,'public signer arguments')
            agrees(t,t.regs.sp,STACK,'public call frame at signing')
            selected = eager_subtrees[integer(t,target)][0] if eager_subtrees else sub if hit else 0
            agrees(t,unsigned(t,STACK),selected,'public selected subtree')
            if hit:
                agrees(t,unsigned(t,STACK+8),nodes,'public selected subtree size')
            for j,v in enumerate((secret,public,randomizer),1):
                agrees(t,load(t,getattr(t.regs,f'x{j}'),n),v,'public signer input bytes')
            for event,bp in guards:
                t.inspect.remove_breakpoint(event,bp=bp)
            ends.append(t)
            if pending:
                t = pending.pop()
                continue
            paths = [c.And(*st.solver.constraints) for st in ends]
            covered = c.Or(*paths)
            require(not domain.solver.satisfiable(extra_constraints=[~covered]),'public lookup excluded a digest')
            if len(ends)>1:
                from angr.state_plugins.sim_action_object import SimActionObject
                for i,guard in enumerate(paths):
                    require(not domain.solver.satisfiable(extra_constraints=[guard,c.Or(*paths[:i])]),
                            'overlapping public cache lookup outcomes')
                t,_,_ = ends[0].merge(*ends[1:],merge_conditions=[[SimActionObject(g)] for g in paths])
            # Registers and memory select their values by the actual guards.
            # Prove both implications before restoring the original input domain.
            original = c.And(*domain.solver.constraints)
            merged = c.And(*t.solver.constraints)
            require(not domain.solver.satisfiable(extra_constraints=[~merged]) and
                    not t.solver.satisfiable(extra_constraints=[~original]),'public lookup changed its domain')
            t.solver.reload_solver(list(domain.solver.constraints))
            return t,PublicCall(wrapper,end,stack,saved,dig,cap,generated_top,eager_subtrees)
        else:
            require(wrapper<=t.addr<end,'unexpected callee before public signing')
            nx = env.project.factory.successors(t)
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved public signing prefix')
            if len(nx.flat_successors)>1:
                require(stage==2,'unexpected branch before subtree lookup')
                pending.extend(nx.flat_successors[1:])
            t = nx.flat_successors[0]
    raise ValueError('public wrapper missed the signer')
