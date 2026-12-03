"""Symbolically bound the cached caller's inline signature appends to its Vec."""
import angr
import claripy as c

from cell_drop import prove, walk
from image import require
from fors_output import loop_registers
from fors_recovery import RecoverySlice
from active_recovery import check_active_recovery
from cached_root import check_cached_root
from wots_inputs import check_wots_inputs
from layer_order import check_order
from layer_builder import check_builder
from height_inputs import check_heights
from cached_output import CachedRows
from xmss_output import AuthRows
from output_randomizer import argument_locations
from output_reserve import volatile_return


def check_digest_copy(s,width):
    # Independent symbolic bytes identify their source load even when the
    # compiler issues the high eight-byte load before the low vector load.
    sources = {}
    for addr,value,size in s.globals['source_reads']:
        for j in range(size):
            sources[c.simplify(value[8*j+7:8*j]).hash()] = (addr+j,value[8*j+7:8*j])
    require(len(sources)==width,'digest append did not read the full source')
    addresses = []
    for lane in range(width):
        byte = c.simplify(s.memory.load(0x60000000+lane,1,inspect=False))
        require(byte.hash() in sources,'signature byte did not originate in the input digest')
        addr,loaded = sources[byte.hash()]
        prove(s,byte==loaded,'signature byte differs from its source')
        addresses.append(addr)
    prove(s,c.And(*[addr==addresses[0]+i for i,addr in enumerate(addresses)]),
          'signature append reordered or duplicated source digest bytes')
    return addresses[0]


def append_writes(project, code, paths, predecessors, fp_offset, width, reserve, malloc_call, malloc, memcpy, edges, start, frame, diverging, names, xmss_header, pair_slot, fors_header):
    sp = c.BVS('caller_sp',64)
    scratch = 0x70000000
    guards = sorted(pc for pc in paths if code[pc].mnemonic=='cmp'
                    and code[pc].op_str.endswith(f', #{width-1:#x}'))
    require(len(guards)==6,'expected six digest append guards')
    cap_load = code[guards[1]-8]
    mem = cap_load.operands[-1].mem
    name = cap_load.reg_name(mem.base)
    require(name in ('sp','fp','x29') and not mem.index,'unrecognized signature Vec frame slot')
    header = mem.disp+(0 if name=='sp' else fp_offset)
    require(cap_load.mnemonic in ('ldr','ldur'),'append capacity is not a frame load')
    empty = code[malloc_call-20]
    size = code[malloc_call-8]
    require(empty.mnemonic=='cbz' and size.mnemonic=='mov' and size.op_str.startswith('x0, ')
            and size.op_str.split(', ')[1]==empty.op_str.split(',')[0],'unexpected output Vec allocation')
    capacity_reg = size.op_str.split(', ')[1]
    require(capacity_reg in {f'x{r}' for r in range(19,29)},'output capacity must survive malloc')
    guard = code[empty.address-24]
    require(guard.mnemonic=='tbz' and guard.operands[-1].imm==empty.address
            and set(predecessors[empty.address])=={guard.address},'output size bypasses its signed limit')
    for pc in range(empty.address+4,malloc_call+8,4):
        require(set(predecessors[pc])=={pc-4},'unchecked entry into output allocation')
    require(set(predecessors[empty.operands[-1].imm])=={empty.address},'unchecked zero-size output entry')
    st = project.factory.blank_state(addr=guard.address,add_options={
        angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
    allocation = c.BVS('requested_output_capacity',64)
    setattr(st.regs,capacity_reg,allocation)
    def at_malloc(s):
        prove(s,c.And(allocation!=0,c.ULE(allocation,(1<<63)-1),s.regs.x0==allocation,s.regs.x30==malloc_call+4,
                      getattr(s.regs,capacity_reg)==allocation),'wrong signature allocation')
    def bypass(s):
        prove(s,c.And(allocation==0,getattr(s.regs,capacity_reg)==0),'invalid empty signature allocation')
    def oversized(s):
        prove(s,c.UGT(allocation,(1<<63)-1),'representable output size took the overflow branch')
    def unexpected_access(_):
        raise ValueError('output allocator modified or read memory before malloc')
    for access in ('mem_read','mem_write'):
        st.inspect.b(access,when=angr.BP_BEFORE,action=unexpected_access)
    walk(project,st,{malloc:at_malloc,empty.operands[-1].imm:bypass,guard.address+4:oversized},25)
    copy, = [pc for pc in paths if code[pc].mnemonic=='bl' and code[pc].operands[0].imm==memcpy]
    sub, = [pc for pc in range(copy-48,copy,4) if code[pc].mnemonic=='sub'
            and code[pc].op_str.startswith('x8, x8, ')]
    amount_arg,source_arg = code[copy-4],code[copy-8]
    require(amount_arg.mnemonic==source_arg.mnemonic=='mov' and source_arg.op_str.startswith('x1, ')
            and amount_arg.op_str.startswith(('x2, ','w2, ')), 'unexpected copy argument setup')
    prefix = argument_locations(project,code,edges,predecessors,start,frame,fp_offset,
                                  {malloc_call+4,empty.operands[-1].imm},diverging,'x3')
    recovery = RecoverySlice(code,names,paths,guards[1]-20,width)
    result = set()
    transitions = {}
    layer_loops = []
    pair_origins = {}
    active_origins = {}
    for index,guard in enumerate([*guards,sub]):
        roots = [malloc_call+4,empty.operands[-1].imm] if index==0 else [guard-12]
        auth = AuthRows(project,code,paths,predecessors,guard-12,xmss_header,width) if index in (4,5) else None
        cached = CachedRows(project,code,paths,predecessors,guard-12,header,fp_offset,width) if index in (2,3) else None
        if auth or cached:
            layer_loops.append(auth or cached)
        if cached:
            for argument,source in zip(('x6','x7') if index==2 else (0,8),(cached.slot,cached.bound_location)):
                locations = argument_locations(project,code,edges,predecessors,start,frame,fp_offset,
                                               {cached.head},diverging,argument)
                require(source in locations[cached.head],
                        f'cached sibling loop lost argument {argument} at {source}: {locations[cached.head]}')
        bulk = index==len(guards)
        if bulk:
            roots = [sub-4]
        visited = set()
        finished = set()
        for root in roots:
            commits = set()
            st = project.factory.blank_state(addr=root,add_options={
                angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
            cap,base,length = [c.BVS(n,64) for n in ('capacity','buffer','length')]
            st.regs.sp,st.regs.x29 = sp,sp+fp_offset
            if cached:
                cached.seed(st,scratch)
            if auth:
                auth.seed(st)
            if index==1:
                recovery.seed(st)
                cursor,bound,_ = loop_registers(code,root,width)
                row,limit = c.BVS('fors_flag_address',64),c.BVS('fors_limit',64)
                setattr(st.regs,cursor,row)
                setattr(st.regs,bound,limit)
            amount = c.BVV(width,64)
            if bulk:
                setattr(st.regs,code[sub].op_str.split(', ')[-1],length)
                source = c.BVS('source_buffer',64)
                setattr(st.regs,source_arg.op_str.split(', ')[1],source)
                operand = amount_arg.op_str.split(', ')[1]
                if operand.startswith('#'):
                    amount = c.BVV(int(operand[1:],0),64)
                else:
                    amount = c.BVS('copy_length',64)
                    setattr(st.regs,operand,amount)
                    st.solver.add(c.ULE(amount,(1<<63)-1))
            if index==0:
                randomizer = c.BVS('randomizer_argument',64)
                for location in prefix[root]:
                    if isinstance(location,int):
                        st.memory.store(scratch+location,randomizer,endness='Iend_LE')
                    else:
                        setattr(st.regs,location,randomizer)
                length = c.BVV(0,64)
                if root==malloc_call+4:
                    st.regs.x0 = base
                    st.solver.add(cap!=0,base!=0)
                else:
                    cap,base = c.BVV(0,64),c.BVV(1,64)
                setattr(st.regs,size.op_str.split(', ')[1],cap)
            else:
                for off,v in enumerate((cap,base,length)):
                    st.memory.store(scratch+header+8*off,v,endness='Iend_LE')
            st.solver.add(base!=0,c.ULE(length,cap),c.ULE(cap,(1<<63)-1))
            st.globals['written'] = frozenset()
            st.globals['source_reads'] = ()
            st.globals['reserved'] = False
            st.globals['ptr'] = base
            st.globals['cap'] = cap
            def read(s):
                delta = c.simplify(s.inspect.mem_read_address-sp)
                if delta.concrete and delta.concrete_value<fp_offset+96:
                    s.inspect.mem_read_address = c.BVV(scratch+delta.concrete_value,64)
                else:
                    addr,size = s.inspect.mem_read_address,s.inspect.mem_read_length
                    value = c.BVS('source_bytes',8*size)
                    s.globals['source_reads'] += ((addr,value,size),)
                    s.inspect.mem_read_address = c.BVV(0x50000000,64)
                    s.memory.store(0x50000000,value,endness='Iend_LE',inspect=False)

            def write(s):
                addr = s.inspect.mem_write_address
                size_bytes = s.inspect.mem_write_length
                delta = c.simplify(addr-sp)
                if delta.concrete and delta.concrete_value<fp_offset+96:
                    s.inspect.mem_write_address = c.BVV(scratch+delta.concrete_value,64)
                    if delta.concrete_value==header+16 and (bulk or s.globals['written']):
                        prove(s,s.inspect.mem_write_expr==length+amount,'incorrect committed output length')
                        if bulk:
                            prove(s,amount!=0 if s.globals.get('copied') else amount==0,
                                  'bulk append skipped or duplicated the copy')
                        require(size_bytes==8 and (bulk or s.globals['written']==frozenset(range(width))),
                                'append length committed before all digest bytes')
                        fields = [s.memory.load(scratch+header+j,8,endness='Iend_LE',inspect=False)
                                  for j in (0,8,16)]
                        prove(s,c.And(s.regs.sp==sp,fields[0]==s.globals['cap'],
                                      fields[1]==s.globals['ptr'],fields[2]==length),
                              'digest store and signature Vec header disagree')
                        s.globals['done'] = True
                    return
                require(not bulk,'unexpected indirect store in memcpy path')
                offset = addr-s.globals['ptr']-length
                offsets = s.solver.eval_upto(offset,2)
                require(len(offsets)==1 and offsets[0]+size_bytes<=width,'store escaped signature append')
                lanes = frozenset(range(offsets[0],offsets[0]+size_bytes))
                require(lanes.isdisjoint(s.globals['written']),'overlapping output stores')
                prove(s,c.And(c.ULE(length,s.globals['cap']),c.UGE(s.globals['cap']-length,width)),
                      'signature append exceeds its allocation')
                s.globals['written'] |= lanes
                result.add(s.addr)
                # The output allocation is live and disjoint from the caller frame.
                s.inspect.mem_write_address = c.BVV(0x60000000+offsets[0],64)
            st.inspect.b('mem_read',when=angr.BP_BEFORE,action=read)
            st.inspect.b('mem_write',when=angr.BP_BEFORE,action=write)
            pending = [(st,0)]
            while pending:
                s,depth = pending.pop()
                if s.globals.get('done',False):
                    fields = [s.memory.load(scratch+header+j,8,endness='Iend_LE',inspect=False) for j in (0,8,16)]
                    prove(s,c.And(fields[0]==s.globals['cap'],fields[1]==s.globals['ptr'],fields[1]!=0,
                                  fields[2]==length+amount,c.ULE(length+amount,s.globals['cap']),c.UGE(length+amount,length),
                                  c.ULE(s.globals['cap'],(1<<63)-1)),
                          'append committed an invalid Vec length or capacity')
                    if not bulk:
                        source_start = check_digest_copy(s,width)
                        if cached:
                            cached.copied(s,source_start)
                        if auth:
                            auth.copied(s,source_start)
                            base_regs = {f'x{j}' for j in range(31)
                                         if c.is_true(c.simplify(getattr(s.regs,f'x{j}')==fields[1]))} | {header+8}
                            len_regs = {f'x{j}' for j in range(31)
                                        if c.is_true(c.simplify(getattr(s.regs,f'x{j}')==fields[2]))} | {header+16}
                            prior,bs,ls = active_origins.get(auth.head,(s.addr,base_regs,len_regs))
                            require(prior==s.addr,'XMSS append has multiple continuations')
                            active_origins[auth.head] = s.addr,frozenset(bs & base_regs),frozenset(ls & len_regs)
                        if index==0:
                            carriers = {f'x{j}':getattr(s.regs,f'x{j}') for j in range(31)}
                            carriers[pair_slot] = s.memory.load(scratch+pair_slot,8,endness='Iend_LE',inspect=False)
                            matches = {k for k,v in carriers.items() if c.is_true(c.simplify(v==sp+header+8))}
                            pair_origins[s.addr] = pair_origins.get(s.addr,matches) & matches
                            prove(s,source_start==randomizer,'initial signature bytes differ from randomizer argument')
                        if index==1:
                            prove(s,c.And(source_start==row+(8 if width==24 else -width),
                                          getattr(s.regs,cursor)==row,getattr(s.regs,bound)==limit),
                                  'FORS append lost the cursor or copied another payload')
                    if index in (0,1):
                        recovery.returned(project,s,sp,fp_offset,scratch,fields[1],fields[2])
                    commits.add(s.addr)
                    finished.add((root,s.globals['reserved']))
                    continue
                pc = s.addr
                require(depth<60 and pc in paths,'signature append escaped checked caller paths')
                visited.add(pc)
                ins = code[pc]
                if pc==copy:
                    require(bulk and not s.globals.get('copied'),'duplicate signature memcpy')
                    prove(s,c.And(s.regs.x0==s.globals['ptr']+length,s.regs.x1==source,
                                  s.regs.x2==amount,amount!=0,c.ULE(length,s.globals['cap']),
                                  c.UGE(s.globals['cap']-length,amount)),'signature memcpy escaped its allocation')
                    dest = s.regs.x0
                    volatile_return(s,pc+4)
                    s.regs.x0 = dest
                    s.globals['copied'] = True
                    pending.append((s,depth+1))
                elif ins.mnemonic=='bl':
                    require(ins.operands[0].imm==reserve and not s.globals['reserved'],
                            f'unexpected reserve call at {pc:#x} in append {index}')
                    old_cap,old_ptr = s.globals['cap'],s.globals['ptr']
                    fields = [s.memory.load(scratch+header+j,8,endness='Iend_LE',inspect=False) for j in (0,8,16)]
                    prove(s,c.And(s.regs.x0==sp+header,s.regs.x1==length,s.regs.x2==amount,
                                  s.regs.x3==1,s.regs.x4==1,*[v==w for v,w in zip(fields,(old_cap,old_ptr,length))],
                                  c.ULT(old_cap-length,amount)),'wrong RawVec reserve arguments or header')
                    new_cap,new_ptr = c.BVS('grown_capacity',64),c.BVS('grown_pointer',64)
                    s.solver.add(new_ptr!=0,c.ULE(new_cap,(1<<63)-1),c.UGE(new_cap,length),c.UGE(new_cap-length,amount))
                    for j,v in enumerate((new_cap,new_ptr)):
                        s.memory.store(scratch+header+8*j,v,endness='Iend_LE',inspect=False)
                    volatile_return(s,pc+4)
                    s.globals['reserved'],s.globals['ptr'],s.globals['cap'] = True,new_ptr,new_cap
                    pending.append((s,depth+1))
                else:
                    out = project.factory.successors(s,num_inst=1)
                    require(out.flat_successors and not out.unconstrained_successors,'invalid append instruction')
                    pending.extend((child,depth+1) for child in out.flat_successors)
            require(len(commits)==1,'ambiguous signature length commit')
            transitions[root] = (index,commits.pop(),code[sub].op_str.split(', ')[-1] if bulk else None)
        if cached:
            cached.step(transitions[roots[0]][1])
        if auth:
            auth.step(transitions[roots[0]][1])
        require(all(not ((set(predecessors[pc]) & paths)-visited) for pc in visited-set(roots)),
                'unverified entry into digest append')
        expected = {(roots[0],False),(roots[0],True)}
        if len(roots)>1:
            expected.add((roots[1],True))
        require(finished==expected,'missing feasible fast or reserve append path')
    origins = {after for i,after,_ in transitions.values() if i in (0,1)}
    require(all(set(predecessors[pc])=={pc-4} for pc in origins),
            'unchecked branch bypasses the FORS or randomizer length commit')
    require(all(not ((set(predecessors[pc]) & paths)-recovery.visited)
                for pc in (recovery.visited | {recovery.call})-origins),
            'unchecked entry to the FORS recovery arguments')
    table_init,table_size,height_facts,layer_head,advance = check_heights(project,code,edges,predecessors,start,fp_offset,diverging,layer_loops,frame,transitions[sub-4][1])
    check_builder(project,code,edges,predecessors,start,frame,fp_offset,diverging,table_init,table_size,malloc,names,height_facts,width)
    seed_origin = check_wots_inputs(project,code,edges,predecessors,start,frame,fp_offset,diverging,names,width,layer_head,advance,recovery)
    from fors_inputs import verify as check_fors_inputs
    address_slot = check_fors_inputs(project,code,edges,predecessors,start,frame,fp_offset,diverging,recovery,seed_origin)
    from cache_worker_capture import verify as check_capture
    check_capture(project,code,edges,predecessors,start,frame,fp_offset,diverging,names,recovery,seed_origin,
                  table_size,xmss_header,fors_header,address_slot)
    check_cached_root(project,code,edges,predecessors,start,frame,fp_offset,diverging,width,table_init,layer_head,advance,layer_loops[1],next(iter(recovery.root_slots)))
    check_active_recovery(project,code,edges,predecessors,fp_offset,diverging,names,width,start,frame,layer_head,advance,
                          layer_loops[2:],transitions,active_origins,recovery,header,seed_origin)
    check_order(code,edges,paths,names,layer_head,advance,layer_loops,transitions)
    return result,header,transitions,pair_origins
