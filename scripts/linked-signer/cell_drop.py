"""Check the normal inlined OnceLock Vec destruction loops in the cached signers."""
import angr
import claripy as c

from image import require
from reject import branch


def prove(st, condition, message):
    require(not st.solver.satisfiable(extra_constraints=[~condition]),message)


def walk(project, state, stops, bound):
    pending = [(state,0)]
    reached = set()
    while pending:
        st,steps = pending.pop()
        if steps and st.addr in stops:
            stops[st.addr](st)
            reached.add(st.addr)
            continue
        require(steps<bound,'linked cleanup escaped its checked instruction sequence')
        out = project.factory.successors(st,num_inst=1)
        require(out.flat_successors and not out.unconstrained_successors,'unresolved cleanup transition')
        pending.extend((child,steps+1) for child in out.flat_successors)
    require(reached==set(stops),'missing reachable cleanup outcome')


def cleanup_sites(start, words, drop):
    sites = []
    for i,w in enumerate(words):
        # B.NE -32, followed by a load of capacity from the stack and a call to __rust_dealloc.
        if w != 0x54ffff01 or i+7>=len(words) or words[i+1] & 0xffc003ff != 0xf94003e8:
            continue
        calls = [start+4*j for j in range(i+4,i+7)
                 if words[j]>>26==37 and branch(start+4*j,words[j])==drop]
        if calls:
            call, = calls
            head = start+4*(i-8)
            cap_offset = ((words[i+1]>>10)&4095)*8
            # Locate the actual preceding load of the saved allocation pointer into x0.
            # LDR x0 or LDP x0,x8 from sp. Recheck both loads by symbolic execution below.
            pointer_load = []
            for j in range(i-20,i-11):
                v = words[j]
                if v & 0xffc003ff == 0xf94003e0 and (v>>10 & 4095)*8 == cap_offset+8:
                    pointer_load.append(j)
                if v & 0xffc07fff == 0xa94023e0 and (v>>15 & 127)*8 == cap_offset+8:
                    pointer_load.append(j)
            first, = pointer_load
            sites.append((start+4*first,head,start+4*(i+1),cap_offset,call))
    require(len(sites)==2,'expected FORS and XMSS normal cell cleanup loops')
    require(sites[0][4]+4==sites[1][0] and sites[0][3]!=sites[1][3],
            'normal FORS cleanup must continue at the distinct XMSS header')
    return sites


def check_drop(project, image, site, width, drop, free):
    first,head,exit_pc,offset,call = site
    stride = width+8
    flag_offset = 0 if width==24 else width
    sp = 0x70000000
    count,base = c.BVS('vec_count',64),c.BVS('vec_pointer',64)
    def state(pc):
        st = project.factory.blank_state(addr=pc,add_options={
            angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
        st.regs.sp = sp
        for slot,v in enumerate((count,base,count)):
            st.memory.store(sp+offset+8*slot,v,endness='Iend_LE')
        def no_write(_):
            raise ValueError('linked cell destructor wrote memory during the checked path')
        st.inspect.b('mem_write',when=angr.BP_BEFORE,action=no_write)
        return st
    def frame(st):
        prove(st,c.And(st.regs.x0==base,st.regs.sp==sp),'cell cleanup lost its base pointer or stack')
    # Derive register numbers from the load and final counter comparison.
    raw = image.read(b'__text',head,36)
    cursor = (int.from_bytes(raw[:4],'little')>>5)&31
    counter = (int.from_bytes(raw[28:32],'little')>>5)&31
    require(cursor!=counter and {cursor,counter}.issubset(set(range(19,29))),
            'unsupported cell cleanup induction registers')
    get = lambda st,r: getattr(st.regs,f'x{r}')
    def enter(st):
        frame(st)
        prove(st,c.And(count!=0,get(st,cursor)==base+flag_offset+stride,
                       get(st,counter)==1-count),'invalid cleanup loop entry')
    def empty(st):
        frame(st)
        prove(st,count==0,'nonempty vector bypassed its flag loop')
    walk(project,state(first),{head:enter,exit_pc:empty},18)

    # One arbitrary step, with an arbitrary flag at its required effective address.
    cur,ctr,value = (c.BVS(name,64) for name in ('cursor','counter','cell_flag'))
    st = state(head)
    st.regs.x0 = base
    setattr(st.regs,f'x{cursor}',cur)
    setattr(st.regs,f'x{counter}',ctr)
    reads = []
    def flag_read(s):
        prove(s,s.inspect.mem_read_address==cur-stride,'cleanup read the wrong flag address')
        require(s.inspect.mem_read_length==8 and not reads,'cleanup must read exactly one 64-bit flag')
        reads.append(True)
        # Redirect only this proven address to a symbolic input word.
        s.inspect.mem_read_address = c.BVV(0x60000000,64)
    st.memory.store(0x60000000,value,endness='Iend_LE',inspect=False)
    st.inspect.b('mem_read',when=angr.BP_BEFORE,action=flag_read)
    st.solver.add(c.Or(value==0,value==2,value==3))
    def step(s,done):
        frame(s)
        prove(s,c.And(get(s,cursor)==cur+stride,get(s,counter)==ctr+1,
                      (ctr+1==1)==done),'cleanup step differs from the Lean induction')
    walk(project,st,{head:lambda s:step(s,False),exit_pc:lambda s:step(s,True)},10)
    require(reads,'cleanup never read the flag')

    st = state(exit_pc)
    st.regs.x0 = base
    def skip(s):
        frame(s)
        prove(s,count==0,'positive capacity skipped free')
    def release(s):
        frame(s)
        prove(s,c.And(count!=0,s.regs.x1==count*stride,s.regs.x2==8,s.regs.x30==call+4),
              'cell destructor passed the wrong pointer, size, alignment or return address')
    walk(project,st,{call+4:skip,drop:release},12)
    st = state(drop)
    st.regs.x0 = base
    st.regs.x30 = call+4
    def imported(s):
        frame(s)
        prove(s,s.regs.x30==call+4,'free import lost its return address')
    walk(project,st,{free:imported},3)


def check_installed_pointer(start, words, alloc, header):
    """Track the successful allocator return register to the destructor's pointer field."""
    from capstone import Cs, CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN
    from capstone.arm64_const import ARM64_OP_MEM
    import struct

    decoder = Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    insns = {ins.address:ins for ins in decoder.disasm(struct.pack(f'<{len(words)}I',*words),start)}
    pending = [alloc+4]
    seen = set()
    stores = set()
    while pending:
        pc = pending.pop()
        if pc in seen:
            continue
        seen.add(pc)
        require(alloc<pc<start+4*len(words),'successful cell allocation escaped initialization')
        ins = insns[pc]
        args = ins.operands
        op = ins.mnemonic
        if op in ('str','stp') and args[-1].type==ARM64_OP_MEM:
            mem = args[-1].mem
            if ins.reg_name(mem.base)=='sp':
                for j,reg in enumerate(args[:-1]):
                    if mem.disp+8*j==header+8:
                        require(ins.reg_name(reg.reg)=='x0' and not ins.writeback,
                                'wrong allocation pointer stored in the cell header')
                        stores.add(pc)
                        break
                if pc in stores:
                    continue
        writes = {ins.reg_name(r) for r in ins.regs_access()[1]}
        require(not writes & {'x0','w0','sp'} and op not in ('bl','blr','br','ret','brk','udf'),
                'caller lost allocation pointer or frame before installing it')
        if op=='b':
            pending.append(args[-1].imm)
        elif op.startswith('b.') or op in ('cbz','cbnz','tbz','tbnz'):
            if op in ('cbz','cbnz') and ins.reg_name(args[0].reg)=='x0':
                pending.append(pc+4 if op=='cbz' else args[-1].imm)
            else:
                pending.extend((pc+4,args[-1].imm))
        else:
            pending.append(pc+4)
    require(len(stores)==1,'ambiguous or absent surviving pointer store')
