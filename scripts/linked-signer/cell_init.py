"""Inductive symbolic check of positive-length cached cell initialization loops."""
import angr
import claripy as c
from capstone import Cs, CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN

from cell_drop import prove, walk
from image import require
from reject import word
from capstone.arm64_const import ARM64_OP_MEM


def check_init(project, image, alloc, width, header):
    instructions = list(Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN).disasm(
        image.read(b'__text',alloc+4,240),alloc+4))
    entry = next(i for i in instructions if i.mnemonic=='cmp' and i.op_str.endswith(', #4'))
    jumps = [i for i in instructions if i.address>entry.address and i.mnemonic=='b.ne'
             and int(i.op_str.removeprefix('#'),0)<i.address][:2]
    quad,tail = [int(i.op_str.removeprefix('#'),0) for i in jumps]
    end = jumps[1].address+4
    reg = entry.op_str.split(',')[0]
    stride = width+8
    flag = 0 if width==24 else width
    n,base,index = [c.BVS(name,64) for name in ('length','allocation','first_unwritten')]
    rounded = n & ~3

    # Trace allocation success and zero-size bypass through the actual count
    # reloads. The SHAKE XMSS length is caller-saved across malloc. The
    # allocation check and constructor must read the identical stack field.
    decoder = Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    def decode(pc):
        return next(decoder.disasm(image.read(b'__text',pc,4),pc))
    size_pc = alloc-(64 if width==24 else 56)
    require(reg==f'x{(word(image,size_pc)>>5)&31}','constructor and allocation count registers differ')
    count_slot = None
    if int(reg[1:])<19:
        ins = decode(size_pc-4)
        require(ins.mnemonic=='ldr' and ins.reg_name(ins.operands[0].reg)==reg
                and ins.operands[1].type==ARM64_OP_MEM and ins.reg_name(ins.operands[1].mem.base)=='sp',
                'unrecognized allocation count spill')
        count_slot = ins.operands[1].mem.disp
    empty = decode(alloc-20).operands[-1].imm
    gates = [i for i in instructions if i.address<entry.address and i.mnemonic=='cbz'
             and i.op_str.startswith('w')]
    require(len(gates)<=1,'ambiguous FORS tree-count guard')
    for zero in (False,True):
        pc = empty if zero else alloc+4
        st = project.factory.blank_state(addr=pc,add_options={
            angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,
            angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
        sp = 0x70000000
        st.regs.sp = sp
        st.solver.add(n==0 if zero else n!=0)
        if zero or count_slot is None:
            setattr(st.regs,reg,n)
        if count_slot is not None:
            st.memory.store(sp+count_slot,n,endness='Iend_LE')
        if not zero:
            st.regs.x0 = base
            st.solver.add(base!=0)
        if gates:
            guard_pc = gates[0].address
            if zero:
                guard_pc = next(i.address for i in instructions if i.address>=empty
                                and i.mnemonic=='cbnz' and i.op_str.startswith('w'))
            # FORS tests its u32 tree count, while malloc used the total nodes.
            # A well-formed FORS layout has zero trees iff it has zero nodes.
            guard_reg = decode(guard_pc).op_str.split(',')[0]
            def tree_count(s):
                s.solver.add((getattr(s.regs,guard_reg)==0)==(n==0))
            st.inspect.b('instruction',when=angr.BP_BEFORE,instruction=guard_pc,action=tree_count)
        def ready(s):
            ptr = 8 if zero else base
            prove(s,c.And(s.regs.sp==sp,s.regs.x0==ptr,s.regs.x8==n,getattr(s.regs,reg)==n),
                  'allocation path lost the count or pointer before initialization')
        walk(project,st,{(end if zero else entry.address):ready},22)

    def address(i):
        return base+i*stride+flag

    def state(pc,index,writes):
        st = project.factory.blank_state(addr=pc,add_options={
            angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,
            angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
        st.regs.sp = 0x70000000
        st.regs.x0 = base
        st.regs.x8 = n
        setattr(st.regs,reg,n)
        st.solver.add(n!=0,c.ULE(n,(2**63-1)//stride))
        st.globals['written'] = 0

        def store(s):
            j = s.globals['written']
            require(j<writes and s.inspect.mem_write_length==8,'unexpected initializer write')
            prove(s,c.And(s.inspect.mem_write_address==address(index+j),
                          s.inspect.mem_write_expr==3),'initializer stored the wrong flag or address')
            s.globals['written'] = j+1
            # The checked paths do not read memory. Avoid concretizing symbolic pointers.
            s.inspect.mem_write_address = c.BVV(0x60000000+8*j,64)

        def load(_):
            raise ValueError('unexpected initializer load')
        st.inspect.b('mem_write',when=angr.BP_BEFORE,action=store)
        st.inspect.b('mem_read',when=angr.BP_BEFORE,action=load)
        return st

    def cut(index,writes,pc):
        def check(s):
            require(s.globals['written']==writes,'missing initializer writes')
            valid = c.And(s.regs.sp==0x70000000,s.regs.x0==base,s.regs.x8==n,getattr(s.regs,reg)==n)
            if pc==quad:
                valid = c.And(valid,c.ULT(index,rounded),index & 3==0,s.regs.x9==rounded,
                              s.regs.x10==address(index+2),s.regs.x12==rounded-index,s.regs.x11==3)
            elif pc==tail:
                valid = c.And(valid,c.ULE(rounded,index),c.ULT(index,n),s.regs.x9==address(index),
                              s.regs.x10==n-index,s.regs.x11==3)
            else:
                valid = c.And(valid,index==n)
            prove(s,valid,'initializer violated its prefix or exit invariant')
        return check

    walk(project,state(entry.address,0,0),{pc:cut(0,0,pc) for pc in (quad,tail)},24)
    st = state(quad,index,4)
    st.solver.add(index & 3==0,c.ULT(index,rounded))
    st.regs.x9,st.regs.x10,st.regs.x12,st.regs.x11 = rounded,address(index+2),rounded-index,3
    walk(project,st,{pc:cut(index+4,4,pc) for pc in (quad,tail,end)},24)
    st = state(tail,index,1)
    st.solver.add(c.ULE(rounded,index),c.ULT(index,n))
    st.regs.x9,st.regs.x10,st.regs.x11 = address(index),n-index,3
    walk(project,st,{pc:cut(index+1,1,pc) for pc in (tail,end)},8)

    # The captured Vec representation is read back at these same offsets by cleanup.
    header_last = next(i.address for i in instructions if end<=i.address<end+16
                       and i.mnemonic in ('str','stp') and i.op_str.startswith(reg+','))
    st = project.factory.blank_state(addr=end,add_options={
        angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,
        angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
    sp = c.BVS('header_sp',64)
    scratch = 0x70000000
    st.regs.sp,st.regs.x0,st.regs.x8 = sp,base,n
    setattr(st.regs,reg,n)

    def header_write(s):
        offset = c.simplify(s.inspect.mem_write_address-sp-header)
        # One STP also zeros the adjacent field after length.
        require(offset.concrete and offset.concrete_value+s.inspect.mem_write_length<=32,
                'initializer header write escaped its stack fields')
        s.inspect.mem_write_address = c.BVV(scratch+offset.concrete_value,64)
    st.inspect.b('mem_write',when=angr.BP_BEFORE,action=header_write)

    def installed(s):
        conditions = [s.regs.sp==sp]
        for field,value in enumerate((n,base,n)):
            for byte in range(8):
                stored = s.memory.load(scratch+8*field+byte,1)
                conditions.append(stored==value[8*byte+7:8*byte])
        prove(s,c.And(*conditions),'initializer installed the wrong capacity, pointer, or length')
    walk(project,st,{header_last+4:installed},5)
    return header_last+4, {quad+4*j for j in range(4)} | {tail}
