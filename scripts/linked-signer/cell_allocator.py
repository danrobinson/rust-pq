"""Execute the two cell-reservation call sites on the linked Apple signer path."""
from collections import deque
import logging
import struct

logging.getLogger('angr.state_plugins.unicorn_engine').setLevel(logging.CRITICAL)
import angr
import claripy
from capstone import Cs, CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN
from capstone.arm64_const import ARM64_OP_IMM, ARM64_OP_REG

from image import require
from reject import branch, word


def bounds_at_calls(start, words, sites):
    """Propagate constants for the callee-saved size limit from function entry."""
    decoder = Cs(CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    instructions = {ins.address:ins for ins in decoder.disasm(struct.pack(f'<{len(words)}I',*words),start)}
    stop = start+4*len(words)
    limits = {}
    for pc in sites:
        cmp = words[(pc-start)//4-12]
        reg = cmp >> 16 & 31
        require(19<=reg<=28,'size limit is not in a callee-saved register')
        if reg not in limits:
            values = {start:None}
            todo = deque([start])
            while todo:
                address = todo.popleft()
                ins = instructions[address]
                value = values[address]
                op = ins.mnemonic
                operands = ins.operands
                writes = {ins.reg_name(r) for r in ins.regs_access()[1]}
                if writes & {f'x{reg}',f'w{reg}'}:
                    source = operands[1] if len(operands)>=2 else None
                    destination = ins.reg_name(operands[0].reg) if operands and operands[0].type==ARM64_OP_REG else ''
                    if destination==f'x{reg}' and source and source.type==ARM64_OP_IMM and op=='mov':
                        value = source.imm % (1<<64)
                    elif destination==f'x{reg}' and source and source.type==ARM64_OP_IMM and op=='movk' and value is not None:
                        shift = source.shift.value
                        value = (value & ~(0xffff<<shift)) | (source.imm<<shift)
                    else:
                        value = None
                if op in ('ret','brk','udf'):
                    successors = []
                elif op=='b':
                    successors = [operands[-1].imm]
                elif op.startswith('b.') or op in ('cbz','cbnz','tbz','tbnz'):
                    successors = [operands[-1].imm,address+4]
                else:
                    require(op not in ('br','blr','braa','brab'),'unresolved indirect branch in size-limit proof')
                    # A normally returning ABI call preserves x19 through x28.
                    successors = [address+4]
                for dest in successors:
                    if not start<=dest<stop:
                        continue
                    joined = value if dest not in values or values[dest]==value else None
                    if dest not in values or values[dest]!=joined:
                        values[dest] = joined
                        todo.append(dest)
            limits[reg] = values
        yield limits[reg].get(pc-56)


def check_call(project, image, pc, width, malloc, error, shim, limit):
    stride = width + 8
    shift = width == 24
    start = pc - (64 if shift else 56)
    first = word(image,start)
    # Read count from the actual shifted-register ADD or UBFM (LSL) operand.
    count_reg = (first >> 5) & 31
    require(count_reg < 31, 'cell count comes from the zero register')
    maximum = (2**63-1)//stride
    state = project.factory.blank_state(addr=start,add_options={
        angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,
        angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
    count = claripy.BVS('cell_count',64)
    setattr(state.regs,f'x{count_reg}',count)
    if not shift:
        cmp = word(image,pc-48)
        require(cmp & 0xffe0fc1f == 0xeb00001f and (cmp >> 5 & 31)==count_reg,
                'unexpected unsigned cell-count comparison')
        reg = cmp >> 16 & 31
        require(reg<31 and reg!=count_reg, 'invalid cell bound register')
        require(limit==maximum, 'signer does not establish the expected size limit at this call')
        setattr(state.regs,f'x{reg}',limit)
    empty_word = word(image,pc-20)
    require(empty_word >> 24 == 0xb4, 'missing zero-size path')
    offset = (empty_word >> 5) & 0x7ffff
    empty = pc-20 + 4*(offset if offset<0x40000 else offset-0x80000)
    require(word(image,pc-28) >> 26 == 37 and branch(pc-28,word(image,pc-28))==error,
            'allocation error branch changed')
    require(word(image,pc) >> 26 == 37 and branch(pc,word(image,pc))==shim,
            'cell call bypasses the checked allocation shim')
    pending = [(state,0)]
    reached = set()
    while pending:
        st, steps = pending.pop()
        addr = st.addr
        if addr==shim:
            require(not st.solver.satisfiable(extra_constraints=[st.regs.x1!=8]),
                    'cell allocation passed the wrong alignment to the Rust allocator')
        if addr in (malloc,empty,error):
            if addr==malloc:
                valid = claripy.And(count!=0,claripy.ULE(count,maximum),
                                    st.regs.x0==count*stride,st.regs.x30==pc+4)
            elif addr==empty:
                valid = count==0
            else:
                valid = claripy.UGT(count,maximum)
            require(not st.solver.satisfiable(extra_constraints=[~valid]),
                    f'cell allocation violates its contract at {pc:#x}')
            reached.add(addr)
            continue
        require(steps<48,'cell allocation escaped its checked path')
        # Single-step so the trace terminates at the import or rejection entry itself.
        out = project.factory.successors(st,num_inst=1)
        require(not out.unconstrained_successors and out.flat_successors,
                'cell allocation stopped with an unresolved target')
        pending.extend((child,steps+1) for child in out.flat_successors)
    require(reached=={malloc,empty,error},'cell allocation path is vacuous')


def project_for(image):
    return angr.load_shellcode(image.data,arch='aarch64',load_address=image.base)
