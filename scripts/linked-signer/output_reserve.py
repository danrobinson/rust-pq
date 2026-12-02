"""Verify byte-vector reserve through the linked allocator and realloc imports."""
import angr
import claripy as c

from cell_drop import prove
from image import require


def volatile_return(s,pc):
    for r in range(19):
        setattr(s.regs,f'x{r}',c.BVS('volatile',64))
    for r in range(32):
        setattr(s.regs,f'q{r}',c.BVS('vector',128))
    s.regs.cc_op = 0
    s.regs.cc_dep1 = c.BVS('flags',64)
    s.regs.pc = pc


def check_reserve(project,entry,malloc,realloc,error):
    frame,header = c.BVS('reserve_sp',64),c.BVS('reserve_header',64)
    scratch,object_bytes,ret = 0x70000000,0x71000000,0x72000000
    cap,ptr,length,new_ptr = [c.BVS(n,64) for n in ('cap','old','len','new')]
    width = c.BVS('additional_bytes',64)
    needed = length+width
    doubled = cap*2
    large = c.If(c.UGT(doubled,needed),doubled,needed)
    growth = c.If(c.ULT(large,8),c.BVV(8,64),large)
    def load(s,off):
        return s.memory.load(object_bytes+off,8,endness='Iend_LE',inspect=False)
    st = project.factory.blank_state(addr=entry,add_options={
        angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
    st.regs.sp,st.regs.x30 = frame,ret
    saved = [getattr(st.regs,f'x{i}') for i in range(19,30)]
    st.regs.x0,st.regs.x1,st.regs.x2,st.regs.x3,st.regs.x4 = header,length,width,1,1
    st.solver.add(c.ULE(width,(1<<63)-1),c.ULE(length,cap),c.ULE(cap,(1<<63)-1),c.ULT(cap-length,width))
    for i,v in enumerate((cap,ptr,length)):
        st.memory.store(object_bytes+8*i,v,endness='Iend_LE')
    def access(s,write):
        addr = s.inspect.mem_write_address if write else s.inspect.mem_read_address
        n = s.inspect.mem_write_length if write else s.inspect.mem_read_length
        local = c.simplify(addr-(frame-112))
        field = c.simplify(addr-header)
        if local.concrete and local.concrete_value+n<=112:
            concrete = scratch+local.concrete_value
        else:
            require(field.concrete and field.concrete_value+n<=(16 if write else 24),
                    'reserve touched memory outside its frame and Vec header')
            concrete = object_bytes+field.concrete_value
        if write:
            s.inspect.mem_write_address = c.BVV(concrete,64)
        else:
            s.inspect.mem_read_address = c.BVV(concrete,64)
    st.inspect.b('mem_write',when=angr.BP_BEFORE,action=lambda s:access(s,True))
    st.inspect.b('mem_read',when=angr.BP_BEFORE,action=lambda s:access(s,False))
    pending = [(st,0)]
    observed = set()
    while pending:
        s,steps = pending.pop()
        pc = s.addr
        if pc in (malloc,realloc):
            require('requested' not in s.globals,'reserve made a second allocator call')
            amount = s.regs.x0 if pc==malloc else s.regs.x1
            old = cap==0 if pc==malloc else c.And(cap!=0,s.regs.x0==ptr)
            prove(s,c.And(old,amount==growth,c.UGE(amount,length+width),c.ULE(amount,(1<<63)-1)),
                  'reserve requested the wrong allocation or size')
            s.globals['requested'] = amount
            s.globals['import'] = pc
            volatile_return(s,s.regs.x30)
            s.regs.x0 = new_ptr
            pending.append((s,steps+1))
            continue
        if pc==ret:
            require('requested' in s.globals,'reserve returned without granting storage')
            prove(s,c.And(new_ptr!=0,load(s,0)==s.globals['requested'],load(s,8)==new_ptr,
                          load(s,16)==length,s.regs.sp==frame,
                          *[getattr(s.regs,f'x{i}')==v for i,v in enumerate(saved,19)]),
                  'reserve returned the wrong vector or clobbered the caller')
            observed.add((s.globals['import'],True))
            continue
        if pc==error:
            prove(s,c.And(load(s,0)==cap,load(s,8)==ptr,load(s,16)==length),
                  'failing reserve changed its caller header')
            if 'requested' in s.globals:
                prove(s,new_ptr==0,'successful allocation reached the error handler')
                observed.add((s.globals['import'],False))
            else:
                # Saturating the Rust object-size limit can reject geometric growth.
                prove(s,c.UGT(growth,(1<<63)-1),
                      'representable output growth reached the error handler before allocation')
                observed.add((None,False))
            continue
        require(steps<128,'reserve escaped its linked implementation')
        out = project.factory.successors(s,num_inst=1)
        require(out.flat_successors and not out.unconstrained_successors,'unresolved reserve path')
        pending.extend((child,steps+1) for child in out.flat_successors)
    require(observed=={(malloc,True),(malloc,False),(realloc,True),(realloc,False),(None,False)},
            'missing reserve success, allocation failure or size rejection')
