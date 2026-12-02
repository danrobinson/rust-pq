"""Bind the signature memcpy source to its width-specific WOTS result."""
import angr
import claripy as c

from cell_drop import prove, walk
from image import require
from output_reserve import volatile_return


def check_wots_source(project,image,code,paths,predecessors,fp_offset,width,bulk,copy,calloc):
    names = {addr:name for name,addr in image.symbols}
    calls = {pc:names.get(code[pc].operands[0].imm,b'') for pc in paths if code[pc].mnemonic=='bl'}
    (sign,name), = [(pc,n) for pc,n in calls.items() if
                     any(k in n for k in (b'4simd9wots_signK',b'4wots3arm4signK',b'15wots_sign_fusedK'))]
    require(f'Kj{width:x}_'.encode() in name,'bulk append uses wrong WOTS width')
    fixed = b'15wots_sign_fusedK' in name
    if fixed:
        alloc, = [pc for pc,n in calls.items() if n.endswith(b'___rust_alloc_zeroed')]
        root = alloc-8
    else:
        root = max(pc for pc in range(sign-32,sign,4)
                   if code[pc].op_str.startswith('x8, x29, #') and code[pc].mnemonic=='sub')
    require(root<sign<bulk,'WOTS producer must precede its bulk append')
    sp,source,capacity,length = [c.BVS(n,64) for n in ('wots_sp','wots_buffer','wots_capacity','wots_length')]
    st = project.factory.blank_state(addr=root,add_options={
        angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
    st.regs.sp,st.regs.x29 = sp,sp+fp_offset
    # This cut uses a normal WOTS return. Fixed fused calls receive allocated
    # space for (2*N+3) chains. Vec-returning calls may return any valid Vec.
    expected = width*(2*width+3)
    if fixed:
        length = c.BVV(expected,64)
    st.solver.add(source!=0,c.ULE(length,capacity),c.ULE(capacity,(1<<63)-1))
    scratch = 0x70000000

    def frame(addr,n):
        offset = c.simplify(addr-sp)
        require(offset.concrete and offset.concrete_value+n<=fp_offset+16,'WOTS caller access outside fixed frame')
        return scratch+offset.concrete_value

    def read(s):
        s.inspect.mem_read_address = c.BVV(frame(s.inspect.mem_read_address,s.inspect.mem_read_length),64)

    def write(s):
        s.inspect.mem_write_address = c.BVV(frame(s.inspect.mem_write_address,s.inspect.mem_write_length),64)

    st.inspect.b('mem_read',when=angr.BP_BEFORE,action=read)
    st.inspect.b('mem_write',when=angr.BP_BEFORE,action=write)
    pending = [(st,0)]
    visited = set()
    outcomes = set()
    while pending:
        s,steps = pending.pop()
        pc = s.addr
        if pc==bulk:
            require(s.globals.get('signed'),'append bypassed WOTS')
            arg = code[copy-4].op_str.split(', ')[1]
            n = c.BVV(int(arg[1:],0),64) if arg.startswith('#') else getattr(s.regs,arg)
            ptr = getattr(s.regs,code[copy-8].op_str.split(', ')[1])
            prove(s,c.And(ptr==source,n==length,s.regs.sp==sp),'memcpy lost the returned WOTS slice')
            outcomes.add(s.globals.get('freed_digits',False))
            continue
        require(pc in paths and steps<32,'WOTS return escaped its caller block')
        visited.add(pc)
        if pc==sign:
            if fixed:
                prove(s,c.And(s.regs.x5==source,s.regs.x6==expected,s.regs.x4==2*width+3),
                      'fused WOTS received the wrong output allocation or chain count')
            else:
                ret = frame(s.regs.x8,24)
                for j,v in enumerate((capacity,source,length)):
                    s.memory.store(ret+8*j,v,endness='Iend_LE',inspect=False)
                s.globals['digits'] = s.regs.x3
            volatile_return(s,pc+4)
            s.globals['signed'] = True
        elif fixed and pc==alloc:
            # Follow the real allocator shim and confirm its calloc factors.
            def at_calloc(t):
                prove(t,c.And(t.regs.x0==expected,t.regs.x1==1,t.regs.x30==pc+4),
                      'incorrect WOTS calloc size or return address')
            walk(project,s.copy(),{calloc:at_calloc},16)
            volatile_return(s,pc+4)
            s.regs.x0 = source
        elif code[pc].mnemonic=='bl':
            require(not fixed and calls[pc].endswith(b'___rust_dealloc'),'unexpected call after WOTS return')
            prove(s,c.And(s.regs.x0==s.globals['digits'],s.regs.x2==4),
                  'deallocation after WOTS did not select its input digits')
            volatile_return(s,pc+4)
            s.globals['freed_digits'] = True
        else:
            out = project.factory.successors(s,num_inst=1)
            require(out.flat_successors and not out.unconstrained_successors,'unresolved WOTS caller transition')
            pending.extend((child,steps+1) for child in out.flat_successors)
            continue
        pending.append((s,steps+1))
    require(outcomes and all(not ((set(predecessors[pc]) & paths)-visited) for pc in (visited | {bulk})-{root}),
            'unchecked entry between WOTS result and bulk append')
