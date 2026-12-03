"""Replay each layer's WOTS address, secret seed, message and digit arguments."""
import angr
import claripy as c
from cell_drop import prove
from image import require
from cache_seed import check_seed_origin,check_seed_use
from output_randomizer import argument_locations,track_word
from output_reserve import volatile_return


def check_wots_inputs(project,code,edges,predecessors,start,frame,fp_offset,diverging,names,width,head,advance,recovery):
    ret, = recovery.root_slots
    for off in range(ret,ret+width,8):
        initial = track_word(code,edges,predecessors,recovery.call+4,off,fp_offset,{head},diverging,8,cut=advance)
        require(off in initial[head],'FORS result does not reach the first WOTS message')
    record = code[head].reg_name(code[head].operands[-1].mem.base)
    sp,row,sk,pk = [c.BVS(n,64) for n in ('wots_sp','layer_record','secret_seed','public_seed')]
    scratch = 0x70000000
    st = project.factory.blank_state(addr=head,add_options={
        angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
    st.regs.sp,st.regs.x29 = sp,sp+fp_offset
    setattr(st.regs,record,row)
    for arg,val in ([('x1',sk),('x2',pk)] if recovery.shake else [('x1',sk)]):
        facts = argument_locations(project,code,edges,predecessors,start,frame,fp_offset,{head},diverging,arg)
        for location in facts[head]:
            if isinstance(location,int):
                st.memory.store(scratch+location,val,endness='Iend_LE')
            else:
                setattr(st.regs,location,val)
    message = c.BVS("layer_message",8*width)
    st.memory.store(scratch+ret,message,endness="Iend_LE")
    tree,layer,leaf = c.BVS('tree',64),c.BVS('ordinal',32),c.BVS('leaf',32)
    for off,val in ((0,tree),(8,layer),(32,leaf)):
        st.memory.store(0x71000000+off,val,endness='Iend_LE')
    def relocate(s,e):
        address,size = getattr(s.inspect,e+'_address'),getattr(s.inspect,e+'_length')
        for base,at,limit in ((sp,scratch,fp_offset+16),(row,0x71000000,40)):
            off = c.simplify(address-base)
            if off.concrete:
                require(off.concrete_value+size<=limit and (at==scratch or e=='mem_read'),
                        'WOTS argument setup accessed outside its live storage')
                setattr(s.inspect,e+'_address',c.BVV(at+off.concrete_value,64))
                return
        raise ValueError('unknown memory object during WOTS argument setup')
    for event in ('mem_read','mem_write'):
        st.inspect.b(event,when=angr.BP_BEFORE,action=lambda s,e=event:relocate(s,e))
    def frame_offset(addr,n):
        off = c.simplify(addr-sp)
        require(off.concrete and off.concrete_value+n<=fp_offset+16,'incorrect WOTS argument frame address')
        return off.concrete_value
    digits = c.BVS('digit_data',64)
    count = 2*width+3
    stack_digits = c.BVS('stack_digits',67*32)
    def check_message(s,addr):
        prove(s,c.And(addr==sp+ret,s.memory.load(scratch+ret,width,endness='Iend_LE',inspect=False)==message),
              'WOTS reads a different root')
    expected = c.Concat(c.BVV(0,64),leaf,c.BVV(0,32),layer,tree)
    for _ in range(52):
        pc = st.addr
        ins = code[pc]
        if pc!=head:
            require(set(predecessors[pc])=={pc-4},'unchecked entry into WOTS arguments')
        if ins.mnemonic=='bl':
            name = names[ins.operands[0].imm]
            if b'11wots_digitsK' in name or b'17wots_digits_stackK' in name:
                require(f'Kj{width:x}_'.encode() in name,'incorrect WOTS digit function width')
                msg = st.regs.x0 if recovery.shake else st.regs.x1
                check_message(st,msg)
                if recovery.shake:
                    at = frame_offset(st.regs.x8,24)
                    st.memory.store(scratch+at,c.Concat(c.BVV(count,64),digits,c.BVS('digit_vector_capacity',64)),endness='Iend_LE',inspect=False)
                else:
                    at = frame_offset(st.regs.x0,67*4)
                    digits = sp+at
                    st.memory.store(scratch+at,stack_digits,endness='Iend_LE',inspect=False)
            elif any(k in name for k in (b'4simd9wots_signK',b'4wots3arm4signK',b'15wots_sign_fusedK')):
                direct = b'4wots3arm4signK' in name
                address = st.regs.x3 if direct else st.regs.x2
                word = st.memory.load(scratch+frame_offset(address,28),28,endness='Iend_LE',inspect=False)
                prove(st,word==expected,'WOTS hash address differs from the current layer record')
                key = st.regs.x0 if recovery.shake else st.regs.x1
                prove(st,key==sk,'WOTS lost its borrowed secret seed')
                if recovery.shake:
                    prove(st,st.regs.x1==pk,'WOTS lost its borrowed public seed')
                if direct:
                    check_message(st,st.regs.x0)
                else:
                    if not recovery.shake:
                        at = frame_offset(digits,67*4)
                        prove(st,st.memory.load(scratch+at,67*4,endness='Iend_LE',inspect=False)==stack_digits,
                              'WOTS stack digits overwritten before use')
                    prove(st,c.And(st.regs.x3==digits,st.regs.x4==count),'WOTS lost the digits of the current root')
                if not recovery.shake:
                    origin = check_seed_origin(project,code,edges,predecessors,start,frame,fp_offset,diverging,names,width)
                    check_seed_use(code,edges,predecessors,start,fp_offset,diverging,width,origin,pc)
                    if direct:
                        prove(st,st.regs.x2==sp+origin[1],'SHA-2 WOTS lost the seed context')
                    else:
                        prove(st,st.regs.x0==sp+origin[1]+64,'fused WOTS lost its SHA-256 seed state')
                    return origin
                return
            elif not (name.endswith(b'___rust_alloc_zeroed') or b'___rust_no_alloc_shim_is_unstable' in name):
                raise ValueError('unchecked call before WOTS')
            volatile_return(st,pc+4)
            if name.endswith(b'___rust_alloc_zeroed'):
                st.solver.add(st.regs.x0!=0)
        else:
            children = project.factory.successors(st,num_inst=1)
            require(len(children.flat_successors)==1 and not children.unconstrained_successors,
                    'unresolved branch during WOTS argument setup')
            st, = children.flat_successors
    raise ValueError('layer did not reach WOTS')
