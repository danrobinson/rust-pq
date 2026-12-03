"""Both Apple Once callback entries move a Vec and consume the source Option exactly once."""
from wots_chains import KEY,STACK,RETURN,agrees,angr,blob,c,integer,load,put,require,unsigned,wrbytes


def verify(env,pc):
    closure,capture,source,destination = [KEY+0xfc0000+256*i for i in range(4)]
    s = env.blank(pc)
    s.regs.x0,s.regs.x1 = closure,blob('once_state_ptr',8)
    cap = c.BVS('vector_capacity',63).zero_extend(1)
    ptr,length = blob('vector_pointer',8),blob('vector_length',8)
    put(s,closure,capture,8)
    put(s,capture,source,8)
    put(s,capture+8,destination,8)
    data = c.Concat(cap.reversed,ptr.reversed,length.reversed)
    wrbytes(s,source,data)
    saved = [getattr(s.regs,f'x{i}') for i in range(18,31)]
    simd = [getattr(s.regs,f'd{i}') for i in range(8,16)]
    def guard(st,ev):
        at = integer(st,getattr(st.inspect,ev+'_address'))
        size = getattr(st.inspect,ev+'_length')
        if size is None:
            size = getattr(st.inspect,ev+'_expr').size()//8
        allowed = [(integer(st,st.regs.sp),STACK),(capture,capture+8),(source,source+8),(destination,destination+24)]
        if ev=='mem_read':
            allowed += [(closure,closure+8),(capture,capture+16),(source,source+24)]
        require(any(lo<=at and at+size<=hi for lo,hi in allowed),'Vec publication escaped captured storage')
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:guard(st,e))
    for _ in range(12):
        if s.addr==RETURN:
            agrees(s,unsigned(s,capture),0,'unconsumed Once closure')
            agrees(s,unsigned(s,source),(1<<64)-1,'Vec source still owns allocation')
            agrees(s,load(s,destination,24),data,'wrong published Vec descriptor')
            agrees(s,s.regs.sp,STACK,'Vec publisher SP')
            for i,v in enumerate(saved,18):
                agrees(s,getattr(s.regs,f'x{i}'),v,'Vec publisher return ABI')
            for i,v in enumerate(simd,8):
                agrees(s,getattr(s.regs,f'd{i}'),v,'Vec publisher return SIMD ABI')
            return
        nx = env.project.factory.successors(s)
        require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'unresolved Vec publication')
        s = nx.flat_successors[0]
    raise ValueError('Once Vec publisher did not return')
