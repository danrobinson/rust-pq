"""Verify each WOTS public-key compression lane at every reachable block offset."""
from segmented import Compression
from wots_chains import KEY,STACK,RETURN,agrees,angr,blob,c,integer,load,require,wrbytes


def verify(env,path,k,off):
    n = env.n
    total = {16:640,24:1280,32:2304}[n]
    block = 64 if n==16 else 128
    family = b'8arm_wide' if n==16 else b'6paired'
    name = f'29compress_block_lanes_in_placeKj{k}_Kj{total:x}_EB6_'.encode()
    pc,ws = env.image.function(name,family)
    state,msg = KEY+0x71000,KEY+0x72000
    s = env.blank(pc)
    s.regs.x0,s.regs.x1,s.regs.x2 = state,msg,off
    sha = Compression(n,None)
    expected = []
    for i in range(k):
        initial = [blob('state_word',block//16) for _ in range(8)]
        wrbytes(s,state+i*block//2,c.Concat(*(w.reversed for w in initial)))
        data = blob('current_block',block)
        wrbytes(s,msg+i*total+off,data)
        expected += [w.reversed for w in sha.block(initial,data)]
    sha.hooks(env.project,path,pc,ws)
    abi = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    def guard(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),STACK),(state,state+k*block//2)]
        if event=='mem_read':
            cp,cs = env.const
            spans += [(cp,cp+cs),*((msg+i*total+off,msg+i*total+off+block) for i in range(k))]
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'SHA lane compression memory extent')
    for event in ('mem_read','mem_write'):
        s.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:guard(st,e))
    for _ in range(3000):
        if s.addr==RETURN:
            agrees(s,load(s,state,k*block//2),c.Concat(*expected),'SHA lane state update')
            agrees(s,s.regs.sp,STACK,'SHA lane SP')
            for j,v in enumerate(abi,18):
                agrees(s,getattr(s.regs,f'x{j}'),v,'SHA lane ABI')
            for j,v in enumerate(simd,8):
                agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'SHA lane SIMD ABI')
            return
        require(pc<=s.addr<pc+4*len(ws),'unexpected SHA lane callee')
        nx = env.project.factory.successors(s)
        require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'input-dependent SHA lane path')
        s = nx.flat_successors[0]
    raise ValueError('SHA lane compression failed to return')
