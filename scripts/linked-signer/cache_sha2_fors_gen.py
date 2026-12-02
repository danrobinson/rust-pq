"""Check SHA-256 FORS PRF and leaf hash in the cached generator."""
from segmented import Compression
from wots_chains import (KEY,STACK,RESULT,RETURN,agrees,angr,blob,c,integer,load,require,wrbytes)


def verify(env,path,count):
    n = env.n
    suffix = f'Kj{n:x}_EB6_'.encode()
    funcs = [env.image.function(name+suffix,b'8arm_wide') for name in (b'11fors_leaves',b'17step4_shared_head')]
    s = env.blank(funcs[0][0])
    state,sk,ad = [KEY+0x290000+j*65536 for j in range(3)]
    first = blob('first_fors_index',4)
    for j,v in enumerate((state,sk,ad,first.zero_extend(32),RESULT,count)):
        setattr(s.regs,f'x{j}',v)
    secret,native = blob('secret_seed',n),blob('fors_address',32)
    initial = [blob('sha256_seed_word',4) for _ in range(8)]
    wrbytes(s,state,c.Concat(*(v.reversed for v in initial)))
    wrbytes(s,sk,secret)
    wrbytes(s,ad,native)
    tree,layer,kp = [native.get_bytes(o,l).reversed for o,l in ((0,8),(8,4),(16,4))]
    sha = Compression(16,None)
    def digest(typ,idx,value):
        msg = c.Concat(layer[7:0],tree,c.BVV(typ,8),kp,c.BVV(0,32),idx,value)
        used = msg.size()//8
        padding = b'\x80'+bytes(61-used)+((64+used)*8).to_bytes(2,'big')
        return c.Concat(*sha.block(initial,c.Concat(msg,c.BVV(padding)))).get_bytes(0,n)
    expected = [digest(3,first+j,digest(6,first+j,secret)) for j in range(count)]
    for pc,words in funcs:
        sha.hooks(env.project,path,pc,words)
    abi = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    def guard(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),STACK),(RESULT,RESULT+n*count)]
        if event=='mem_read':
            cp,cs = env.const
            spans += [(cp,cp+cs),(state,state+32),(sk,sk+n),(ad,ad+32)]
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'SHA-2 leaf generator memory extent')
    for event in ('mem_read','mem_write'):
        s.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:guard(st,e))
    for _ in range(1600*(count+1)):
        pc = s.addr
        if pc==RETURN:
            for j,v in enumerate(expected):
                agrees(s,load(s,RESULT+j*n,n),v,'generated SHA-2 FORS leaf')
            agrees(s,s.regs.sp,STACK,'SHA-2 leaf generator SP')
            for j,v in enumerate(abi,18):
                agrees(s,getattr(s.regs,f'x{j}'),v,'SHA-2 leaf generator ABI')
            for j,v in enumerate(simd,8):
                agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'SHA-2 leaf generator SIMD ABI')
            return
        require(any(p<=pc<p+4*len(ws) for p,ws in funcs),'unknown SHA-2 leaf generator call')
        nx = env.project.factory.successors(s)
        require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'input-dependent SHA-2 leaf path')
        s = nx.flat_successors[0]
    raise ValueError('SHA-2 leaf generator failed to return')
