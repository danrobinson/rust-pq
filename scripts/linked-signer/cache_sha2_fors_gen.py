"""Check SHA-256 FORS PRF and leaf hash in the cached generator."""
from segmented import Compression
from wots_chains import (KEY,RESULT,agrees,angr,blob,c,integer,load,require,wrbytes)


def verify(env,path,count,*,caller=None):
    n = env.n
    suffix = f'Kj{n:x}_EB6_'.encode()
    funcs = [env.image.function(name+suffix,b'8arm_wide') for name in (b'11fors_leaves',b'17step4_shared_head')]
    if caller is None:
        s = env.blank(funcs[0][0])
        state,sk,ad = [KEY+0x290000+j*65536 for j in range(3)]
        first = blob('first_fors_index',4)
        dst = RESULT
        for j,v in enumerate((state,sk,ad,first.zero_extend(32),dst,count)):
            setattr(s.regs,f'x{j}',v)
        secret,native = blob('secret_seed',n),blob('fors_address',32)
        initial = [blob('sha256_seed_word',4) for _ in range(8)]
        wrbytes(s,state,c.Concat(*(v.reversed for v in initial)))
        wrbytes(s,sk,secret)
        wrbytes(s,ad,native)
    else:
        s = caller
        require(s.addr==funcs[0][0],'wrong SHA-2 FORS leaf generator entry')
        state,sk,ad,dst = [integer(s,getattr(s.regs,f'x{i}')) for i in (0,1,2,4)]
        agrees(s,s.regs.x5,count,'FORS leaf generator count')
        first = s.regs.w3
        secret,native = load(s,sk,n),load(s,ad,28)
        initial = [word.reversed for word in load(s,state,32).chop(32)]
    stack,resume = integer(s,s.regs.sp),integer(s,s.regs.lr)
    domain = tuple(s.solver.constraints)
    tree,layer,kp = [native.get_bytes(o,l).reversed for o,l in ((0,8),(8,4),(16,4))]
    if env.sha_endpoint_compressor is None:
        env.sha_endpoint_compressor = Compression(16,None)
    sha = env.sha_endpoint_compressor
    def digest(typ,idx,value):
        msg = c.Concat(layer[7:0],tree,c.BVV(typ,8),kp,c.BVV(0,32),idx,value)
        used = msg.size()//8
        padding = b'\x80'+bytes(61-used)+((64+used)*8).to_bytes(2,'big')
        return c.Concat(*sha.block(initial,c.Concat(msg,c.BVV(padding)))).get_bytes(0,n)
    with sha.reference_batch():
        expected = [digest(3,first+j,digest(6,first+j,secret)) for j in range(count)]
    for pc,words in funcs:
        if pc not in env.sha_endpoint_hooks:
            sha.hooks(env.project,path,pc,words,reindex=False)
            env.sha_endpoint_hooks.add(pc)
    abi = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    def guard(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),stack),(dst,dst+n*count)]
        if event=='mem_read':
            cp,cs = env.const
            spans += [(cp,cp+cs),(state,state+32),(sk,sk+n),(ad,ad+32)]
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'SHA-2 leaf generator memory extent')
    guards = [(ev,s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:guard(st,e)))
              for ev in ('mem_read','mem_write')]
    for _ in range(1600*(count+1)):
        pc = s.addr
        if pc==resume:
            for j,v in enumerate(expected):
                agrees(s,load(s,dst+j*n,n),v,'generated SHA-2 FORS leaf')
            agrees(s,s.regs.sp,stack,'SHA-2 leaf generator SP')
            for j,v in enumerate(abi,18):
                agrees(s,getattr(s.regs,f'x{j}'),v,'SHA-2 leaf generator ABI')
            for j,v in enumerate(simd,8):
                agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'SHA-2 leaf generator SIMD ABI')
            for event,bp in guards:
                s.inspect.remove_breakpoint(event,bp=bp)
            require(not c.Solver().satisfiable(extra_constraints=[*domain,~c.And(*s.solver.constraints)]),
                    'FORS leaf generator restricted its inputs')
            return s,expected
        require(any(p<=pc<p+4*len(ws) for p,ws in funcs),'unknown SHA-2 leaf generator call')
        nx = env.project.factory.successors(s)
        require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'input-dependent SHA-2 leaf path')
        s = nx.flat_successors[0]
    raise ValueError('SHA-2 leaf generator failed to return')
