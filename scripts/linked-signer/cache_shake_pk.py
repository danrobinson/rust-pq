"""Check the linked single-key WOTS public key and complete ordered sponge transcript."""
from wots_chains import (KEY,STACK,RESULT,RETURN,agrees,angr,blob,c,integer,load,require,
                         return_call,wrbytes)


def verify(env):
    n = env.n
    def fn(stem):
        return env.fun(b'4simd'+stem+f'Kj{n:x}_EB8_'.encode(),b'5cache9shake_ops')
    begin,end = fn(b'18wots_pk_gen_single')
    secrets,chains = [fn(stem)[0] for stem in (b'7secrets',b'6chains')]
    absorb,finish = [env.fun(b'6Sponge6'+stem,b'6slhdsa8shake256')[0] for stem in (b'absorb',b'finish')]
    sk,pk,ad = [KEY+0x510000+j*65536 for j in range(3)]
    secret,seed,native = blob('secret',n),blob('seed',n),blob('address',32)
    s = env.blank(begin)
    for at,v in ((sk,secret),(pk,seed),(ad,native)):
        wrbytes(s,at,v)
    def seed_args(v,at):
        return [w.reversed for w in v.chop(64)] if n==16 else [at]
    for j,v in enumerate([RESULT,*seed_args(secret,sk),pk,ad]):
        setattr(s.regs,f'x{j}',v)
    abi = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    def guard(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),STACK),(RESULT,RESULT+n)]
        if event=='mem_read':
            cp,cs = env.const
            spans += [(cp,cp+cs),(ad,ad+32),(sk,sk+n),(pk,pk+n)]
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'single WOTS key memory extent')
    for event in ('mem_read','mem_write'):
        s.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:guard(st,e))
    count = 2*n+3
    endpoints = [blob('endpoint',n) for j in range(count)]
    tree,layer,kp = [native.get_bytes(o,l).reversed for o,l in ((0,8),(8,4),(16,4))]
    transcript = [seed,c.Concat(layer,c.BVV(0,32),tree,c.BVV(1,32),kp,c.BVV(0,64)),*endpoints]
    sponge,used,first,values = 0,0,0,None
    result = blob('squeezed_public_key',n)
    finished = False
    for _ in range(1200):
        pc = s.addr
        x = [getattr(s.regs,f'x{j}') for j in range(9)]
        if pc==RETURN:
            require(finished,'missing WOTS squeeze')
            agrees(s,load(s,RESULT,n),result,'WOTS public key')
            agrees(s,s.regs.sp,STACK,'WOTS key SP')
            for j,v in enumerate(abi,18):
                agrees(s,getattr(s.regs,f'x{j}'),v,'WOTS key ABI')
            for j,v in enumerate(simd,8):
                agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'WOTS key SIMD ABI')
            return
        if pc in (secrets,chains):
            args = [*seed_args(seed,pk)]
            if pc==secrets:
                args += seed_args(secret,sk)
                require(values is None and used==first+2 and first<count,'misplaced WOTS secret batch')
            args.append(ad)
            for j,v in enumerate(args,1):
                agrees(s,x[j],v,'single WOTS seed or address')
            j = len(args)+1
            ids = c.Concat(*(c.BVV(first+i,64).reversed for i in range(8)))
            agrees(s,load(s,x[j],64),ids,'single WOTS chain ids')
            if pc==secrets:
                values = blob('prf_values',8*n)
                out = values
            else:
                require(values is not None,'WOTS chains missing PRF')
                agrees(s,load(s,x[j+1],8*n),values,'single WOTS chain inputs')
                agrees(s,load(s,x[j+2],32),0,'single WOTS chain starts')
                agrees(s,load(s,x[j+3],32),c.BVV(b'\x0f\0\0\0'*8),'single WOTS chain ends')
                live = endpoints[first:first+8]
                out = c.Concat(*live,*(blob('unused_endpoint',n) for _ in range(8-len(live))))
                first += len(live)
                values = None
            wrbytes(s,x[0],out)
        elif pc==absorb:
            require(not finished and used<len(transcript) and used<first+2,'out-of-order WOTS absorption')
            data = transcript[used]
            agrees(s,x[2],data.size()//8,'WOTS absorption length')
            agrees(s,load(s,x[1],data.size()//8),data,'WOTS absorption bytes')
            agrees(s,load(s,x[0],208),sponge,'WOTS sponge continuity')
            sponge = blob('updated_wots_sponge',208)
            wrbytes(s,x[0],sponge)
            used += 1
        elif pc==finish:
            require(not finished and used==count+2 and first==count,'incomplete WOTS public key')
            agrees(s,load(s,x[0],208),sponge,'WOTS final sponge')
            agrees(s,x[2],n,'WOTS output length')
            wrbytes(s,x[1],result)
            finished = True
        elif pc in env.stubs:
            env.library(s)
            continue
        else:
            require(begin<=pc<end,'unknown WOTS key callee')
            nx = env.project.factory.successors(s)
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'input-dependent WOTS key path')
            s = nx.flat_successors[0]
            continue
        return_call(s)
    raise ValueError('single WOTS key failed to return')
