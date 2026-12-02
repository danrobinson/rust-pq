"""Check the linked single-key WOTS public key and complete ordered sponge transcript."""
from wots_chains import (KEY,STACK,RESULT,RETURN,agrees,angr,blob,c,integer,load,require,
                         return_call,wrbytes)


def verify(env,*,caller=None):
    from cache_chain_loop import verify as verify_chains
    from cache_fors_recover import absorb_field
    from cache_packed_hash import run as run_hash
    from cache_sponge_contract import certified_single
    from cache_sponge_finish import finish as finish_sponge
    from cache_wots_sign import chain_endpoint,secret_input
    from driver import retire_frame
    from signer_inventory import import_stubs
    certified_single(env.image)
    imports = import_stubs(env.image,env.path)
    n = env.n
    def fn(stem):
        return env.fun(b'4simd'+stem+f'Kj{n:x}_EB8_'.encode(),b'5cache9shake_ops')
    begin,end = fn(b'18wots_pk_gen_single')
    secrets,chains = [fn(stem)[0] for stem in (b'7secrets',b'6chains')]
    absorb,finish = [env.fun(b'6Sponge6'+stem,b'6slhdsa8shake256')[0] for stem in (b'absorb',b'finish')]
    def seed_args(v,at):
        return [w.reversed for w in v.chop(64)] if n==16 else [at]
    if caller is None:
        sk,pk,ad = [KEY+0x510000+j*65536 for j in range(3)]
        secret,seed = blob('secret',n),blob('seed',n)
        native = c.Concat(blob('tree_layer',12),c.BVV(0,32),blob('address_tail',12))
        s = env.blank(begin)
        for at,v in ((sk,secret),(pk,seed),(ad,native)):
            wrbytes(s,at,v)
        for j,v in enumerate([RESULT,*seed_args(secret,sk),pk,ad]):
            setattr(s.regs,f'x{j}',v)
    else:
        s = caller
        require(s.addr==begin,'incorrect single WOTS key entry')
        if n==16:
            sk = None
            secret = c.Concat(s.regs.x1.reversed,s.regs.x2.reversed)
        else:
            sk = integer(s,s.regs.x1)
            secret = load(s,sk,n)
        reg = 3 if n==16 else 2
        pk,ad = [integer(s,getattr(s.regs,f'x{j}')) for j in (reg,reg+1)]
        seed,native = load(s,pk,n),load(s,ad,28)
    stack,out_ptr,resume = [integer(s,v) for v in (s.regs.sp,s.regs.x0,s.regs.lr)]
    agrees(s,native.get_bytes(12,4),0,'single WOTS key address type')
    domain = tuple(s.solver.constraints)
    abi = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    def guard(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),stack),(out_ptr,out_ptr+n)]
        if event=='mem_read':
            cp,cs = env.const
            spans += [(cp,cp+cs),(ad,ad+28),(pk,pk+n)]
            if sk is not None:
                spans.append((sk,sk+n))
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'single WOTS key memory extent')
    def watch(st):
        return [(ev,st.inspect.b(ev,when=angr.BP_BEFORE,action=lambda t,e=ev:guard(t,e)))
                for ev in ('mem_read','mem_write')]
    def detach(st):
        for ev,bp in guards:
            st.inspect.remove_breakpoint(ev,bp=bp)
    guards = watch(s)
    count = 2*n+3
    tree,layer,kp = [native.get_bytes(o,l).reversed for o,l in ((0,8),(8,4),(16,4))]
    transcript = [seed,c.Concat(layer,c.BVV(0,32),tree,c.BVV(1,32),kp,c.BVV(0,64))]
    sponge,position,used,first,values = c.BVV(0,1664),0,0,0,None
    result = None
    finished = False
    for _ in range(1200):
        pc = s.addr
        x = [getattr(s.regs,f'x{j}') for j in range(9)]
        if pc==resume:
            require(finished,'missing WOTS squeeze')
            agrees(s,load(s,out_ptr,n),result,'WOTS public key')
            agrees(s,s.regs.sp,stack,'WOTS key SP')
            for j,v in enumerate(abi,18):
                agrees(s,getattr(s.regs,f'x{j}'),v,'WOTS key ABI')
            for j,v in enumerate(simd,8):
                agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'WOTS key SIMD ABI')
            require(not c.Solver().satisfiable(extra_constraints=[*domain,~c.And(*s.solver.constraints)]),
                    'single WOTS key restricted its inputs')
            detach(s)
            return s,result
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
                inputs = [secret_input(seed,native,c.BVV(first+i,32),secret) for i in range(8)]
                outputs = [env.packed_lanes.apply(v) for v in inputs]
                values = c.Concat(*(v.get_bytes(0,n) for v in outputs))
                detach(s)
                s = run_hash(env.project,env.image,imports,n,'secrets',s,fn(b'7secrets'),fn(b'6header'),
                             env.permute,inputs,outputs,permutation_frame=env.packed_lanes.frame)
                guards = watch(s)
                continue
            else:
                require(values is not None,'WOTS chains missing PRF')
                agrees(s,load(s,x[j+1],8*n),values,'single WOTS chain inputs')
                agrees(s,load(s,x[j+2],32),0,'single WOTS chain starts')
                agrees(s,load(s,x[j+3],32),c.BVV(b'\x0f\0\0\0'*8),'single WOTS chain ends')
                frame,ids_ptr,vals,starts,ends,dst,lr = [integer(s,v) for v in
                    (s.regs.sp,x[j],x[j+1],x[j+2],x[j+3],x[0],s.regs.lr)]
                layout = (frame,pk,ad,ids_ptr,vals,starts,ends,dst,lr)
                if layout not in env.wots_chain_frames:
                    env.wots_chain_frames[layout] = verify_chains(env.image,n,imports,layout=layout,env=env)
                retire_frame(s,env.wots_chain_frames[layout],frame)
                out_words = [chain_endpoint(env,seed,native,c.BVV(first+i,32),c.BVV(15,32),values.get_bytes(i*n,n))
                             for i in range(8)]
                out = c.Concat(*out_words)
                wrbytes(s,starts,c.BVV(b'\x0f\0\0\0'*8))
                take = min(8,count-first)
                transcript.extend(out_words[:take])
                first += take
                values = None
            wrbytes(s,x[0],out)
        elif pc==absorb:
            require(not finished and used<len(transcript) and used<first+2,'out-of-order WOTS absorption')
            data = transcript[used]
            agrees(s,x[2],data.size()//8,'WOTS absorption length')
            agrees(s,load(s,x[1],data.size()//8),data,'WOTS absorption bytes')
            agrees(s,load(s,x[0],208),sponge,'WOTS sponge continuity')
            p,src = integer(s,x[0]),integer(s,x[1])
            detach(s)
            s,sponge,position = absorb_field(env,s,env.fun(b'6Sponge6absorb',b'6slhdsa8shake256'),
                                              p,src,data,sponge.get_bytes(0,200),position)
            guards = watch(s)
            used += 1
            continue
        elif pc==finish:
            require(not finished and used==count+2 and first==count,'incomplete WOTS public key')
            agrees(s,load(s,x[0],208),sponge,'WOTS final sponge')
            agrees(s,x[2],n,'WOTS output length')
            mask = (31 << (8*(199-position))) ^ (128 << (8*(199-135)))
            perm = env.packed_lanes.apply(sponge.get_bytes(0,200)^mask)
            result = perm.get_bytes(0,n)
            p,dst = integer(s,x[0]),integer(s,x[1])
            detach(s)
            s = finish_sponge(env,s,p,dst,result,c.BVV(position,64),permutation=perm)
            guards = watch(s)
            finished = True
            continue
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
