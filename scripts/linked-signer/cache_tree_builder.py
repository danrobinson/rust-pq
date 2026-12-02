"""Verify the dense top and penultimate XMSS trees built for production signing caches."""
from sha256_seed import SeedCompression
from wots_chains import (KEY,RESULT,RETURN,STACK,agrees,angr,blob,c,integer,load,put,
                         require,return_call,unsigned,wrbytes)


def cases(hp):
    leaves = 1<<hp
    chunks = {max(leaves//(4*w),4) for w in range(2,leaves//4+1)} if hp>=4 else set()
    return [0,*sorted(chunks)]


def verify(env,hp,shake,chunk,zero,*,caller=None,allocation=None):
    n = env.n
    leaves = 1<<hp
    nodes = 2*leaves-1
    family = b'9shake_ops' if shake else b'8sha2_ops'
    entry,words = env.image.function(b'15build_xmss_tree'+env.suffix,family)
    available, = [p for name,p in env.image.symbols if b'4pool11PARALLELISM' in name]
    def once(st):
        agrees(st,st.regs.x8,available,'builder parallelism Once')
        st.regs.x8 = 0
    acq = words.index(0xf8bfc108)
    if caller is None:
        env.project.hook(entry+4*acq,once,length=4)
    shim,alloc,calloc,free = [env.fun(name,b'___rustc')[0] for name in
                              (b'___rust_no_alloc_shim_is_unstable_v2',b'___rust_alloc',b'___rust_alloc_zeroed',b'___rust_dealloc')]
    execute = env.fun(b'21build_leaves_parallel'+f'Kj{n:x}_Es_0EB4_'.encode(),b'4pool7executeNCINvNtNtB4_5cache'+family)[0]
    iterdrop, = [p for name,p in env.image.symbols if b'8IntoIter' in name and b'4Drop4drop' in name
                 and b'8OnceLock' in name and f'3VecAhj{n:x}_'.encode() in name]
    dropend = env.image.starts[env.image.starts.index(iterdrop)+1]
    suffix4 = f'Kj{n:x}_EB4_'.encode()
    suffix8 = f'Kj{n:x}_EB8_'.encode()
    if shake:
        fill = env.fun(b'4simd16fill_xmss_leaves'+suffix8,family)[0]
        parent = env.fun(b'4simd10hash_pairs'+suffix8,family)[0]
    else:
        fill = env.fun(b'4wots3arm6pk_gen'+env.suffix,b'6slhdsa')[0] if n==16 else None
        parent = env.fun(b'4hash10thash_pair'+suffix4,b'6slhdsa')[0]
    seedfn = env.fun(b'4hash8seed_ctx'+suffix4,b'6slhdsa')[0] if not shake and n>16 else None
    endpoint = env.fun(b'16wots_endpoints_1'+env.suffix,b'8arm_wide')[0] if seedfn else None
    compress = env.fun(b'15compress_tlen_1'+env.suffix,b'4wots3arm')[0] if seedfn else None
    sk,pk,buf,slots,batches = [KEY+0x2100000+i*65536 for i in range(5)]
    secret,seed,layer,tree = blob('secret',n),blob('public_seed',n),blob('layer',4),blob('tree',8)
    backing = [blob('xmss_node',n) for _ in range(nodes)]
    ctx = pk if shake else None
    context = blob('seed_context',96+n)
    num_chunks = (leaves+chunk-1)//chunk if chunk else 0
    threads = blob('available_threads',8)
    workers = c.If(c.ULT(threads,leaves//4),threads,c.BVV(leaves//4,64))
    s = env.blank(entry) if caller is None else caller
    if caller is not None:
        require(hp<4 and chunk==0 and s.addr==entry and allocation is not None,
                'unexpected live cache tree builder')
        buf = allocation
        sk,pk = [integer(s,getattr(s.regs,f'x{i}')) for i in (3,4)]
        secret,seed,layer,tree = load(s,sk,n),load(s,pk,n),s.regs.w1,s.regs.x2
        agrees(s,s.regs.x0,hp,'live cache tree height')
        ctx = pk if shake else None
    if not shake and n==16:
        sh = SeedCompression(seed)
        prefix_sites = range(entry,entry+4*acq,4)
        require(not any(env.project.is_hooked(at) for at in prefix_sites),'unexpected SHA-2 builder prefix hook')
        sh.install(env.project,entry,words[:acq])
        prefix_hooks = [at for at in prefix_sites if env.project.is_hooked(at)]
        context = sh.seed
    if hp>=4:
        if chunk:
            choices = [w for w in range(2,leaves//4+1) if max(4,leaves//(4*w))==chunk]
            require(choices,'invalid test worker partition')
            s.add_constraints(c.UGE(threads,min(choices)))
            if max(choices)!=leaves//4:
                s.add_constraints(c.ULE(threads,max(choices)))
        else:
            s.add_constraints(c.ULT(threads,2))
    if caller is None:
        put(s,available+8,threads,8)
        for i,v in enumerate((hp,layer.zero_extend(32),tree,sk,pk)):
            setattr(s.regs,f'x{i}',v)
        s.regs.x8 = RESULT
        wrbytes(s,pk,seed)
        wrbytes(s,sk,secret)
    stack,resume,result = [integer(s,v) for v in (s.regs.sp,s.regs.lr,s.regs.x8)]
    domain = tuple(s.solver.constraints)
    saved = [getattr(s.regs,f'x{i}') for i in range(18,31)]
    simd = [getattr(s.regs,f'd{i}') for i in range(8,16)]
    live = {}
    def guard(st,ev):
        at = integer(st,getattr(st.inspect,ev+'_address'))
        length = getattr(st.inspect,ev+'_length')
        if length is None:
            length = getattr(st.inspect,ev+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),stack),(result,result+24),*((p,p+v) for p,v in live.items())]
        if ev=='mem_read':
            cp,cs = env.const
            spans += [(cp,cp+cs),(pk,pk+n),(sk,sk+n),(available,available+16)]
        require(any(lo<=at and at+length<=hi for lo,hi in spans),'cache tree access outside live allocations')
    def watch(st):
        return [(ev,st.inspect.b(ev,when=angr.BP_BEFORE,action=lambda t,e=ev:guard(t,e)))
                for ev in ('mem_read','mem_write')]
    guards = watch(s)
    def replay(call,*args,**kwargs):
        nonlocal s,guards
        for ev,bp in guards:
            s.inspect.remove_breakpoint(ev,bp=bp)
        s,value = call(*args,**kwargs)
        guards = watch(s)
        return value
    def args(actual,expected):
        for arg,v in zip(actual,expected):
            if v is not None:
                agrees(s,arg,v,'cache tree argument')
    def check_ctx(p):
        nonlocal ctx
        if ctx is None:
            ctx = integer(s,p)
        agrees(s,p,ctx,'cache tree seed pointer')
        if not shake:
            agrees(s,load(s,ctx,n+96),context,'cache tree seed state')
    def addr(typ=0,kp=0,h=0,idx=0):
        return c.Concat(tree.reversed,layer.reversed,*(c.BVV(v,32).reversed for v in (typ,kp,h,idx)))
    written,z,pos = 0,1,0
    wots_values = None
    payload = (2*n+3)*n
    total = {16:640,24:1280,32:2304}[n]
    checkpoint = entry+4*(next(i for i,w in enumerate(words) if w&0xffe0fc00==0x9ac00800)+4)
    for _ in range(28*leaves+400):
        at = s.addr
        x = [getattr(s.regs,f'x{i}') for i in range(9)]
        if at==resume:
            require(written==leaves and z==hp+1 and live=={buf:n*nodes},'incomplete cache tree')
            for i,v in enumerate((nodes,buf,nodes)):
                agrees(s,unsigned(s,result+i*8),v,'cache tree descriptor')
            for i,v in enumerate(backing):
                agrees(s,load(s,buf+n*i,n),v,'cache tree returned node')
            for i,v in enumerate(saved,18):
                agrees(s,getattr(s.regs,f'x{i}'),v,'cache tree ABI')
            for i,v in enumerate(simd,8):
                agrees(s,getattr(s.regs,f'd{i}'),v,'cache tree SIMD ABI')
            agrees(s,s.regs.sp,stack,'cache tree SP')
            require(not c.Solver().satisfiable(extra_constraints=[*domain,~c.And(*s.solver.constraints)]),
                    'cache tree builder restricted its inputs')
            for ev,bp in guards:
                s.inspect.remove_breakpoint(ev,bp=bp)
            if not shake and n==16:
                for address in prefix_hooks:
                    env.project.unhook(address)
            return s,backing
        if at==checkpoint:
            # Normalize only after checking the actual division and max result.
            agrees(s,x[8],chunk,'builder worker partition')
            s.regs.x8 = chunk
        if at==seedfn:
            args(x,[pk])
            ctx = integer(s,x[8])
            if caller is not None:
                from sha2_tree_hash import replay_seed
                context = replay(replay_seed,env,s,seed)
                continue
            wrbytes(s,ctx,context)
            return_call(s)
        elif at==shim:
            return_call(s)
        elif at in (alloc,calloc):
            p,size,align = (buf,n*nodes,1) if not live else (slots,32*num_chunks,8)
            require(size and p not in live,'extra cache tree allocation')
            args(x,[size,align])
            live[p] = size
            if at==calloc:
                for i in range(0,size,128):
                    wrbytes(s,p+i,c.BVV(0,8*min(128,size-i)))
            return_call(s,p)
        elif at==zero:
            args(x,[None,total])
            for i in range(0,total,128):
                wrbytes(s,x[0]+i,c.BVV(0,8*min(128,total-i)))
            return_call(s)
        elif at==execute:
            require(chunk and not written,'unexpected tree builder worker dispatch')
            args(x,[workers,1])
            ticket,vec,width,count,key,seedctx,ad = [unsigned(s,x[2]+i*8) for i in range(7)]
            agrees(s,unsigned(s,ticket),0,'builder initial ticket')
            for i,v in enumerate((num_chunks,slots,num_chunks)):
                agrees(s,unsigned(s,vec+8*i),v,'builder captured vector')
            agrees(s,unsigned(s,width),chunk,'builder chunk size')
            agrees(s,unsigned(s,count),leaves,'builder leaf count')
            agrees(s,key,sk,'builder worker secret seed')
            check_ctx(seedctx)
            agrees(s,load(s,ad,28),addr(),'builder worker address')
            for i in range(num_chunks):
                row,base = slots+32*i,batches+i*65536
                agrees(s,unsigned(s,row),3,'builder cell initial Once')
                length = min(chunk,leaves-i*chunk)
                live[base] = n*length
                for j,v in enumerate((0,length,base,length)):
                    put(s,row+8*j,v,8)
                for j in range(length):
                    wrbytes(s,base+n*j,backing[i*chunk+j])
            written = leaves
            return_call(s)
        elif at==free:
            p = integer(s,x[0])
            require((p>=batches or p==slots) and p in live,'invalid tree chunk release')
            args(x,[p,live.pop(p),8 if p==slots else 1])
            return_call(s)
        elif at==iterdrop:
            require(live=={buf:n*nodes,slots:32*num_chunks},'live batches at iterator cleanup')
            for i,v in enumerate((slots,slots+32*num_chunks,num_chunks,slots+32*num_chunks,num_chunks)):
                agrees(s,unsigned(s,x[0]+8*i),v,'exhausted cache builder iterator')
            nx = env.project.factory.successors(s)
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'unresolved exhausted iterator')
            s = nx.flat_successors[0]
        elif at==fill:
            require(not chunk and written<leaves,'unexpected serial tree leaf')
            if shake:
                args(x,[sk,pk,None,0,buf,leaves])
                agrees(s,load(s,x[2],28),addr(),'cache SHAKE leaf address')
                from cache_shake_leaves import fill_certified
                for ev,bp in guards:
                    s.inspect.remove_breakpoint(ev,bp=bp)
                s,backing[:leaves] = fill_certified(env,s,leaves)
                guards = watch(s)
                written = leaves
                continue
            else:
                args(x,[sk])
                check_ctx(x[1])
                agrees(s,load(s,x[2],28),addr(kp=written),'cache WOTS address')
                if caller is not None:
                    from cache_sha2_tree_batch import verify as build_leaf
                    backing[written] = replay(build_leaf,env,0,zero,caller=s)
                    written += 1
                    continue
                wrbytes(s,x[8],backing[written])
                written += 1
            return_call(s)
        elif at==endpoint:
            require(not chunk and written<leaves and wots_values is None,'unexpected cache WOTS endpoints')
            args(x,[ctx+(96 if n==32 else 64),sk,None,None,total])
            agrees(s,load(s,x[2],28),addr(kp=written),'cache endpoint address')
            scratch = integer(s,x[3])
            agrees(s,load(s,scratch,total),0,'cache WOTS frame initialization')
            if caller is not None:
                from cache_sha2_endpoints import verify as endpoints
                wots_values, = replay(endpoints,env,env.path,1,caller=s)
                continue
            wots_values = blob('endpoints',payload)
            for i in range(0,payload,n):
                wrbytes(s,scratch+22+i,wots_values.get_bytes(i,n))
            return_call(s)
        elif at==compress:
            require(wots_values is not None,'missing cache WOTS endpoint batch')
            check_ctx(x[1])
            agrees(s,load(s,x[2],28),addr(kp=written),'cache WOTS public key address')
            agrees(s,load(s,x[3],total),c.Concat(c.BVV(0,176),wots_values,c.BVV(0,(total-22-payload)*8)),'cache WOTS endpoint frame')
            if caller is not None:
                from cache_wots_compress import replay_digest
                size = 22+payload
                header = c.Concat(layer[7:0],tree,c.BVV(1,8),c.BVV(written,32),c.BVV(0,64))
                pad = b'\x80'+bytes(total-size-3)+((128+size)*8).to_bytes(2,'big')
                backing[written] = replay(replay_digest,env,s,c.Concat(header,wots_values,c.BVV(pad)))
                wots_values = None
                written += 1
                continue
            wrbytes(s,x[0],backing[written])
            wots_values = None
            written += 1
            return_call(s)
        elif at==parent:
            require(written==leaves and z<=hp,'misplaced cache tree parent')
            count = leaves>>z
            prev,cur = 2*leaves-4*count,2*leaves-2*count
            require(0<=prev and prev+2*count==cur and cur+count<=nodes,
                    'dense child and parent slices escape the tree allocation')
            if shake:
                args(x,[pk,None,z,0,buf+n*prev,2*count,buf+n*cur,count])
                agrees(s,load(s,x[1],28),addr(),'cache SHAKE parent base address')
                for i in range(2*count):
                    agrees(s,load(s,buf+n*(prev+i),n),backing[prev+i],'cache child value')
                from cache_shake_parents import verify as hash_parents
                for ev,bp in guards:
                    s.inspect.remove_breakpoint(ev,bp=bp)
                s,parents = hash_parents(env,count,zero,caller=s)
                backing[cur:cur+count] = parents.chop(n*8)
                guards = watch(s)
                z += 1
                continue
            else:
                check_ctx(x[0])
                agrees(s,load(s,x[1],28),addr(2,h=z,idx=pos),'cache SHA-2 parent address')
                for i in range(2):
                    agrees(s,load(s,x[2+i],n),backing[prev+2*pos+i],'cache SHA-2 child')
                if caller is not None:
                    from sha2_tree_hash import replay_tweak
                    backing[cur+pos] = replay(replay_tweak,env,s,'pair')
                else:
                    wrbytes(s,x[8],backing[cur+pos])
                pos += 1
                if pos==count:
                    z,pos = z+1,0
                if caller is not None:
                    continue
            return_call(s)
        elif at in env.stubs:
            env.library(s,max_size=max(8192,leaves*n))
        else:
            require(entry<=at<entry+4*len(words) or iterdrop<=at<dropend,f'unknown cache tree callee {at:#x}')
            nx = env.project.factory.successors(s,extra_stop_points={checkpoint})
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,f'unresolved cache tree branch {at:#x}')
            s = nx.flat_successors[0]
    raise ValueError('cache tree builder did not return')
