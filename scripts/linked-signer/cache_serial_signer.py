"""Replay the single-worker cached signature from the public digest to the returned allocation."""
from cache_serial_wots import Wots
from sha256_seed import SeedCompression
from wots_batch import READBUF
from wots_chains import (KEY,RESULT,RETURN,STACK,agrees,angr,blob,c,integer,load,put,require,
                         return_call,unsigned,wrbytes)


def verify(env,geometry,shake,hit):
    n = env.n
    h,d,hp,a,k = geometry
    md,tb,lb = (a*k+7)//8,(h-hp+7)//8,(hp+7)//8
    m = md+tb+lb
    nodes = (2<<hp)-1
    family = b'9shake_ops' if shake else b'8sha2_ops'
    def fn(stem,t,part=b'6slhdsa'):
        return env.fun(stem+f'Kj{n:x}_EB{t}_'.encode(),part)[0]
    pc,words = env.image.function(f'16sign_from_digestKj{n:x}_EB6_'.encode(),family)
    forest = fn(b'4simd9fors_sign',8,family) if shake else fn(b'4fors9fors_sign',4)
    forestpk = fn(b'4simd16fors_pk_from_sig',8,family) if shake else fn(b'4fors3arm11pk_from_sig',6)
    xmss = fn(b'9xmss_sign',6,family) if shake else fn(b'4xmss9xmss_sign',4)
    xmsspk = fn(b'16xmss_pk_from_sig',6,family) if shake else fn(b'4xmss16xmss_pk_from_sig',4)
    seedfn = fn(b'4hash8seed_ctx',4) if not shake and n!=16 else None
    decoder = env.fun(b'4util7base_2b',b'6slhdsa')[0]
    alloc,zero,shim,free = [env.fun(stem,b'___rustc')[0] for stem in
                            (b'___rust_alloc',b'___rust_alloc_zeroed',b'___rust_no_alloc_shim_is_unstable_v2',b'___rust_dealloc')]
    available, = [a for name,a in env.image.symbols if b'4pool11PARALLELISM' in name]
    def once(s):
        agrees(s,s.regs.x8,available,'serial worker count Once')
        s.regs.x8 = 0
    acq = words.index(0xf8bfc108)
    env.project.hook(pc+4*acq,once,length=4)
    (par,sk,pk,r,dig,top,sub,out,fs,ids,layerbuf,wids) = [KEY+0xe00000+j*65536 for j in range(12)]
    wots = Wots(env,shake,wids)
    wlen,flen,xlen = wots.count*n,(a+1)*k*n,(wots.count+hp)*n
    length = n+flen+d*xlen
    digest,seed,rnd = blob('digest',m),blob('pk_seed',n),blob('randomizer',n)
    idx = digest.get_bytes(md,tb)[h-hp-1:0].zero_extend(64-h+hp)
    leaf0 = digest.get_bytes(md+tb,lb)[hp-1:0].zero_extend(32-hp)
    def addr(tree,layer,typ,leaf):
        return c.Concat(tree.reversed,c.BVV(layer,32).reversed,c.BVV(typ,32).reversed,leaf.reversed,c.BVV(0,64))
    faddr = addr(idx,0,3,leaf0)
    def layer_keys(j):
        tree = c.LShR(idx,hp*j)
        leaf = c.LShR(idx,hp*(j-1))[hp-1:0].zero_extend(32-hp) if j else leaf0
        return tree,leaf
    ctx = pk if shake else None
    context = None if shake else blob('seed_context',96+n)
    if not shake and n==16:
        compression = SeedCompression(seed)
        compression.install(env.project,pc,words[:acq])
        context = compression.seed
    s = env.blank(pc)
    for j,v in enumerate((par,sk,pk,r,dig,m,top,nodes)):
        setattr(s.regs,f'x{j}',v)
    s.regs.x8 = RESULT
    put(s,STACK,sub if hit else 0,8)
    put(s,STACK+8,nodes if hit else 0,8)
    put(s,par,n,8)
    for j,v in enumerate(geometry):
        put(s,par+16+4*j,v,4)
    wrbytes(s,dig,digest)
    wrbytes(s,pk,seed)
    wrbytes(s,r,rnd)
    put(s,available+8,c.BVS('serial_workers',1).zero_extend(63),8)
    abi = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    live = {}
    expected = [rnd]
    fsrows,layerrows = [],[]
    j = 0
    root = None
    cache_reads = []
    subroot = blob('cached_tree_root',n)
    wrbytes(s,sub+(nodes-1)*n,subroot)
    def guard(st,ev):
        at = getattr(st.inspect,ev+'_address')
        size = getattr(st.inspect,ev+'_length')
        if size is None:
            size = getattr(st.inspect,ev+'_expr').size()//8
        if not isinstance(at,int) and at.symbolic:
            require(ev=='mem_read','serial signer wrote through symbolic pointer')
            for base,value in cache_reads:
                delta = c.simplify(at-base)
                if delta.concrete or st.solver.unique(delta):
                    offset = integer(st,delta)
                    if offset+size<=n:
                        st.memory.store(READBUF,value.get_bytes(offset,size),endness='Iend_BE',inspect=False)
                        st.inspect.mem_read_address = READBUF
                        return
            raise ValueError('serial authentication path used wrong cached node')
        p = integer(st,at)
        spans = [(RESULT,RESULT+24),(integer(st,st.regs.sp),STACK),*((ptr,ptr+size) for ptr,(size,align) in live.items())]
        if ev=='mem_read':
            cp,cs = env.const
            spans += [(cp,cp+cs),(par,par+36),(available,available+16),(r,r+n),(dig,dig+m),
                      (pk,pk+n),(STACK,STACK+16)]
            if hit:
                spans.append((sub+(nodes-1)*n,sub+nodes*n))
        require(any(lo<=p and p+size<=hi for lo,hi in spans),f'serial caller {ev} escaped live storage {p:#x}')
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:guard(st,e))
    def args(x,values):
        for actual,v in zip(x,values):
            if v is not None:
                agrees(s,actual,v,'serial signer argument')
    def alloc_at(p,size,align=1):
        require(p not in live,'reuse of live serial allocation')
        live[p] = size,align
    def rows(p,size,cap,header):
        alloc_at(p,cap)
        result = [blob('signature_node',n) for _ in range(size//n)]
        for i,value in enumerate(result):
            wrbytes(s,p+i*n,value)
        for i,value in enumerate((cap,p,size)):
            put(s,header+8*i,value,8)
        return result
    def checked_seed(p):
        nonlocal ctx
        if ctx is None:
            ctx = integer(s,p)
        agrees(s,p,ctx,'wrong serial seed origin')
        if not shake:
            agrees(s,load(s,ctx,96+n),context,'serial SHA-2 seed state')
    for _ in range(3000):
        at = s.addr
        x = [getattr(s.regs,f'x{i}') for i in range(9)]
        if at==RETURN:
            require(j==d and live=={out:(length,1)} and len(expected)*n==length,'incomplete serial signature')
            for i,v in enumerate((length,out,length)):
                agrees(s,unsigned(s,RESULT+i*8),v,'serial returned descriptor')
            for i,v in enumerate(expected):
                agrees(s,load(s,out+i*n,n),v,'serial returned signature bytes')
            agrees(s,s.regs.sp,STACK,'serial return SP')
            for i,v in enumerate(abi,18):
                agrees(s,getattr(s.regs,f'x{i}'),v,'serial return ABI')
            for i,v in enumerate(simd,8):
                agrees(s,getattr(s.regs,f'q{i}')[63:0],v,'serial return SIMD ABI')
            return
        if at==seedfn:
            args(x,[pk])
            ctx = integer(s,x[8])
            wrbytes(s,ctx,context)
            return_call(s)
        elif at==decoder:
            args(x,[dig,md,a,k])
            alloc_at(ids,4*k,4)
            for i,v in enumerate((k,ids,k)):
                put(s,x[8]+8*i,v,8)
            for i in range(k):
                put(s,ids+4*i,digest[m*8-1-i*a:m*8-(i+1)*a].zero_extend(32-a),4)
            return_call(s)
        elif at in (forest,forestpk):
            signing = at==forest
            require(root is None and bool(fsrows)!=signing,'misordered serial FORS')
            if shake:
                args(x,[par,ids,k,sk,pk] if signing else [par,ids,k,fs,flen,pk])
                require(ids in live,'dangling FORS indices')
                for i in range(k):
                    agrees(s,unsigned(s,ids+4*i,4),digest[m*8-1-i*a:m*8-(i+1)*a].zero_extend(32-a),'serial FORS selection')
            else:
                args(x,[par,dig,md,sk] if signing else [par,fs,flen,dig,md])
                checked_seed(x[4 if signing else 5])
            agrees(s,load(s,x[5 if signing else 6],28),faddr,'serial FORS address')
            if signing:
                fsrows = rows(fs,flen,flen if shake else n*(1<<(k*(a+1)-1).bit_length()),x[8])
                expected.extend(fsrows)
            else:
                for i,v in enumerate(fsrows):
                    agrees(s,load(s,fs+i*n,n),v,'serial FORS recovery signature')
                root = blob('recovered_fors_root',n)
                wrbytes(s,x[8],root)
            return_call(s)
        elif at==xmss or at==xmsspk:
            require(root is not None and j<d-1-int(hit),'unexpected uncached XMSS layer')
            checked_seed(ctx)
            tree,leaf = layer_keys(j)
            base = addr(tree,j,0,c.BVV(0,32))
            if at==xmss:
                if shake:
                    args(x,[None,hp,None,sk,leaf.zero_extend(32),pk])
                    message,ad,header = x[2],x[6],x[0]
                else:
                    args(x,[par,None,sk,leaf.zero_extend(32),ctx])
                    message,ad,header = x[1],x[5],x[8]
                agrees(s,load(s,message,n),root,'serial XMSS message')
                agrees(s,load(s,ad,28),base,'serial XMSS address')
                layerrows = rows(layerbuf,xlen,2*wlen,header)
                expected.extend(layerrows)
            else:
                if shake:
                    args(x,[None,hp,leaf.zero_extend(32),layerbuf,xlen,None,pk,tree])
                    agrees(s,unsigned(s,s.regs.sp,4),j,'serial SHAKE recovery layer')
                    message,dest = x[5],x[0]
                else:
                    args(x,[par,leaf.zero_extend(32),layerbuf,xlen,None,ctx])
                    agrees(s,load(s,x[6],28),base,'serial SHA-2 recovery address')
                    message,dest = x[4],x[8]
                agrees(s,load(s,message,n),root,'serial XMSS recovery message')
                for i,v in enumerate(layerrows):
                    agrees(s,load(s,layerbuf+i*n,n),v,'serial XMSS recovery signature')
                root = blob('recovered_layer_root',n)
                wrbytes(s,dest,root)
                j += 1
            return_call(s)
        elif at==wots.digits:
            if shake:
                alloc_at(wids,4*wots.count,4)
            wots.decode(s,root)
        elif at==wots.sign:
            require(root is not None and d-1-int(hit)<=j<d,'unexpected cached layer')
            tree,leaf = layer_keys(j)
            if shake or n==32:
                alloc_at(layerbuf,wlen)
            checked_seed(ctx)
            signed = wots.sign_message(s,root,sk,ctx,addr(tree,j,0,leaf),layerbuf,wlen)
            expected.extend(signed.chop(8*n))
            cache_reads.clear()
            for level in range(hp):
                offset = (2<<hp)-(2<<(hp-level))+(c.LShR(leaf,level)^1).zero_extend(32)
                node = blob('cached_sibling',n)
                cache_reads.append(((top if j==d-1 else sub)+n*offset,node))
                expected.append(node)
            root = subroot
            j += 1
        elif at in (alloc,zero):
            dest,size = (out,length) if at==alloc else (layerbuf,wlen)
            args(x,[size,1])
            alloc_at(dest,size)
            return_call(s,dest)
        elif at==free:
            p,size,align = (integer(s,v) for v in x[:3])
            require(p!=out and live.pop(p,None)==(size,align),'wrong serial deallocation')
            return_call(s)
        elif at==shim:
            return_call(s)
        elif at in env.stubs:
            env.library(s,max_size=max(flen,xlen))
        else:
            require(pc<=at<pc+4*len(words),f'unknown serial signer callee {at:#x}')
            nx = env.project.factory.successors(s)
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,f'unresolved serial signer branch {at:#x}')
            s = nx.flat_successors[0]
    raise ValueError('serial signer did not return')
