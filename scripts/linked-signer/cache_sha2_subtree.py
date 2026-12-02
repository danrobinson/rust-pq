"""Check each small SHA-2 FORS subtree's leaf batch, in-place levels and scalar tails."""
from wots_chains import (KEY,RESULT,agrees,angr,blob,c,integer,load,require,
                         return_call,wrbytes)


def verify(env,height,zero,paired=True,*,caller=None):
    n = env.n
    suffix = f'Kj{n:x}_EB6_'.encode()
    begin,end = env.fun(b'4fors3arm7subtree'+suffix,b'6slhdsa')
    leaves = env.fun(b'8arm_wide11fors_leaves'+suffix,b'6slhdsa')[0]
    parents = env.fun(b'8arm_wide10parents_16' if n==16 else b'6paired13parents_batch'+suffix,b'6slhdsa')[0]
    scalar = env.fun(b'4hash10thash_pair'+f'Kj{n:x}_EB4_'.encode(),b'6slhdsa')[0]
    if caller is None:
        sk,seed,ad = [KEY+0x610000+j*65536 for j in range(3)]
        native,secret,ident = blob('adrs',32),blob('secret_seed',n),blob('root_index',4)
        s = env.blank(begin)
        for j,v in enumerate((sk,ident.zero_extend(32),height,seed,ad)):
            setattr(s.regs,f'x{j}',v)
        s.regs.x8 = RESULT
        wrbytes(s,seed,blob('full_sha2_seed_context',96+n))
        wrbytes(s,sk,secret)
        wrbytes(s,ad,native)
    else:
        s = caller
        require(s.addr==begin,'wrong SHA-2 FORS subtree entry')
        sk,seed,ad = [integer(s,getattr(s.regs,f'x{i}')) for i in (0,3,4)]
        ident = s.regs.w1
        agrees(s,s.regs.w2,height,'FORS subtree height')
        native,secret = load(s,ad,28),load(s,sk,n)
    stack,dst,resume = [integer(s,v) for v in (s.regs.sp,s.regs.x8,s.regs.lr)]
    domain = tuple(s.solver.constraints)
    abi = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    def guard(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),stack),(dst,dst+n)]
        if event=='mem_read':
            spans += [(sk,sk+n),(ad,ad+32)]
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'small FORS subtree memory extent')
    def watch(st):
        return [(ev,st.inspect.b(ev,when=angr.BP_BEFORE,action=lambda t,e=ev:guard(t,e)))
                for ev in ('mem_read','mem_write')]
    def unwatch(st):
        for event,bp in guards:
            st.inspect.remove_breakpoint(event,bp=bp)
    guards = watch(s)
    ptr,level,done = None,0,0
    roots = []
    for _ in range(30*(1<<height)+80):
        pc = s.addr
        x = [getattr(s.regs,f'x{j}') for j in range(9)]
        if pc==resume:
            require(level==height and done==len(roots)==1,'incomplete FORS subtree')
            agrees(s,load(s,dst,n),roots[0],'returned small FORS root')
            agrees(s,s.regs.sp,stack,'small FORS SP')
            for j,v in enumerate(abi,18):
                agrees(s,getattr(s.regs,f'x{j}'),v,'small FORS ABI')
            for j,v in enumerate(simd,8):
                agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'small FORS SIMD ABI')
            unwatch(s)
            require(not c.Solver().satisfiable(extra_constraints=[*domain,~c.And(*s.solver.constraints)]),
                    'FORS subtree restricted its inputs')
            return s,roots[0]
        if pc==leaves:
            require(ptr is None,'duplicate FORS leaf batch')
            agrees(s,x[0],seed+(96 if n==32 else 64),'FORS leaf hash context')
            agrees(s,load(s,x[1],n),secret,'FORS leaf secret')
            agrees(s,load(s,x[2],28),native.get_bytes(0,28),'FORS leaf address')
            agrees(s,x[3][31:0],ident<<height,'FORS first leaf')
            done = 1<<height
            agrees(s,x[5],done,'FORS leaf count')
            ptr = integer(s,x[4])
            if paired:
                from cache_sha2_fors_gen import verify as generate
                unwatch(s)
                s,roots = generate(env,env.path,done,caller=s)
                guards = watch(s)
                continue
            roots = [blob('fors_leaf',n) for j in range(done)]
            for j,v in enumerate(roots):
                wrbytes(s,ptr+j*n,v)
            return_call(s)
        elif pc==parents:
            require(ptr is not None and done==len(roots) and level<height,'skipped FORS siblings')
            level += 1
            children = roots
            count = 1<<(height-level)
            first = ident<<(height-level)
            prefix = c.Concat(native.get_bytes(0,20),c.BVV(level,32).reversed)
            agrees(s,x[0],seed+(64 if n==16 else 0),'FORS parent state')
            agrees(s,load(s,x[1],28),c.Concat(prefix,native.get_bytes(24,4)),'FORS parent batch address')
            for j,v in ((2,first.zero_extend(32)),(3,ptr),(4,128),(5,count)):
                agrees(s,x[j],v,'FORS parent batch argument')
            for j,v in enumerate(children):
                agrees(s,load(s,ptr+j*n,n),v,'FORS level child')
            if paired:
                from cache_sha2_parents import verify as hash_parents
                unwatch(s)
                s,packed = hash_parents(env,env.path,count,128,caller=s)
                guards = watch(s)
                done = len(packed)
                roots = packed+[None]*(count-done)
                continue
            roots = [blob('fors_parent',n) for _ in range(count)]
            done = count if n==16 else 0
            for j,v in enumerate(roots[:done]):
                wrbytes(s,ptr+j*n,v)
            return_call(s,done if n!=16 else None)
        elif pc==scalar:
            require(level>0 and done<len(roots),'extra FORS parent')
            agrees(s,x[0],seed,'FORS scalar parent context')
            expected = c.Concat(prefix,(first+done).reversed)
            agrees(s,load(s,x[1],28),expected,'FORS scalar parent address')
            for j in (0,1):
                agrees(s,load(s,x[2+j],n),children[2*done+j],'FORS scalar child')
            if paired:
                from sha2_tree_hash import replay_tweak
                unwatch(s)
                s,roots[done] = replay_tweak(env,s,'pair')
                guards = watch(s)
                done += 1
                continue
            wrbytes(s,x[8],roots[done])
            done += 1
            return_call(s)
        elif pc==zero:
            agrees(s,x[1],128*n,'small FORS zero extent')
            wrbytes(s,x[0],c.BVV(0,8*128*n))
            return_call(s)
        else:
            require(begin<=pc<end,'unknown small FORS callee')
            nx = env.project.factory.successors(s)
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'input-dependent small FORS path')
            s = nx.flat_successors[0]
    raise ValueError('small FORS dispatch failed to return')
