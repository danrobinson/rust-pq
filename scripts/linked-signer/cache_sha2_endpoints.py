"""Check fused WOTS endpoint generators through the SHA-256 instruction circuits."""
from reject import branch
from segmented import Compression
from wots_chains import (KEY,STACK,RESULT,RETURN,agrees,angr,blob,c,integer,load,require,wrbytes)


def verify(env,path,k,*,caller=None):
    n = env.n
    total = {16:640,24:1280,32:2304}[n]
    params = f'Kj{n:x}_'+(f'Kj{total:x}_' if k>1 else '')+'EB6_'
    body = env.image.function(f'16wots_endpoints_{k}{params}'.encode(),b'8arm_wide')
    funcs = {}
    todo = [body]
    by_addr = {a:name for name,a in env.image.symbols if name.startswith(b'__R') and b'8arm_wide' in name}
    while todo:
        p,ws = todo.pop()
        if p in funcs:
            continue
        funcs[p] = ws
        for j,w in enumerate(ws):
            if w>>26 in (5,37):
                target = branch(p+4*j,w)
                if target in by_addr and target not in funcs:
                    todo.append(env.image.function(by_addr[target],b''))
    if caller is None:
        s = env.blank(body[0])
        state,sk,ad = [KEY+0x390000+j*65536 for j in range(3)]
        dst = RESULT
        first,native,secret = blob('first_keypair',4),blob('address',32),blob('secret',n)
        initial = [blob('sha256_seed',4) for _ in range(8)]
        wrbytes(s,sk,secret)
        wrbytes(s,ad,native)
        wrbytes(s,state,c.Concat(*(v.reversed for v in initial)))
        args = (state,sk,ad,dst,total) if k==1 else (state,sk,ad,first.zero_extend(32),dst)
        for j,v in enumerate(args):
            setattr(s.regs,f'x{j}',v)
    else:
        s = caller
        require(s.addr==body[0],'incorrect live WOTS endpoint entry')
        state,sk,ad = [integer(s,v) for v in (s.regs.x0,s.regs.x1,s.regs.x2)]
        dst = integer(s,s.regs.x3 if k==1 else s.regs.x4)
        native,secret = load(s,ad,28),load(s,sk,n)
        initial = [w.reversed for w in load(s,state,32).chop(32)]
        first = s.regs.w3
        if k==1:
            agrees(s,s.regs.x4,total,'live single WOTS endpoint buffer extent')
    stack,resume = integer(s,s.regs.sp),integer(s,s.regs.lr)
    domain = tuple(s.solver.constraints)
    tree,layer = native.get_bytes(0,8).reversed,native.get_bytes(8,4).reversed
    count = 2*n+3
    if env.sha_endpoint_compressor is None:
        env.sha_endpoint_compressor = Compression(16,None)
    sha = env.sha_endpoint_compressor
    prefixes,tails,expected = [],[],[]
    with sha.reference_batch():
        for i in range(k):
            buf,tail_size = dst+i*total,total-22-count*n
            if caller is None:
                prefix,tail = blob('preserved_prefix',22),blob('preserved_padding',tail_size)
                wrbytes(s,buf,prefix)
                wrbytes(s,buf+22+count*n,tail)
            else:
                prefix,tail = load(s,buf,22),load(s,buf+22+count*n,tail_size)
            prefixes.append(prefix)
            tails.append(tail)
            kp = native.get_bytes(16,4).reversed if k==1 else first+i
            for chain in range(count):
                v = secret
                for t in range(16):
                    adr = c.Concat(layer[7:0],tree,c.BVV(5 if t==0 else 0,8),kp,c.BVV(chain,32),c.BVV(max(0,t-1),32))
                    msg = c.Concat(adr,v)
                    used = 22+n
                    pad = b'\x80'+bytes(61-used)+((64+used)*8).to_bytes(2,'big')
                    v = c.Concat(*sha.block(initial,c.Concat(msg,c.BVV(pad)))).get_bytes(0,n)
                expected.append(v)
    for pc,words in funcs.items():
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
        spans = [(integer(st,st.regs.sp),stack),(dst,dst+k*total)]
        if event=='mem_read':
            cp,cs = env.const
            spans += [(cp,cp+cs),(state,state+32),(sk,sk+n),(ad,ad+32)]
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'fused endpoint memory extent')
    guards = [(ev,s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:guard(st,e)))
              for ev in ('mem_read','mem_write')]
    for _ in range(3200*count*k):
        pc = s.addr
        if pc==resume:
            for i in range(k):
                buf = dst+i*total
                agrees(s,load(s,buf,22),prefixes[i],'WOTS endpoint prefix')
                for j in range(count):
                    agrees(s,load(s,buf+22+j*n,n),expected[i*count+j],'SHA-2 WOTS endpoint')
                agrees(s,load(s,buf+22+count*n,total-22-count*n),tails[i],'WOTS endpoint padding')
            agrees(s,s.regs.sp,stack,'SHA-2 endpoint SP')
            for j,v in enumerate(abi,18):
                agrees(s,getattr(s.regs,f'x{j}'),v,'SHA-2 endpoint ABI')
            for j,v in enumerate(simd,8):
                agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'SHA-2 endpoint SIMD ABI')
            require(not c.Solver().satisfiable(extra_constraints=[*domain,~c.And(*s.solver.constraints)]),
                    'SHA-2 endpoints restricted their inputs')
            for ev,bp in guards:
                s.inspect.remove_breakpoint(ev,bp=bp)
            return s,[c.Concat(*expected[i*count:(i+1)*count]) for i in range(k)]
        require(any(p<=pc<p+4*len(ws) for p,ws in funcs.items()),f'unknown fused SHA-2 endpoint callee {pc:#x}')
        nx = env.project.factory.successors(s)
        require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'input-dependent SHA-2 endpoint path')
        s = nx.flat_successors[0]
    raise ValueError('SHA-2 endpoint generator failed to return')
