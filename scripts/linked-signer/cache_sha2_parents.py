"""Check SHA-2 in-place XMSS and FORS parent hashing for the production batch shapes."""
from segmented import Compression
from wots_chains import (KEY,STACK,RESULT,RETURN,agrees,angr,blob,c,integer,load,require,
                         return_call,wrbytes)


def verify(env,path,count,capacity,*,caller=None):
    from contextlib import ExitStack
    from sha2_tree_hash import round_hooks
    n = env.n
    suffix = f'Kj{n:x}_EB6_'.encode()
    family = b'8arm_wide' if n==16 else b'6paired'
    body = env.image.function(b'10parents_16' if n==16 else b'13parents_batch'+suffix,family)
    funcs = [body]
    kernels = {}
    initial = [blob('seed_word',4 if n==16 else 8) for _ in range(8)]
    sha = Compression(n,None)
    if n==16:
        funcs.append(env.image.function(b'17step4_shared_headKj20_EB6_',family))
    else:
        kernels = {env.fun(name+suffix,family)[0]:k for k,name in
                   ((2,b'16compress_parents'),(4,b'25compress_parents_4_active'))}
    state,ad = KEY+0x460000, KEY+0x461000
    first,native = blob('first_index',4),blob('parent_address',32)
    if caller is None:
        s = env.blank(body[0])
        dst = RESULT
        wrbytes(s,state,c.Concat(*(v.reversed for v in initial)))
        wrbytes(s,ad,native)
        for j,v in enumerate((state,ad,first.zero_extend(32),dst,capacity,count)):
            setattr(s.regs,f'x{j}',v)
        children = [blob('child',n) for _ in range(2*count)]
        for j,v in enumerate(children):
            wrbytes(s,dst+j*n,v)
    else:
        s = caller
        require(s.addr==body[0],'wrong live SHA-2 parent entry')
        state,ad,dst = [integer(s,v) for v in (s.regs.x0,s.regs.x1,s.regs.x3)]
        native,first = load(s,ad,28),s.regs.w2
        agrees(s,s.regs.x4,capacity,'SHA-2 parent backing extent')
        agrees(s,s.regs.x5,count,'SHA-2 parent row length')
        width = 32 if n==16 else 64
        initial = [w.reversed for w in load(s,state,width).chop(width)]
        children = [load(s,dst+j*n,n) for j in range(2*count)]
    stack,resume = integer(s,s.regs.sp),integer(s,s.regs.lr)
    domain = tuple(s.solver.constraints)
    tree,layer,typ,kp,height = [native.get_bytes(o,l).reversed for o,l in ((0,8),(8,4),(12,4),(16,4),(20,4))]
    blocks,roots = [],[]
    for j in range(count):
        msg = c.Concat(layer[7:0],tree,typ[7:0],kp,height,first+j,*children[2*j:2*j+2])
        block = 64 if n==16 else 128
        used = msg.size()//8
        pad = b'\x80'+bytes(block-3-used)+((block+used)*8).to_bytes(2,'big')
        blocks.append(c.Concat(msg,c.BVV(pad)))
        roots.append(c.Concat(*sha.block(initial,blocks[-1])).get_bytes(0,n))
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
            spans += [(cp,cp+cs),(state,state+32 if n==16 else state+64),(ad,ad+32),(dst,dst+2*n*count)]
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'SHA-2 parent memory extent')
    def watch(st):
        return [(ev,st.inspect.b(ev,when=angr.BP_BEFORE,action=lambda t,e=ev:guard(t,e)))
                for ev in ('mem_read','mem_write')]
    guards = watch(s)
    with ExitStack() as hooks:
        if n==16:
            for pc,words in funcs:
                hooks.enter_context(round_hooks(env,pc,words,(sha,)))
        done = 0
        for _ in range(600*(count+1)):
            pc = s.addr
            x = [getattr(s.regs,f'x{j}') for j in range(4)]
            if pc==resume:
                expected_count = count if n==16 else count//2*2
                if n!=16:
                    agrees(s,x[0],expected_count,'paired SHA-2 parent count')
                    require(done==expected_count,'missing SHA-512 compression')
                for j,v in enumerate(roots[:expected_count]+children[expected_count:]):
                    agrees(s,load(s,dst+j*n,n),v,'SHA-2 in-place parent or retained child')
                agrees(s,s.regs.sp,stack,'SHA-2 parent SP')
                for j,v in enumerate(abi,18):
                    agrees(s,getattr(s.regs,f'x{j}'),v,'SHA-2 parent ABI')
                for j,v in enumerate(simd,8):
                    agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'SHA-2 parent SIMD ABI')
                require(not c.Solver().satisfiable(extra_constraints=[*domain,~c.And(*s.solver.constraints)]),
                        'SHA-2 parent computation restricted its inputs')
                for event,bp in guards:
                    s.inspect.remove_breakpoint(event,bp=bp)
                return s,roots[:expected_count]
            if pc in kernels:
                k = kernels[pc]
                require(done+k<=count,'excess SHA-512 parent compression')
                agrees(s,x[0],state,'SHA-512 parent seed')
                agrees(s,x[2],dst+done*n,'SHA-512 parent output index')
                agrees(s,x[3],k,'SHA-512 parent slice length')
                for j in range(k):
                    agrees(s,load(s,x[1]+128*j,128),blocks[done+j],'SHA-512 parent compression block')
                from cache_wots_compress import run_digest
                data = integer(s,x[1])
                name = (b'16compress_parents' if k==2 else b'25compress_parents_4_active')+suffix
                kernel = env.image.function(name,family)
                for event,bp in guards:
                    s.inspect.remove_breakpoint(event,bp=bp)
                with round_hooks(env,*kernel,(sha,)):
                    s = run_digest(env,s,[kernel],c.Concat(*roots[done:done+k]),
                                   [(state,state+64),(data,data+128*k)],[],dst+done*n)
                guards = watch(s)
                done += k
            else:
                require(any(p<=pc<p+4*len(ws) for p,ws in funcs),'unknown SHA-2 parent callee')
                nx = env.project.factory.successors(s)
                require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'input-dependent SHA-2 parent path')
                s = nx.flat_successors[0]
        raise ValueError('SHA-2 parent batch failed to return')
