"""Check SHA-2 in-place XMSS and FORS parent hashing for the production batch shapes."""
from segmented import Compression
from wots_chains import (KEY,STACK,RESULT,RETURN,agrees,angr,blob,c,integer,load,require,
                         return_call,wrbytes)


def verify(env,path,count,capacity):
    n = env.n
    suffix = f'Kj{n:x}_EB6_'.encode()
    family = b'8arm_wide' if n==16 else b'6paired'
    body = env.image.function(b'10parents_16' if n==16 else b'13parents_batch'+suffix,family)
    funcs = [body]
    kernels = {}
    initial = [blob('seed_word',4 if n==16 else 8) for _ in range(8)]
    if n==16:
        funcs.append(env.image.function(b'17step4_shared_headKj20_EB6_',family))
        sha = Compression(16,None)
    else:
        kernels = {env.fun(name+suffix,family)[0]:k for k,name in
                   ((2,b'16compress_parents'),(4,b'25compress_parents_4_active'))}
    state,ad = KEY+0x460000, KEY+0x461000
    first,native = blob('first_index',4),blob('parent_address',32)
    tree,layer,typ,kp,height = [native.get_bytes(o,l).reversed for o,l in ((0,8),(8,4),(12,4),(16,4),(20,4))]
    s = env.blank(body[0])
    wrbytes(s,state,c.Concat(*(v.reversed for v in initial)))
    wrbytes(s,ad,native)
    for j,v in enumerate((state,ad,first.zero_extend(32),RESULT,capacity,count)):
        setattr(s.regs,f'x{j}',v)
    children = [blob('child',n) for _ in range(2*count)]
    for j,v in enumerate(children):
        wrbytes(s,RESULT+j*n,v)
    blocks,roots = [],[]
    for j in range(count):
        msg = c.Concat(layer[7:0],tree,typ[7:0],kp,height,first+j,*children[2*j:2*j+2])
        block = 64 if n==16 else 128
        used = msg.size()//8
        pad = b'\x80'+bytes(block-3-used)+((block+used)*8).to_bytes(2,'big')
        blocks.append(c.Concat(msg,c.BVV(pad)))
        roots.append(c.Concat(*sha.block(initial,blocks[-1])).get_bytes(0,n) if n==16 else blob('parent',n))
    if n==16:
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
            spans += [(cp,cp+cs),(state,state+32 if n==16 else state+64),(ad,ad+32),(RESULT,RESULT+2*n*count)]
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'SHA-2 parent memory extent')
    for event in ('mem_read','mem_write'):
        s.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:guard(st,e))
    done = 0
    for _ in range(600*(count+1)):
        pc = s.addr
        x = [getattr(s.regs,f'x{j}') for j in range(4)]
        if pc==RETURN:
            expected_count = count if n==16 else count//2*2
            if n!=16:
                agrees(s,x[0],expected_count,'paired SHA-2 parent count')
                require(done==expected_count,'missing SHA-512 compression')
            for j,v in enumerate(roots[:expected_count]+children[expected_count:]):
                agrees(s,load(s,RESULT+j*n,n),v,'SHA-2 in-place parent or retained child')
            agrees(s,s.regs.sp,STACK,'SHA-2 parent SP')
            for j,v in enumerate(abi,18):
                agrees(s,getattr(s.regs,f'x{j}'),v,'SHA-2 parent ABI')
            for j,v in enumerate(simd,8):
                agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'SHA-2 parent SIMD ABI')
            return
        if pc in kernels:
            k = kernels[pc]
            require(done+k<=count,'excess SHA-512 parent compression')
            agrees(s,x[0],state,'SHA-512 parent seed')
            agrees(s,x[2],RESULT+done*n,'SHA-512 parent output index')
            agrees(s,x[3],k,'SHA-512 parent slice length')
            for j in range(k):
                agrees(s,load(s,x[1]+128*j,128),blocks[done+j],'SHA-512 parent compression block')
                wrbytes(s,RESULT+(done+j)*n,roots[done+j])
            done += k
            return_call(s)
        else:
            require(any(p<=pc<p+4*len(ws) for p,ws in funcs),'unknown SHA-2 parent callee')
            nx = env.project.factory.successors(s)
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'input-dependent SHA-2 parent path')
            s = nx.flat_successors[0]
    raise ValueError('SHA-2 parent batch failed to return')
