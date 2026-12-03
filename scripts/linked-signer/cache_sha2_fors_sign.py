"""Check serial SHA-2 FORS signing from the decoded selections to the returned vector."""
from cache_serial_vec import ByteVec
from wots_chains import (KEY,STACK,RESULT,RETURN,agrees,angr,blob,c,integer,load,
                         put,require,return_call,unsigned,wrbytes)


def verify(env,a,k):
    n = env.n
    suffix = f'Kj{n:x}_EB4_'.encode()
    begin,end = env.fun(b'4fors9fors_sign'+suffix,b'6slhdsa')
    node = env.fun(b'4fors9fors_node'+suffix,b'6slhdsa')[0]
    short = env.fun(b'4hash11thash_short'+suffix,b'6slhdsa')[0]
    decoder = env.fun(b'4util7base_2b',b'6slhdsa')[0]
    reserve, = [addr for name,addr in env.image.symbols if b'7reserve21do_reserve_and_handle' in name and name.endswith(b'6slhdsa')]
    drop = env.fun(b'___rust_dealloc',b'___rustc')[0]
    par,md,sk,ctx,ad,ids,heap = [KEY+0x990000+j*65536 for j in range(7)]
    m = (a*k+7)//8
    s = env.blank(begin)
    for j,v in enumerate((par,md,m,sk,ctx,ad)):
        setattr(s.regs,f'x{j}',v)
    s.regs.x8 = RESULT
    data,native = blob('digest',m),blob('forest_address',32)
    digits = [data[m*8-1-j*a:m*8-(j+1)*a].zero_extend(32-a) for j in range(k)]
    wrbytes(s,md,data)
    wrbytes(s,ad,native)
    put(s,par+28,a,4)
    put(s,par+32,k,4)
    vec = ByteVec(heap)
    decoded,released = False,False
    def guard(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),STACK),(RESULT,RESULT+24),(vec.ptr,vec.ptr+vec.cap)]
        if event=='mem_read':
            cp,cs = env.const
            spans += [(cp,cp+cs),(par+28,par+36),(ad,ad+32),(md,md+m)]
            if decoded and not released:
                spans.append((ids,ids+4*k))
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'serial SHA-2 FORS memory extent')
    for event in ('mem_read','mem_write'):
        s.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:guard(st,e))
    abi = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    expected = []
    for _ in range(6000):
        pc = s.addr
        x = [getattr(s.regs,f'x{j}') for j in range(9)]
        if pc==RETURN:
            require(len(expected)==(a+1)*k and released,'serial FORS incomplete')
            for j,v in enumerate((vec.cap,vec.ptr,len(expected)*n)):
                agrees(s,unsigned(s,RESULT+j*8),v,'serial SHA-2 FORS result descriptor')
            for j,v in enumerate(expected):
                agrees(s,load(s,vec.ptr+j*n,n),v,'serial SHA-2 FORS signature node')
            agrees(s,s.regs.sp,STACK,'serial SHA-2 FORS SP')
            for j,v in enumerate(abi,18):
                agrees(s,getattr(s.regs,f'x{j}'),v,'serial SHA-2 FORS ABI')
            for j,v in enumerate(simd,8):
                agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'serial SHA-2 FORS SIMD ABI')
            return
        if pc==decoder:
            require(not decoded,'duplicate FORS decode')
            for j,v in enumerate((md,m,a,k)):
                agrees(s,x[j],v,'serial SHA-2 FORS decoder arguments')
            for j,v in enumerate(digits):
                s.memory.store(ids+4*j,v,endness='Iend_LE',inspect=False)
            for j,v in enumerate((k,ids,k)):
                put(s,x[8]+8*j,v,8)
            decoded = True
            return_call(s)
        elif pc in (short,node):
            tree,slot = divmod(len(expected),a+1)
            require(decoded and tree<k and (pc==short)==(slot==0),'unexpected serial FORS production order')
            if slot==0:
                idx = (tree<<a)+digits[tree]
                address = c.Concat(native.get_bytes(0,12),c.BVV(6,32).reversed,native.get_bytes(16,4),c.BVV(0,32),idx.reversed)
                agrees(s,x[0],ctx,'serial FORS PRF seed')
                agrees(s,load(s,x[1],28),address,'serial FORS PRF address')
                agrees(s,x[2],sk,'serial FORS PRF secret')
                agrees(s,x[3],n,'serial FORS PRF length')
            else:
                h = slot-1
                idx = (tree<<(a-h))+(c.LShR(digits[tree],h)^1)
                for j,v in enumerate((sk,idx.zero_extend(32),h,ctx)):
                    agrees(s,x[j],v,'serial FORS subtree argument')
                agrees(s,load(s,x[4],28),native.get_bytes(0,28),'serial FORS subtree address')
            expected.append(blob('signature_node',n))
            wrbytes(s,x[8],expected[-1])
            return_call(s)
        elif pc==reserve:
            vec.reserve(s,n)
        elif pc==drop:
            require(decoded and not released,'invalid FORS indices lifetime')
            for j,v in enumerate((ids,4*k,4)):
                agrees(s,x[j],v,'serial FORS digits free')
            released = True
            return_call(s)
        else:
            require(begin<=pc<end,f'unknown serial SHA-2 FORS callee {pc:#x}')
            nx = env.project.factory.successors(s)
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'unresolved serial SHA-2 FORS path')
            s = nx.flat_successors[0]
    raise ValueError('serial SHA-2 FORS signing failed to finish')
