"""Check the serial XMSS signature returned by the linked cached signer's fallback."""
from cache_serial_vec import ByteVec
from cache_serial_wots import Wots
from wots_chains import (KEY,STACK,RESULT,RETURN,agrees,angr,blob,c,integer,load,put,
                         require,return_call,unsigned,wrbytes)


def verify(env,hp,shake):
    n = env.n
    suffix = f'Kj{n:x}_EB{6 if shake else 4}_'.encode()
    family = b'5cache9shake_ops' if shake else b'6slhdsa4xmss'
    begin,end = env.fun(b'9xmss_sign'+suffix,family)
    node = env.fun((b'4simd' if shake else b'')+b'9xmss_node'+f'Kj{n:x}_EB{8 if shake else 4}_'.encode(),family)[0]
    reserve, = [a for name,a in env.image.symbols if b'7reserve21do_reserve_and_handle' in name and name.endswith(b'6slhdsa')]
    shim,alloc,drop = [env.fun(stem,b'___rustc')[0] for stem in
                       (b'___rust_no_alloc_shim_is_unstable_v2',b'___rust_alloc_zeroed',b'___rust_dealloc')]
    par,sk,seed,msg,ad,ids,vals,heap = [KEY+0xac0000+j*65536 for j in range(8)]
    wots = Wots(env,shake,ids)
    wlen = wots.count*n
    vec = ByteVec(heap,vals,wlen)
    s = env.blank(begin)
    index = c.BVS('leaf_index',hp).zero_extend(32-hp)
    args = ((RESULT,hp,msg,sk,index.zero_extend(32),seed,ad) if shake else
            (par,msg,sk,index.zero_extend(32),seed,ad))
    for j,v in enumerate(args):
        setattr(s.regs,f'x{j}',v)
    s.regs.x8 = RESULT
    native,message = blob('xmss_address',32),blob('signed_root',n)
    wrbytes(s,ad,native)
    wrbytes(s,msg,message)
    put(s,par+24,hp,4)
    address = c.Concat(native.get_bytes(0,12),c.BVV(0,32),index.reversed,c.BVV(0,64))
    stored = []
    signature = None
    freed = False
    def guard(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),STACK),(RESULT,RESULT+24),(vec.ptr,vec.ptr+vec.cap)]
        if shake and not freed:
            spans.append((ids,ids+4*wots.count))
        if event=='mem_read':
            spans += [(ad,ad+32),(msg,msg+n),(par+24,par+28)]
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'serial XMSS memory extent')
    for event in ('mem_read','mem_write'):
        s.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:guard(st,e))
    abi = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    for _ in range(300):
        pc = s.addr
        x = [getattr(s.regs,f'x{j}') for j in range(9)]
        if pc==RETURN:
            require(signature is not None and len(stored)==hp and freed==shake,'serial XMSS unfinished')
            for j,v in enumerate((vec.cap,vec.ptr,wlen+hp*n)):
                agrees(s,unsigned(s,RESULT+j*8),v,'serial XMSS vector')
            for j,v in enumerate([*signature.chop(8*n),*stored]):
                agrees(s,load(s,vec.ptr+j*n,n),v,'serial XMSS returned signature')
            agrees(s,s.regs.sp,STACK,'serial XMSS SP')
            for j,v in enumerate(abi,18):
                agrees(s,getattr(s.regs,f'x{j}'),v,'serial XMSS ABI')
            for j,v in enumerate(simd,8):
                agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'serial XMSS SIMD ABI')
            return
        if pc==wots.digits:
            wots.decode(s,message)
        elif pc==wots.sign:
            require(signature is None,'duplicate serial XMSS WOTS signature')
            signature = wots.sign_message(s,message,sk,seed,address,vals,wlen)
        elif pc==node:
            h = len(stored)
            require(signature is not None and h<hp,'misplaced serial XMSS sibling')
            for j,v in enumerate((sk,(c.LShR(index,h)^1).zero_extend(32),h,seed)):
                agrees(s,x[j],v,'serial XMSS sibling arguments')
            agrees(s,load(s,x[4],28),native.get_bytes(0,28),'serial XMSS sibling address')
            stored.append(blob('xmss_sibling',n))
            wrbytes(s,x[8],stored[-1])
            return_call(s)
        elif pc==reserve:
            vec.reserve(s,n)
        elif pc==alloc:
            agrees(s,x[0],wlen,'serial WOTS buffer size')
            agrees(s,x[1],1,'serial WOTS buffer alignment')
            wrbytes(s,vals,c.BVV(0,8*wlen))
            return_call(s,vals)
        elif pc==drop:
            require(shake and not freed and signature is not None,'misplaced WOTS digit deallocation')
            for j,v in enumerate((ids,4*wots.count,4)):
                agrees(s,x[j],v,'serial WOTS digits deallocation')
            freed = True
            return_call(s)
        elif pc==shim:
            return_call(s)
        else:
            require(begin<=pc<end,f'unknown serial XMSS callee {pc:#x}')
            nx = env.project.factory.successors(s)
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'unresolved serial XMSS path')
            s = nx.flat_successors[0]
    raise ValueError('serial XMSS signer failed to finish')
