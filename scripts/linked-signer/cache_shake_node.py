"""Check the linked SHAKE XMSS node's dense tree construction at each reachable height."""
from reject import branch
from wots_chains import (KEY, STACK, RESULT, RETURN, agrees, angr, blob, c, integer, load,
                         put, require, return_call, wrbytes)


def verify(env, height):
    n = env.n
    suffix = f'Kj{n:x}_EB8_'.encode()
    def fn(stem):
        return env.fun(b'4simd'+stem+suffix,b'5cache9shake_ops')
    begin,end = fn(b'9xmss_node')
    fill,parents,single = [fn(stem)[0] for stem in (b'16fill_xmss_leaves',b'10hash_pairs',b'18wots_pk_gen_single')]
    def symbol(name):
        pc, = [a for s,a in env.image.symbols if s.endswith(name)]
        return pc
    alloc,drop,shim = [symbol(name) for name in (b'___rust_alloc',b'___rust_dealloc',b'___rust_no_alloc_shim_is_unstable_v2')]
    vec = None
    if n==16:
        word = int.from_bytes(env.image.read(b'__text',begin+4*25,4),'little')
        vec = branch(begin+4*25,word)
        require(any(pc==vec and b'14spec_from_elemAhj10_' in name for name,pc in env.image.symbols),'missing vector constructor')
    sk,pk,ad = [KEY+0x120000+j*65536 for j in range(3)]
    ident,secret,native = blob('subtree_root_index',4),blob('sk_seed',n),blob('tree_address',32)
    s = env.blank(begin)
    wrbytes(s,sk,secret)
    wrbytes(s,ad,native)
    for j,v in enumerate((sk,ident.zero_extend(32),height,pk,ad)):
        setattr(s.regs,f'x{j}',v)
    s.regs.x8 = RESULT
    abi = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    live = {}
    def guard(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),STACK),(RESULT,RESULT+n),*((p,p+z) for p,z in live.items())]
        if event=='mem_read':
            spans += [(sk,sk+n),(ad,ad+32)]
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'SHAKE XMSS node memory extent')
    for event in ('mem_read','mem_write'):
        s.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:guard(st,e))
    size = 1<<height
    allocated,level = [],0
    current = None
    digest = None
    for _ in range(3*size+300):
        pc = s.addr
        x = [getattr(s.regs,f'x{j}') for j in range(9)]
        if pc==RETURN:
            require(digest is not None and level==height and not live,'incomplete SHAKE XMSS tree')
            agrees(s,load(s,RESULT,n),digest,'returned SHAKE XMSS root')
            agrees(s,s.regs.sp,STACK,'SHAKE XMSS SP')
            for j,v in enumerate(abi,18):
                agrees(s,getattr(s.regs,f'x{j}'),v,'SHAKE XMSS preserved register')
            for j,v in enumerate(simd,8):
                agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'SHAKE XMSS preserved SIMD')
            return
        if pc==shim:
            return_call(s)
        elif pc==alloc or pc==vec:
            count = size>>len(allocated)
            require(height>0 and count>0,'extra SHAKE tree allocation')
            p = KEY+0x300000+len(allocated)*65536
            live[p] = count*n
            allocated.append(p)
            if pc==alloc:
                agrees(s,x[0],count*n,'SHAKE tree allocation size')
                agrees(s,x[1],1,'SHAKE tree allocation alignment')
                return_call(s,p)
            else:
                agrees(s,x[2],count,'SHAKE tree vector length')
                agrees(s,load(s,x[1],16),0,'SHAKE tree vector initializer')
                desc = integer(s,x[0])
                for off,v in ((0,count),(8,p),(16,count)):
                    put(s,desc+off,v,8)
                wrbytes(s,p,c.BVV(0,count*n*8))
                return_call(s)
        elif pc==drop:
            p = integer(s,x[0])
            require(p in live and (p!=current or level==height),'early or invalid tree free')
            agrees(s,x[1],live[p],'SHAKE tree free size')
            agrees(s,x[2],1,'SHAKE tree free alignment')
            del live[p]
            return_call(s)
        elif pc==single:
            require(height==0 and digest is None,'misplaced single SHAKE WOTS leaf')
            args = ([v.reversed for v in secret.chop(64)] if n==16 else [sk])+[pk]
            for j,v in enumerate([RESULT,*args]):
                agrees(s,x[j],v,'SHAKE WOTS leaf input')
            expected = c.Concat(native.get_bytes(0,12),c.BVV(0,32),ident.reversed,c.BVV(0,64))
            agrees(s,load(s,x[len(args)+1],28),expected,'SHAKE WOTS leaf address')
            digest = blob('single_wots_leaf',n)
            wrbytes(s,RESULT,digest)
            return_call(s)
        elif pc in (fill,parents):
            if pc==fill:
                require(height>0 and digest is None and len(allocated)==1,'misplaced SHAKE leaf batch')
                for j,v in enumerate((sk,pk,ad,ident.zero_extend(32)<<height,allocated[0],size)):
                    agrees(s,x[j],v,'SHAKE leaf batch argument')
            else:
                level += 1
                require(digest is not None and level<=height and len(allocated)==level+1,'misplaced SHAKE parent batch')
                agrees(s,load(s,x[1],28),native.get_bytes(0,28),'SHAKE parent batch address')
                count = size>>level
                for j,v in ((0,pk),(2,level),(3,ident.zero_extend(32)<<(height-level)),(4,current),
                            (5,2*count),(6,allocated[-1]),(7,count)):
                    agrees(s,x[j],v,'SHAKE parent batch argument')
                agrees(s,load(s,current,2*count*n),digest,'changed SHAKE child array')
            count = size>>level
            current = allocated[-1]
            # The callee writes every node. Its result may contain arbitrary bytes.
            digest = blob('complete_tree_level',n*count)
            wrbytes(s,current,digest)
            return_call(s)
        else:
            require(begin<=pc<end,'unexpected SHAKE XMSS callee')
            nx = env.project.factory.successors(s)
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'input-dependent SHAKE XMSS branch')
            s = nx.flat_successors[0]
    raise ValueError('SHAKE XMSS tree failed to return')
