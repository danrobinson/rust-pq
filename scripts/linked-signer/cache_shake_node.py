"""Check the linked SHAKE XMSS node's dense tree construction at each reachable height."""
from driver import load_blocks,store_blocks
from reject import branch
from wots_chains import (KEY, STACK, RESULT, RETURN, agrees, angr, blob, c, integer, load,
                         require, return_call, wrbytes)


def verify(env,height,imports,*,caller=None):
    n = env.n
    require(0<=height<=9,'unsupported SHAKE XMSS subtree height')
    suffix = f'Kj{n:x}_EB8_'.encode()
    def fn(stem):
        return env.fun(b'4simd'+stem+suffix,b'5cache9shake_ops')
    begin,end = fn(b'9xmss_node')
    fill,parents,single = [fn(stem)[0] for stem in (b'16fill_xmss_leaves',b'10hash_pairs',b'18wots_pk_gen_single')]
    allowed = [(begin,end)]
    drop = env.fun(b'___rust_dealloc',b'___rustc')[0]
    for stem in (b'___rust_alloc',b'___rdl_alloc',b'___rust_alloc_zeroed',b'___rdl_alloc_zeroed',
                   b'___rust_dealloc',b'___rdl_dealloc',b'___rust_no_alloc_shim_is_unstable_v2'):
        name, = [s for s,a in env.image.symbols if s.endswith(stem)]
        allowed.append(env.fun(name,b''))
    if n==16:
        word = int.from_bytes(env.image.read(b'__text',begin+4*25,4),'little')
        vec = branch(begin+4*25,word)
        name, = [name for name,pc in env.image.symbols if pc==vec and b'14spec_from_elemAhj10_' in name]
        allowed.append(env.fun(name,b''))
    if caller is None:
        sk,pk,ad = [KEY+0x120000+j*65536 for j in range(3)]
        ident,secret,native = blob('subtree_root_index',4),blob('sk_seed',n),blob('tree_address',32)
        s = env.blank(begin)
        wrbytes(s,sk,secret)
        wrbytes(s,pk,blob('pk_seed',n))
        wrbytes(s,ad,native)
        for j,v in enumerate((sk,ident.zero_extend(32),height,pk,ad)):
            setattr(s.regs,f'x{j}',v)
        s.regs.x8 = RESULT
    else:
        s = caller
        require(s.addr==begin,'unexpected live SHAKE node entry')
        sk,pk,ad = [integer(s,v) for v in (s.regs.x0,s.regs.x3,s.regs.x4)]
        secret,native,ident = load(s,sk,n),load(s,ad,32),s.regs.w1
        agrees(s,s.regs.x1,ident.zero_extend(32),'live leaf index width')
        agrees(s,s.regs.x2,height,'live leaf height')
    stack,out,resume = [integer(s,v) for v in (s.regs.sp,s.regs.x8,s.regs.lr)]
    seed = load(s,pk,n)
    domain = tuple(s.solver.constraints)
    abi = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    live = {}
    require(not s.globals.get('xmss_temporaries'),'nested XMSS node allocation scope')
    def guard(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),stack),(out,out+n),*((p,p+z) for p,z in live.items())]
        if event=='mem_read':
            spans += [(sk,sk+n),(ad,ad+32)]
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'SHAKE XMSS node memory extent')
    def watch(st):
        return [(ev,st.inspect.b(ev,when=angr.BP_BEFORE,action=lambda t,e=ev:guard(t,e)))
                for ev in ('mem_read','mem_write')]
    guards = watch(s)
    size = 1<<height
    allocated,level = [],0
    current = None
    digest = None
    for _ in range(3*size+300):
        pc = s.addr
        x = [getattr(s.regs,f'x{j}') for j in range(9)]
        if pc==drop:
            p = integer(s,x[0])
            require(p in live,'unowned SHAKE tree vector')
            agrees(s,x[1],live[p],'SHAKE tree free size')
            agrees(s,x[2],1,'SHAKE tree free alignment')
        if pc==resume:
            require(digest is not None and level==height and not live,'incomplete SHAKE XMSS tree')
            agrees(s,load(s,out,n),digest,'returned SHAKE XMSS root')
            agrees(s,s.regs.sp,stack,'SHAKE XMSS SP')
            for j,v in enumerate(abi,18):
                agrees(s,getattr(s.regs,f'x{j}'),v,'SHAKE XMSS preserved register')
            for j,v in enumerate(simd,8):
                agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'SHAKE XMSS preserved SIMD')
            for ev,bp in guards:
                s.inspect.remove_breakpoint(ev,bp=bp)
            require(not c.Solver().satisfiable(extra_constraints=[*domain,~c.And(*s.solver.constraints)]),
                    'SHAKE XMSS node restricted the caller')
            name, = digest.variables
            require(name in env.packed_lanes.definitions,'unbound SHAKE authentication node')
            env.xmss_node_calls[name] = (digest,secret,seed,native.get_bytes(0,12),height,ident)
            return s,digest
        if imports.get(pc) in ('_malloc','_calloc'):
            count = size>>len(allocated)
            require(height>0 and count>0,'extra SHAKE tree allocation')
            p = KEY+0x300000+len(allocated)*65536
            occupied = [(sk,sk+n),(pk,pk+n),(ad,ad+32),(out,out+n),
                        *((q,q+z) for q,z in live.items()),
                        *((a,a+z) for a,z,_ in env.image.sections.values())]
            for group in ('pool_storage','signer_borrows','signer_live_allocations'):
                occupied.extend(s.globals.get(group,()))
            require(all(p+count*n<=a or b<=p for a,b in occupied),'XMSS allocator overlaps live storage')
            live[p] = count*n
            s.globals['xmss_temporaries'] = tuple(live.items())
            allocated.append(p)
            agrees(s,x[0],count*n,'SHAKE tree allocation size')
            if imports[pc]=='_calloc':
                agrees(s,x[1],1,'SHAKE tree calloc element size')
                store_blocks(s,p,c.BVV(0,count*n*8))
            else:
                store_blocks(s,p,blob('fresh_xmss_storage',count*n))
            return_call(s,p)
        elif imports.get(pc)=='_free':
            p = integer(s,x[0])
            require(p in live and (p!=current or level==height),'early or invalid tree free')
            del live[p]
            s.globals['xmss_temporaries'] = tuple(live.items())
            return_call(s)
        elif pc==single:
            require(height==0 and digest is None,'misplaced single SHAKE WOTS leaf')
            args = ([v.reversed for v in secret.chop(64)] if n==16 else [sk])+[pk]
            for j,v in enumerate([out,*args]):
                agrees(s,x[j],v,'SHAKE WOTS leaf input')
            expected = c.Concat(native.get_bytes(0,12),c.BVV(0,32),ident.reversed,c.BVV(0,64))
            agrees(s,load(s,x[len(args)+1],28),expected,'SHAKE WOTS leaf address')
            from cache_shake_pk import verify as public_key
            for ev,bp in guards:
                s.inspect.remove_breakpoint(ev,bp=bp)
            s,digest = public_key(env,caller=s)
            guards = watch(s)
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
                agrees(s,load_blocks(s,current,2*count*n),digest,'changed SHAKE child array')
            current = allocated[-1]
            if pc==parents:
                from cache_shake_parents import verify as hash_parents
                for ev,bp in guards:
                    s.inspect.remove_breakpoint(ev,bp=bp)
                s,digest = hash_parents(env,count,env.zero,caller=s)
                guards = watch(s)
            else:
                from cache_shake_leaves import fill_certified
                for ev,bp in guards:
                    s.inspect.remove_breakpoint(ev,bp=bp)
                s,leaves = fill_certified(env,s,size)
                digest = c.Concat(*leaves)
                guards = watch(s)
        else:
            require(any(lo<=pc<hi for lo,hi in allowed),f'unexpected SHAKE XMSS callee {pc:#x}')
            nx = env.project.factory.successors(s)
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'input-dependent SHAKE XMSS branch')
            s = nx.flat_successors[0]
    raise ValueError('SHAKE XMSS tree failed to return')


def check_public_node(env,state,data,secret,seed,address,height):
    matches = data.variables & env.xmss_node_calls.keys()
    require(len(matches)==1,'authentication node lacks a unique native producer')
    node,sk,pk,tree_layer,level,idx = env.xmss_node_calls[next(iter(matches))]
    sibling = c.LShR(address.get_bytes(16,4).reversed,height)^1
    require(level==height,'public authentication node has the wrong height')
    for actual,expected in ((data,node),(sk,secret),(pk,seed),(tree_layer,address.get_bytes(0,12)),(idx,sibling)):
        agrees(state,actual,expected,'public authentication node differs from its original key or position')
