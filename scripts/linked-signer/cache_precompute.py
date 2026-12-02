"""Verify the linked eager cache replacement, its subtree descriptors and old allocation cleanup."""
from wots_chains import (KEY,RESULT,RETURN,STACK,agrees,angr,blob,c,integer,load,put,
                         require,return_call,unsigned,wrbytes)


def drop_loop(env,head,exit_pc,free):
    """One arbitrary old row. The cursor increases by 32 and the remaining count decreases by one."""
    s = env.blank(head)
    cursor,cap,ptr,remaining = [blob(label,8) for label in ('cursor','capacity','allocation','remaining')]
    s.add_constraints(remaining!=0,c.ULE(remaining,((1<<63)-1)//32),c.ULE(cap,((1<<63)-1)//env.n))
    s.regs.x20,s.regs.x21 = remaining,cursor+8
    saved = [getattr(s.regs,f'x{i}') for i in range(18,31)]
    preserved = [getattr(s.regs,f'd{i}') for i in range(8,16)]
    s.globals['drop'] = False
    def read(st):
        p = st.inspect.mem_read_address
        delta = integer(st,p-cursor)
        require(st.inspect.mem_read_length==8 and delta in (0,8),'old cache drop read wrong row field')
        st.memory.store(KEY,(ptr if delta else cap),endness='Iend_LE',inspect=False)
        st.inspect.mem_read_address = KEY
    def write(st):
        raise ValueError('old cache drop modified memory')
    s.inspect.b('mem_read',when=angr.BP_BEFORE,action=read)
    s.inspect.b('mem_write',when=angr.BP_BEFORE,action=write)
    pending,ends = [(s,0)],[]
    while pending:
        st,steps = pending.pop()
        require(steps<12,'unbounded old-cache drop step')
        if steps and st.addr in (head,exit_pc):
            agrees(st,st.regs.x20,remaining-1,'old-cache countdown')
            agrees(st,st.regs.x21,cursor+40,'old-cache stride')
            agrees(st,remaining==1,st.addr==exit_pc,'old-cache exit')
            agrees(st,cap!=0,st.globals['drop'],'old-cache node release')
            for i,v in enumerate(saved,18):
                if i not in (20,21,30):
                    agrees(st,getattr(st.regs,f'x{i}'),v,'old-cache release clobbered register')
            for i,v in enumerate(preserved,8):
                agrees(st,getattr(st.regs,f'd{i}'),v,'old-cache release clobbered SIMD register')
            agrees(st,st.regs.sp,STACK,'old-cache SP')
            ends.append(st)
        elif st.addr==free:
            require(not st.globals['drop'],'repeated old-cache drop')
            agrees(st,st.regs.x0,ptr,'old-cache free pointer')
            agrees(st,st.regs.x1,cap*env.n,'old-cache free size')
            agrees(st,st.regs.x2,1,'old-cache free alignment')
            st.globals['drop'] = True
            return_call(st)
            pending.append((st,steps+1))
        else:
            require(min(head,exit_pc)-16<=st.addr<exit_pc,'old-cache drop escaped loop')
            nx = env.project.factory.successors(st,extra_stop_points={head,exit_pc})
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved old-cache drop')
            pending.extend((t,steps+1) for t in nx.flat_successors)
    agrees(s,c.Or(*(c.And(*t.solver.constraints) for t in ends)),True,'old-cache release omitted inputs')


def verify(env,d,hp,shake,*,build_rows=False,generated=None):
    n = env.n
    pc,end = env.fun(f'12TopTreeCacheKj{n:x}_E19precompute_layer_d2B4_'.encode(),b'5cache')
    compat,compat_end = env.fun(f'12TopTreeCacheKj{n:x}_E17assert_compatibleB4_'.encode(),b'5cache')
    builder = env.fun(b'15build_xmss_tree'+env.suffix,b'9shake_ops' if shake else b'8sha2_ops')[0]
    free,shim,alloc = [env.fun(stem,b'___rustc')[0] for stem in
                       (b'___rust_dealloc',b'___rust_no_alloc_shim_is_unstable_v2',b'___rust_alloc')]
    head = pc+4*(108 if n==24 else 104)
    exit_pc = pc+4*(116 if n==24 else 111)
    drop_loop(env,head,exit_pc,free)
    par,key,old,new = [KEY+0xb00000+j*65536 for j in range(4)]
    count,nodes = 1<<hp,(2<<hp)-1
    require(not build_rows or hp<4,'eager row composition requires the serial tree builder')
    oldlen,oldcap,limit = [blob(label,8) for label in ('old_len','old_capacity','mru_capacity')]
    if build_rows:
        oldlen = oldcap = c.BVV(0,64)
    seeds = blob('four_key_fields',4*n)
    prior = blob('cache_fields',n+72)
    s = env.blank(pc)
    cache = RESULT
    if generated is None:
        s.add_constraints(c.ULE(oldlen,oldcap),c.ULE(oldcap,((1<<63)-1)//32))
        wrbytes(s,cache,prior)
        wrbytes(s,key,seeds)
        put(s,par+20,d,4)
        put(s,par+24,hp,4)
        for off,v in ((24,oldcap),(32,old),(40,oldlen),(48+n,limit)):
            put(s,cache+off,v,8)
        put(s,cache+64+n,int(shake),1)
    else:
        require(build_rows,'generated eager cache requires native builders')
        generation,par,cache,key,top,new = generated
        s = env.next_public_call(pc,generation)
        seeds = load(s,key,4*n)
        pk = generation.globals['generated_public_key_address']
        public_key = load(s,pk,2*n)
        agrees(s,public_key,seeds.get_bytes(2*n,2*n),'generated public key differs from the signing key')
        old,limit = unsigned(s,cache+32),unsigned(s,cache+48+n)
        for off,v in ((8,top),(16,nodes),(24,0),(40,0)):
            agrees(s,unsigned(s,cache+off),v,'unexpected initial generated cache')
        top_nodes = tuple(load(s,top+n*i,n) for i in range(nodes))
        agrees(s,top_nodes[-1],seeds.get_bytes(3*n,n),'generated key and top tree roots differ')
        preserved = [(addr,load(s,addr,size)) for addr,size in
                     ((cache,24),(cache+48,n),(cache+56+n,9),(par,36))]
        agrees(s,unsigned(s,par+20,4),d,'eager layer count')
        agrees(s,unsigned(s,par+24,4),hp,'eager tree height')
    for i,v in enumerate((cache,par,key,4*n)):
        setattr(s.regs,f'x{i}',v)
    s.globals['allocated'] = False
    s.globals['freed'] = False
    s.globals['compatible'] = False
    s.globals['trees'] = 0
    def guard(st,ev):
        at = integer(st,getattr(st.inspect,ev+'_address'))
        size = getattr(st.inspect,ev+'_length')
        if size is None:
            size = getattr(st.inspect,ev+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),STACK)]
        if st.globals['allocated']:
            spans.append((new,new+32*count))
        if generated is not None and compat<=st.addr<compat_end and ev=='mem_read':
            spans += [(top+(nodes-1)*n,top+nodes*n),(par,par+36)]
        if ev=='mem_read':
            spans += [(par+20,par+28),(key,key+4*n),(cache,cache+72+n)]
        elif st.globals['trees']==count:
            spans += [(cache+24,cache+48),(cache+n+48,cache+n+56)]
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'eager cache access outside live storage')
    def watch(st):
        return [(ev,st.inspect.b(ev,when=angr.BP_BEFORE,action=lambda t,e=ev:guard(t,e)))
                for ev in ('mem_read','mem_write')]
    s.globals['eager_guards'] = watch(s)
    saved = [getattr(s.regs,f'x{i}') for i in range(18,31)]
    simd = [getattr(s.regs,f'q{i}')[63:0] for i in range(8,16)]
    caps = [blob('subtree_capacity',8) for _ in range(count)]
    ptrs = [blob('subtree_pointer',8) for _ in range(count)]
    if build_rows:
        caps = [nodes]*count
        ptrs = [KEY+0x3200000+65536*i for i in range(count)]
        allocations = [(new,32*count),*((ptr,nodes*n) for ptr in ptrs)]
        borrows = [(par,36),(key,4*n),(cache,n+72)]
        if generated is not None:
            borrows.extend(((top,nodes*n),(pk,2*n)))
        borrows.extend((base,size) for base,size,_ in env.image.sections.values())
        for i,(ptr,size) in enumerate(allocations):
            require(0<ptr and ptr+size<=2**64 and
                    all(ptr+size<=base or base+extent<=ptr for base,extent in borrows+allocations[:i]),
                    'eager allocation aliases live storage')
        s.globals['eager_rows'] = ()
    # The caller only moves the descriptors, so the output proof also covers
    # arbitrary capacity and pointer fields supplied by the tree builder.
    pending,ends = [(s,0)],[]
    while pending:
        st,steps = pending.pop()
        at = st.addr
        x = [getattr(st.regs,f'x{i}') for i in range(9)]
        require(steps<10*count+80,'unbounded eager cache initialization')
        if at==RETURN:
            require(st.globals['trees']==count,'eager cache omitted subtrees')
            agrees(st,oldcap!=0,st.globals['freed'],'old cache row allocation release')
            for i,v in enumerate((count,new,count)):
                agrees(st,unsigned(st,cache+24+8*i),v,'returned eager cache descriptor')
            agrees(st,unsigned(st,cache+48+n),c.If(c.ULT(limit,count),count,limit),'eager MRU capacity')
            for i in range(count):
                for j,v in enumerate((caps[i],ptrs[i],nodes,i)):
                    agrees(st,unsigned(st,new+32*i+8*j),v,'stored eager cache row')
            if build_rows:
                for ev,bp in st.globals['eager_guards']:
                    st.inspect.remove_breakpoint(ev,bp=bp)
                for ptr,row in zip(ptrs,st.globals['eager_rows'],strict=True):
                    for j,node in enumerate(row):
                        agrees(st,load(st,ptr+n*j,n),node,'eager cache changed a constructed subtree')
            for i,v in enumerate(saved,18):
                agrees(st,getattr(st.regs,f'x{i}'),v,'eager cache return ABI')
            for i,v in enumerate(simd,8):
                agrees(st,getattr(st.regs,f'q{i}')[63:0],v,'eager cache return SIMD ABI')
            agrees(st,st.regs.sp,STACK,'eager cache return SP')
            ends.append(st)
            continue
        if at==compat:
            require(not st.globals['compatible'],'duplicate compatibility check')
            for arg,v in zip(x,(cache,par,key,4*n)):
                agrees(st,arg,v,'precompute compatibility inputs')
            if generated is None:
                return_call(st)
            else:
                from cache_compatible import replay_matching
                st = replay_matching(env,st,compat,compat_end)
            st.globals['compatible'] = True
        elif at==shim:
            return_call(st)
        elif at==alloc:
            require(st.globals['compatible'] and not st.globals['allocated'],'unexpected eager allocation')
            agrees(st,x[0],32*count,'eager table size')
            agrees(st,x[1],8,'eager table alignment')
            st.globals['allocated'] = True
            return_call(st,new)
        elif at==builder:
            i = st.globals['trees']
            require(st.globals['allocated'] and i<count,'unexpected eagerly built tree')
            for arg,v in zip(x,(hp,d-2,i)):
                agrees(st,arg,v,'eager subtree address')
            for p,offset in ((x[3],0),(x[4],2*n)):
                agrees(st,load(st,p,n),seeds.get_bytes(offset,n),'eager subtree seed')
            if build_rows:
                from cache_tree_builder import verify as build
                for ev,bp in st.globals['eager_guards']:
                    st.inspect.remove_breakpoint(ev,bp=bp)
                st,row = build(env,hp,shake,0,env.zero,caller=st,allocation=ptrs[i])
                st.globals['eager_rows'] += (tuple(row),)
                st.globals['eager_guards'] = watch(st)
            else:
                for j,v in enumerate((caps[i],ptrs[i],nodes)):
                    put(st,x[8]+8*j,v,8)
                return_call(st)
            st.globals['trees'] = i+1
        elif at==head:
            agrees(st,st.regs.x20,oldlen,'old cache initial length')
            agrees(st,st.regs.x21,old+8,'old cache initial cursor')
            agrees(st,oldlen!=0,True,'empty cache entered cleanup')
            # Instantiate the decreasing row-loop proof above for oldlen rows.
            # Caller-saved registers and flags can be arbitrary on loop exit.
            from driver import clobber_scratch
            clobber_scratch(st)
            st.regs.x30 = blob('cleanup_lr',8)
            st.regs.x20,st.regs.x21 = 0,old+8+32*oldlen
            st.regs.pc = exit_pc
        elif at==free:
            require(st.globals['trees']==count and not st.globals['freed'],'unexpected eager deallocation')
            for arg,v in zip(x,(old,32*oldcap,8)):
                agrees(st,arg,v,'old eager table release')
            st.globals['freed'] = True
            return_call(st)
        else:
            require(pc<=at<end,f'unknown eager cache callee {at:#x}')
            nx = env.project.factory.successors(st,extra_stop_points={head})
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved eager cache branch')
            pending.extend((t,steps+1) for t in nx.flat_successors)
            continue
        pending.append((st,steps+1))
    agrees(s,c.Or(*(c.And(*t.solver.constraints) for t in ends)),True,'eager cache cases omitted inputs')
    if generated is not None:
        require(len(ends)==1,'ambiguous eager cache from generated key')
        end_state = ends[0]
        agrees(end_state,load(end_state,key,4*n),seeds,'eager precomputation changed the signing key')
        agrees(end_state,load(end_state,pk,2*n),public_key,'eager precomputation changed the public key')
        end_state.globals['generated_public_key_address'] = pk
        for addr,original in preserved:
            agrees(end_state,load(end_state,addr,original.size()//8),original,
                   'eager precomputation changed the parameters or top cache descriptor')
        for i,v in enumerate(top_nodes):
            agrees(end_state,load(end_state,top+n*i,n),v,'eager precomputation changed the top tree')
        end_state.solver.reload_solver(list(s.solver.constraints))
        return end_state
