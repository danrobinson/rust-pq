"""Follow the linked SHA-2 signer from its sorted digits to the first four PRFs."""
from segmented import Compression
from sha256_seed import vector,add4
from wots_batch import READBUF
from wots_chains import KEY,RETURN,STACK,agrees,angr,blob,c,integer,load,put,require,wrbytes


def verify(env,path,*,layout=None):
    n = env.n
    pc,words = env.image.function(f'15wots_sign_fusedKj{n:x}_EB6_'.encode(),b'8arm_wide')
    mixed,_ = env.fun(f'20step4_distinct_headsKj{n:x}_EB6_'.encode(),b'8arm_wide')
    if layout is None:
        state,sk,addr,digits,sig = [KEY+0x180000+i*65536 for i in range(5)]
        stack,resume = STACK,RETURN
    else:
        stack,state,sk,addr,digits,sig,resume = layout
    from sha2_tree_hash import round_hooks
    sha = Compression(16,None)
    with round_hooks(env,pc,words,(sha,)):
        return check_layout(env,sha,pc,words,mixed,stack,resume,state,sk,addr,digits,sig)


def check_layout(env,sha,pc,words,mixed,stack,resume,state,sk,addr,digits,sig):
    n = env.n
    count = 2*n+3
    s = env.blank(pc)
    s.regs.sp,s.regs.lr = stack,resume
    regs = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    vec = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    for j,v in enumerate((state,sk,addr,digits,count,sig,n*count)):
        setattr(s.regs,f'x{j}',v)
    initial = [blob('seed_state',4) for _ in range(8)]
    secret = blob('secret_seed',n)
    tree,layer,kp = blob('tree',8),blob('layer',4),blob('keypair',4)
    wrbytes(s,state,c.Concat(*(v.reversed for v in initial)))
    wrbytes(s,sk,secret)
    for at,v in ((0,tree),(8,layer),(12,blob('type',4)),(16,kp),(20,blob('word2',4)),(24,blob('word3',4))):
        put(s,addr+at,v,v.size()//8)
    ids = [c.BVS('ordered_chain',7).zero_extend(57) for _ in range(4)]
    ds = [c.BVS('digit',4).zero_extend(28) for _ in ids]
    for j in ids:
        s.add_constraints(c.ULT(j,count))
    const,extent = env.const
    def access(st,ev):
        p = getattr(st.inspect,ev+'_address')
        k = getattr(st.inspect,ev+'_length')
        if k is None:
            k = getattr(st.inspect,ev+'_expr').size()//8
        if not isinstance(p,int) and p.symbolic:
            step = st.globals.get('sign_step')
            if step is not None:
                cursor,future,new_digits,results,finished,active_ids = step
                if ev=='mem_write':
                    j, = [j for j,idx in enumerate(active_ids) if idx.variables==p.variables]
                    base = sig+active_ids[j]*n
                    delta = integer(st,p-base)
                    require(0<=delta and delta+k<=n,'fused endpoint outside its signature row')
                    agrees(st,finished[j],True,'fused signer completed a live chain')
                    value = st.inspect.mem_write_expr
                    if st.inspect.mem_write_endness=='Iend_LE':
                        value = value.reversed
                    agrees(st,value,results[j].get_bytes(delta,k),'fused signing output byte')
                    st.globals['writes'] += ((j,delta,k),)
                    st.inspect.mem_write_address = READBUF
                    return
                if p.variables==cursor.variables:
                    i = st.globals['refills']
                    require(k==1 and i<len(future),'signing refill beyond the batch')
                    agrees(st,p,order+cursor+i,'signing queue address')
                    agrees(st,c.ULT(cursor+i,count),True,'read beyond signing order')
                    st.memory.store(READBUF,future[i][7:0],inspect=False)
                    st.inspect.mem_read_address = READBUF
                    st.globals['refills'] += 1
                    return
                j, = [j for j,idx in enumerate(future) if idx.variables==p.variables]
                require(k==4,'incorrect signing refill digit extent')
                agrees(st,p,digits+4*future[j],'signing refill digit address')
                st.memory.store(READBUF,new_digits[j],endness='Iend_LE',inspect=False)
                st.inspect.mem_read_address = READBUF
                return
            require(ev=='mem_read' and k==4,'unexpected indexed signing gather')
            j, = [j for j,idx in enumerate(ids) if idx.variables==p.variables]
            agrees(st,p,digits+4*ids[j],'signing gather digit address')
            st.memory.store(READBUF,ds[j],endness='Iend_LE',inspect=False)
            st.inspect.mem_read_address = READBUF
            return
        at = integer(st,p)
        if st.globals.get('sign_step') is not None and ev=='mem_write':
            require(at+k<=order or at>=order+67,'signer overwrote sorted order')
        ranges = [(integer(st,st.regs.sp),stack)]
        if ev=='mem_read':
            ranges.extend(((state,state+32),(addr,addr+28),(const,const+extent),(sk,sk+n)))
        require(any(a<=at and at+k<=b for a,b in ranges),'signing gather escaped live objects')
    guards = [(ev,s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:access(st,e)))
              for ev in ('mem_read','mem_write')]
    domain = tuple(s.solver.constraints)
    hot = pc+4*(290 if n==32 else 292)
    entry = None
    for _ in range(300):
        if s.addr==hot:
            entry = s.copy()
        if s.addr==mixed:
            break
        if s.addr==pc+18*4:
            sp = integer(s,s.regs.sp)
            hist = sp+(192 if n==16 else 224)
            order = hist+144
            # The separately replayed entry, histogram, prefix and scatter
            # preserve these arguments and all frame bytes outside the sort.
            for reg,v in ((1,sk),(2,addr),(3,digits),(23,sig),(30,n*count)):
                agrees(s,getattr(s.regs,f'x{reg}'),v,'signing sort entry')
            agrees(s,load(s,hist-32,8).reversed,count,'saved signing length')
            agrees(s,load(s,hist-24,8).reversed,state,'saved signing seed state')
            for j in set(range(31))-{1,2,3,18,23,29,30}:
                setattr(s.regs,f'x{j}',blob('sort_scratch',8))
            for j in range(1,32):
                old = getattr(s.regs,f'q{j}')
                setattr(s.regs,f'q{j}',c.Concat(blob('sort_vector_high',8),old[63:0])
                        if 10<=j<16 else blob('sort_vector_scratch',16))
            s.regs.x15,s.regs.q0 = count,0
            s.memory.store(hist,blob('sort_memory',144+67),endness='Iend_BE',inspect=False)
            for j,idx in enumerate(ids):
                put(s,order+j,idx[7:0],1)
            s.regs.pc = pc+4*100
        require(pc<=s.addr<pc+4*len(words),'unexpected signing batch entry exit')
        nx = env.project.factory.successors(s,num_inst=1 if s.addr<pc+4*18 else None)
        require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'unresolved signing gather')
        s, = nx.flat_successors
    require(s.addr==mixed,'missing first four-chain PRF')
    full = c.Solver()
    full.add(domain)
    require(not full.satisfiable(extra_constraints=[~c.And(*s.solver.constraints)]),'restricted signing gather')
    agrees(s,s.regs.x0,state,'four PRFs seed state')
    head,headers,lo,hi = [integer(s,getattr(s.regs,f'x{j}')) for j in range(1,5)]
    require(all(sp<=p and p+k<=stack for p,k in ((head,192),(headers,64),(lo,64),(hi,64))),
            'four PRF arguments outside frame')
    prefix = c.Concat(layer[7:0],tree,c.BVV(5,8),kp,c.BVV(0,16))
    m = vector(prefix.chop(32))
    a,e = vector(initial[:4]),vector(initial[4:])
    wk = add4(m,vector(sha.k[:4]))
    expected_head = (m,sha.op('H',a,e,wk),sha.op('H2',e,a,wk))
    fp = integer(s,s.regs.x29)
    for j,idx in enumerate(ids):
        for k,v in enumerate(expected_head):
            agrees(s,load(s,head+48*j+16*k,16).reversed,v,'native signing PRF address')
        agrees(s,load(s,headers+16*j,16).reversed,idx.zero_extend(64)<<80,'native signing PRF header')
        buf = load(s,lo+j*16,16)
        if n>16:
            buf = c.Concat(buf,load(s,hi+j*16,n-16))
        agrees(s,buf,c.Concat(*(w.reversed for w in secret.chop(32))),'native signing PRF key')
        agrees(s,load(s,fp-0xd8+4*j,4).reversed,1+ds[j],'initial signing remaining work')
        agrees(s,load(s,fp-0xc4+j,1),1,'initial signing PRF flag')

    # Execute the first kernel with the caller's constructed address heads,
    # physical lane arrays and seed state, then check its returned PRF bytes.
    from cache_wots_rounds import verify as verify_rounds
    for event,bp in guards:
        s.inspect.remove_breakpoint(event,bp=bp)
    returned,values = verify_rounds(env,env.path,1,True,caller=s,circuit=sha)
    for idx,value in zip(ids,values):
        message = c.Concat(prefix,idx[15:0],c.BVV(0,32),secret)
        used = 22+n
        padding = b'\x80'+bytes(61-used)+((64+used)*8).to_bytes(2,'big')
        expected = c.Concat(*sha.block(initial,c.Concat(message,c.BVV(padding)))).get_bytes(0,n)
        agrees(returned,value,expected,'first fused signing PRF digest')

    require(entry is not None,'missing recurrent signing dispatch')
    prefix = c.Concat(layer[7:0],tree,c.BVV(0,8),kp,c.BVV(0,16))
    m = vector(prefix.chop(32))
    wk = add4(m,vector(sha.k[:4]))
    hash_head = (m,sha.op('H',a,e,wk),sha.op('H2',e,a,wk))
    from cache_sha2_sign_step import verify as verify_step
    heads = {0:hash_head,5:expected_head}
    links = verify_step(env,entry,pc,words,ids,ds,secret,state,heads,regs,vec,stack,resume)
    from cache_sha2_sign_tail import verify as verify_tail
    verify_tail(env,pc,words,links,heads,secret,initial,(layer,tree,kp),sha,regs,vec,stack,resume)
    return sp
