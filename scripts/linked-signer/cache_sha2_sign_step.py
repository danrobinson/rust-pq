"""Replay fused WOTS signing kernel dispatch, refill, and full-batch back edges."""
from cache_tail_live import trace_reads,check_backedge
from wots_chains import agrees,blob,c,integer,load,put,require,wrbytes


def verify(env,s,pc,words,ids,digits,secret,state,heads,regs,vec,stack,resume):
    n = env.n
    mixed,_ = env.fun(f'20step4_distinct_headsKj{n:x}_EB6_'.encode(),b'8arm_wide')
    shared,_ = env.fun(f'17run_shared4_stepsKj{n:x}_EB6_'.encode(),b'8arm_wide')
    sp,fp = integer(s,s.regs.sp),integer(s,s.regs.x29)
    low = sp+(0x1d0 if n==16 else 0x1f0)
    high,base = low+64,low+128
    hot = s.addr
    tail = pc+4*{16:977,24:1006,32:988}[n]
    count = 2*n+3
    next_reg = 'x3' if n==24 else 'x2'
    agrees(s,getattr(s.regs,next_reg),4,'signing initial queue cursor')
    cursor = c.BVS('sign_cursor',7).zero_extend(57)
    future = [c.BVS('sign_next_id',7).zero_extend(57) for _ in ids]
    new_digits = [c.BVS('new_sign_digit',4).zero_extend(28) for _ in ids]
    s.add_constraints(c.UGE(cursor,4),c.ULE(cursor,count))
    for idx in future:
        s.add_constraints(c.ULT(idx,count))
    setattr(s.regs,next_reg,cursor)
    flags = [c.BoolS('lane_needs_prf') for _ in ids]
    is_prf = c.Or(*flags)
    counters,remaining,values = [],[],[]
    lanes = [blob('active_sign_digest',n) for _ in ids]
    for j,(idx,digit,prf) in enumerate(zip(ids,digits,flags)):
        counter = c.BVS('sign_hash_counter',4).zero_extend(28)
        s.add_constraints(c.If(prf,counter==0,c.ULT(counter,digit)))
        left = c.If(prf,1+digit,digit-counter)
        value = c.If(prf,secret,lanes[j])
        flag = c.If(prf,c.BVV(1,8),c.BVV(0,8))
        agrees(s,load(s,fp-0x100+8*j,8).reversed,idx,'initial signing queue index')
        agrees(s,load(s,fp-0xc0+4*j,4).reversed,0,'initial signing counter')
        agrees(s,load(s,fp-0xd8+4*j,4).reversed,1+digit,'initial signing weight')
        agrees(s,load(s,fp-0xc4+j,1),1,'initial signing PRF tag')
        put(s,fp-0xc0+4*j,counter,4)
        put(s,fp-0xd8+4*j,left,4)
        put(s,fp-0xc4+j,flag,1)
        if j in (0,3):
            r = 'x6' if j==0 else ('x14' if n==16 else 'x13')
            agrees(s,getattr(s.regs,r),1,'initial signing cached PRF tag')
            setattr(s.regs,r,flag.zero_extend(56))
        packed = c.Concat(*(w.reversed for w in value.chop(32)))
        wrbytes(s,low+j*16,packed.get_bytes(0,16))
        if n>16:
            wrbytes(s,high+j*16,packed.get_bytes(16,n-16))
        if n<32:
            wrbytes(s,high+j*16+n-16,blob('unused_vector_bytes',32-n))
        for k in range(3):
            put(s,base+48*j+16*k,c.If(prf,heads[5][k],heads[0][k]),16)
        counters.append(counter)
        remaining.append(left)
        values.append(value)
    minimum = remaining[0]
    for v in remaining[1:]:
        minimum = c.If(c.ULT(v,minimum),v,minimum)
    origin = s.copy()
    reads = trace_reads(s,stack)
    domain = tuple(s.solver.constraints)
    todo,stopped = [(s,0)],[]
    while todo:
        t,i = todo.pop()
        if t.addr in (mixed,shared):
            stopped.append(t)
            continue
        require(i<60 and pc<=t.addr<pc+4*len(words),'unexpected fused signing kernel dispatch')
        nx = env.project.factory.successors(t)
        require(nx.flat_successors and not nx.unconstrained_successors,'unresolved signing dispatch')
        todo.extend((kid,i+1) for kid in nx.flat_successors)
    full = c.Solver()
    full.add(domain)
    require(len(stopped)==2 and not full.satisfiable(extra_constraints=[
            ~c.Or(*(c.And(*t.solver.constraints) for t in stopped))]),'restricted fused kernel dispatch')
    links = []
    tail_links = []
    for t in stopped:
        distinct = t.addr==mixed
        agrees(t,is_prf,distinct,'wrong fused WOTS kernel')
        agrees(t,t.regs.x0,state,'signing kernel seed state')
        def frame(reg,size):
            p = integer(t,getattr(t.regs,reg))
            require(sp<=p and p+size<=stack,'fused signing input outside frame')
            return p
        tab = frame('x1',192 if distinct else 48)
        hdr = frame('x2',64 if distinct else 16)
        if not distinct:
            starts = frame('x3',16)
            agrees(t,t.regs.x4,minimum.zero_extend(32),'signing batch minimum rounds')
        for j,(idx,counter,prf,value) in enumerate(zip(ids,counters,flags,values)):
            for k in range(3):
                observed = load(t,tab+(48*j if distinct else 0)+16*k,16).reversed
                wanted = c.If(prf,heads[5][k],heads[0][k]) if distinct else heads[0][k]
                agrees(t,observed,wanted,'fused signing hash address')
            if distinct:
                packed = c.Concat(counter[15:0],counter[31:16],idx[15:0],c.BVV(0,80))
                agrees(t,load(t,hdr+16*j,16).reversed,packed,'mixed signing chain address')
            else:
                agrees(t,load(t,hdr+4*j,4).reversed,idx[31:0],'shared signing chain address')
                agrees(t,load(t,starts+4*j,4).reversed,counter,'shared signing counter')
            lo = frame('x3' if distinct else 'x5',64)
            hi = frame('x4' if distinct else 'x6',64)
            agrees(t,lo,low,'signing low vector array')
            agrees(t,hi,high,'signing high vector array')
            actual = load(t,lo+16*j,16)
            if n>16:
                actual = c.Concat(actual,load(t,hi+16*j,n-16))
            agrees(t,actual,c.Concat(*(w.reversed for w in value.chop(32))),'signing kernel data')

        results = [blob('sign_kernel_result',n) for _ in ids]
        step = c.BVV(1,32) if distinct else minimum
        finished = [left==step for left in remaining]
        for j,v in enumerate(results):
            packed = c.Concat(*(w.reversed for w in v.chop(32)))
            wrbytes(t,low+16*j,packed.get_bytes(0,16))
            if n>16:
                wrbytes(t,high+16*j,packed.get_bytes(16,n-16))
            if n<32:
                wrbytes(t,high+16*j+n-16,blob('kernel_padding',32-n))
        t.globals['sign_step'] = cursor,future,new_digits,results,finished,ids
        t.globals['refills'] = 0
        t.globals['writes'] = ()
        domain = tuple(t.solver.constraints)
        # Model exactly the ABI-volatile pieces. The low D registers of
        # V8..V15 survive the kernel and remain live across the back edge.
        t.regs.pc = t.regs.lr
        for j in range(18):
            setattr(t.regs,f'x{j}',blob('kernel_scratch',8))
        for j in range(32):
            off = t.arch.registers[f'q{j}'][0]
            keep = 8 if 8<=j<16 else 0
            t.registers.store(off+keep,blob('kernel_vector_scratch',16-keep),endness='Iend_LE')
        todo,ends = [(t,0)],[]
        while todo:
            st,i = todo.pop()
            if st.addr in (hot,tail,resume):
                st.globals['trace_tail'] = False
                ends.append(st)
                continue
            require(i<180 and pc<=st.addr<pc+4*len(words),'unexpected signing refill exit')
            nx = env.project.factory.successors(st)
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved signing refill')
            todo.extend((kid,i+1) for kid in nx.flat_successors)
        full = c.Solver()
        full.add(domain)
        require(not full.satisfiable(extra_constraints=[~c.Or(*(c.And(*st.solver.constraints) for st in ends))]),
                'restricted signing refill paths')
        for st in ends:
            refills = st.globals['refills']
            taken = 0
            writes = []
            active = []
            for j in range(4):
                if st.solver.satisfiable(extra_constraints=[finished[j]]):
                    agrees(st,finished[j],True,'ambiguous signing completion')
                    writes.extend((j,k) for k in range(n))
                    if taken<refills:
                        active.append((future[taken],c.BVV(0,32),new_digits[taken]+1,True,secret))
                        taken += 1
                else:
                    counter = c.If(flags[j],c.BVV(0,32),counters[j]+step)
                    active.append((ids[j],counter,remaining[j]-step,False,results[j]))
            done = len(writes)//n
            agrees(st,c.If(c.ULT(count-cursor,done),count-cursor,c.BVV(done,64)),taken,'signing refill count')
            observed = [(j,k) for j,off,sz in st.globals['writes'] for k in range(off,off+sz)]
            require(sorted(observed)==writes,'missing or repeated signature output byte')
            require(st.addr==(hot if len(active)==4 else tail if active else resume),'wrong signing continuation')
            if not active:
                agrees(st,st.regs.sp,stack,'completed signing stack')
                for j,v in enumerate(regs,18):
                    agrees(st,getattr(st.regs,f'x{j}'),v,'completed signing register')
                for j,v in enumerate(vec,8):
                    agrees(st,getattr(st.regs,f'q{j}')[63:0],v,'completed signing SIMD register')
                continue
            if st.addr==hot:
                agrees(st,getattr(st.regs,next_reg),cursor+taken,'next signing queue cursor')
            else:
                agrees(st,st.regs.x8,len(active),'compacted signing batch count')
            for j,(idx,counter,left,prf,value) in enumerate(active):
                agrees(st,load(st,fp-0x100+8*j,8).reversed,idx,'next signing ID')
                agrees(st,load(st,fp-0xc0+4*j,4).reversed,counter,'next signing counter')
                agrees(st,load(st,fp-0xd8+4*j,4).reversed,left,'next signing work')
                agrees(st,load(st,fp-0xc4+j,1),int(prf),'next signing PRF flag')
                for k in range(3):
                    agrees(st,load(st,base+48*j+16*k,16).reversed,heads[5 if prf else 0][k],
                           'next signing hash head')
                actual = load(st,low+16*j,16)
                if n>16:
                    actual = c.Concat(actual,load(st,high+16*j,n-16))
                agrees(st,actual,c.Concat(*(w.reversed for w in value.chop(32))),'next signing value')

            if st.addr==tail:
                tail_links.append((st,len(active),sum(1<<j for j,row in enumerate(active) if row[3])))
                continue
            replacements = {cursor.args[-1].hash():(cursor+taken)[6:0]}
            def bind(old,new):
                leaf, = [v for v in old.leaf_asts() if v.op in ('BVS','BoolS')]
                replacements[leaf.hash()] = c.BoolV(new) if isinstance(new,bool) else new[leaf.size()-1:0]
            for j,(idx,counter,left,prf,value) in enumerate(active):
                bind(ids[j],idx)
                bind(digits[j],left-1 if prf else left+counter)
                bind(counters[j],counter)
                bind(flags[j],prf)
                bind(lanes[j],value)
            links.append((st,replacements))
    padding = {('mem',high+16*j+k) for j in range(4) for k in range(n-16,16)}
    for st,subst in links:
        check_backedge(st,origin,reads,padding,subst)
    return tail_links
