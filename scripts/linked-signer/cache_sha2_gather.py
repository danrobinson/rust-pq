"""Replay the initial four-chain batch and the one-to-three-chain SHA-2 recovery tail."""
from segmented import Compression
from sha256_seed import vector,add4
from wots_batch import READBUF
from cache_tail_live import trace_reads,check_backedge
from wots_chains import STACK,RETURN,c,agrees,angr,blob,integer,load,put,require,return_call,wrbytes


def verify_batches(env,path,s,inputs,order,regs,vec):
    pc,words = env.image.function(f'12wots_recoverKj{env.n:x}_EB6_'.encode(),b'8arm_wide')
    sha = Compression(16,None)
    sha.hooks(env.project,path,pc,words)
    initial = [blob('seed_state',4) for _ in range(8)]
    address = blob('tree',8),blob('layer',4),blob('keypair',4)
    templates = {}
    for lanes in range(1,5):
        cut = verify_batch(env,s.copy(),inputs,order,lanes,pc,words,sha,regs,vec,initial,address)
        if cut:
            templates[lanes] = cut
    for _,_,_,returns in templates.values():
        for t,count in returns:
            origin,reads,mutable,_ = templates[count]
            check_backedge(t,origin,reads,mutable)


def verify_batch(env,s,inputs,order,lanes,pc,words,sha,regs,vec,initial,address):
    state,addr,sig,digits,buffer = inputs
    n = env.n
    count = 2*n+3
    kernel,_ = env.fun(f'17run_shared4_stepsKj{n:x}_EB6_'.encode(),b'8arm_wide')
    total = c.BVS('positive_weight_count',7).zero_extend(57)
    if lanes==4:
        s.add_constraints(c.UGE(total,4),c.ULE(total,count))
    else:
        s.add_constraints(total==lanes)
    ids = [c.BVS('ordered_chain',7).zero_extend(57) for _ in range(lanes)]
    ds = [c.BVS('active_digit',4).zero_extend(28) for _ in ids]
    rows = [blob('selected_signature',n) for _ in ids]
    for j,k in enumerate(ids):
        s.add_constraints(c.ULT(k,count),ds[j]!=15)
        put(s,order+j,k[7:0],1)
    wrbytes(s,state,c.Concat(*(v.reversed for v in initial)))
    tree,layer,kp = address
    for off,v in ((0,tree),(8,layer),(12,c.BVV(0,32)),(16,kp),(20,c.BVV(0,32)),(24,c.BVV(0,32))):
        put(s,addr+off,v,v.size()//8)
    prefix = c.Concat(layer[7:0],tree,c.BVV(0,8),kp,c.BVV(0,16))
    m = vector(prefix.chop(32))
    a,e = vector(initial[:4]),vector(initial[4:])
    wk = add4(m,vector(sha.k[:4]))
    head = (m,sha.op('H',a,e,wk),sha.op('H2',e,a,wk))
    domain = tuple(s.solver.constraints)
    const,extent = env.const
    def access(st,ev):
        p = getattr(st.inspect,ev+'_address')
        k = getattr(st.inspect,ev+'_length')
        if k is None:
            k = getattr(st.inspect,ev+'_expr').size()//8
        if not isinstance(p,int) and p.symbolic and ev=='mem_write':
            val = st.inspect.mem_write_expr
            if st.inspect.mem_write_endness=='Iend_LE':
                val = val.reversed
            for j,idx in enumerate(ids):
                if p.variables!=idx.variables:
                    continue
                for delta in (0,16):
                    if delta+k>n or st.solver.satisfiable(extra_constraints=[p!=buffer+22+idx*n+delta]):
                        continue
                    agrees(st,ds[j],14,'only finished tail chains may write output')
                    agrees(st,val,expected[j].get_bytes(delta,k),'tail SHA-256 endpoint')
                    st.globals['output'] += ((j,delta,k),)
                    st.inspect.mem_write_address = READBUF
                    return
            raise ValueError('invalid tail endpoint destination')
        if not isinstance(p,int) and p.symbolic:
            require(ev=='mem_read','unexpected indexed write during recovery gather')
            for j,idx in enumerate(ids):
                if idx.variables!=p.variables:
                    continue
                options = [(digits,4,ds[j].reversed,0),(sig,n,rows[j],0),(sig,n,rows[j],16)]
                for base,stride,data,delta in options:
                    if delta+k>data.size()//8:
                        continue
                    if not st.solver.satisfiable(extra_constraints=[p!=base+stride*idx+delta]):
                        st.memory.store(READBUF,data.get_bytes(delta,k),endness='Iend_BE',inspect=False)
                        st.inspect.mem_read_address = READBUF
                        return
            raise ValueError('recovery gather read a different indexed object')
        at = integer(st,p)
        ranges = [(integer(st,st.regs.sp),STACK)]
        if ev=='mem_read':
            ranges += [(state,state+32),(addr,addr+28),(const,const+extent)]
        require(any(a<=at and at+k<=b for a,b in ranges),f'recovery gather {ev} at {st.addr:x} escaped live objects {at:x} {k}')
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:access(st,e))
    tail = pc+4*{16:596,24:464,32:639}[n]
    target = kernel if lanes==4 else tail
    expected = []
    return_call(s,total)
    for _ in range(200):
        if s.addr==target:
            break
        require(pc<=s.addr<pc+4*len(words),'unexpected recovery gather exit')
        nx = env.project.factory.successors(s)
        require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'unresolved recovery gather branch')
        s, = nx.flat_successors
    require(s.addr==target,'incomplete recovery gather')
    full = c.Solver()
    full.add(domain)
    require(not full.satisfiable(extra_constraints=[~c.And(*s.solver.constraints)]),'restricted gather inputs')
    if lanes<4:
        agrees(s,s.regs.x8,lanes,'initial tail lane count')
        fp,sp = integer(s,s.regs.x29),integer(s,s.regs.sp)
        lo = sp+{16:0x240,24:0x260,32:0x250}[n]
        hi = lo+64
        for j,idx in enumerate(ids):
            agrees(s,load(s,fp-0xd0+8*j,8).reversed,idx,'initial tail chain ID')
            agrees(s,load(s,fp-0x90+4*j,4).reversed,ds[j],'initial tail counter')
            agrees(s,load(s,fp-0xb0+4*j,4).reversed,15-ds[j],'initial tail remaining rounds')
            packed = c.Concat(*(w.reversed for w in rows[j].chop(32)))
            actual = load(s,lo+16*j,16)
            if n>16:
                actual = c.Concat(actual,load(s,hi+16*j,n-16))
            agrees(s,actual,packed,'initial tail signature bytes')
        for j in range(lanes):
            msg = c.Concat(prefix,ids[j][15:0],ds[j],rows[j])
            used = msg.size()//8
            padding = bytes([128])+bytes(61-used)+((64+used)*8).to_bytes(2,'big')
            expected.append(c.Concat(*sha.block(initial,c.Concat(msg,c.BVV(padding)))).get_bytes(0,n))
        # Truncated high halves are machine temporaries. Generalize them on
        # entry so that a back edge need not reproduce any particular padding.
        padding_locations = set()
        if n<32:
            for j in range(lanes):
                at = hi+16*j+n-16
                wrbytes(s,at,blob('unused_vector_bytes',32-n))
                padding_locations.update(('mem',k) for k in range(at,at+32-n))
        origin = s.copy()
        incoming = trace_reads(s)
        closed = []
        mutable = {('reg',s.arch.registers['x8'][0]+k) for k in range(8)}
        mutable.update(padding_locations)
        for j in range(lanes):
            for at,size in ((fp-0xd0+j*8,8),(fp-0x90+j*4,4),(fp-0xb0+j*4,4),
                            (lo+j*16,16),(hi+j*16,n-16)):
                mutable.update(('mem',k) for k in range(at,at+size))
        s.globals['output'] = ()
        todo = [(s,0)]
        stopped = []
        while todo:
            st,steps = todo.pop()
            if steps and st.addr in (tail,RETURN):
                st.globals['trace_tail'] = False
                stopped.append(st)
                continue
            require(steps<1200 and pc<=st.addr<pc+len(words)*4,'unexpected WOTS tail exit')
            nx = env.project.factory.successors(st)
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved WOTS tail step')
            todo.extend((t,steps+1) for t in nx.flat_successors)
        covered = c.Or(*(c.And(*t.solver.constraints) for t in stopped))
        require(not full.satisfiable(extra_constraints=[~covered]),'tail round lost an input case')
        for t in stopped:
            live = [j for j in range(lanes) if t.solver.satisfiable(extra_constraints=[ds[j]!=14])]
            writes = [(j,at) for j,off,k in t.globals['output'] for at in range(off,off+k)]
            require(sorted(writes)==[(j,k) for j in range(lanes) if j not in live for k in range(n)],
                    'incomplete or duplicated tail endpoint')
            require((t.addr==RETURN)==(not live),'wrong WOTS tail termination branch')
            if not live:
                agrees(t,t.regs.sp,STACK,'tail stack at return')
                for i,v in enumerate(regs,18):
                    agrees(t,getattr(t.regs,f'x{i}'),v,'tail return register')
                for i,v in enumerate(vec,8):
                    agrees(t,getattr(t.regs,f'q{i}')[63:0],v,'tail return SIMD')
                continue
            closed.append((t,len(live)))
            agrees(t,t.regs.x8,len(live),'compacted tail count')
            for k,j in enumerate(live):
                agrees(t,ds[j]!=14,True,'unexpected finished lane in the next round')
                agrees(t,load(t,fp-0xd0+8*k,8).reversed,ids[j],'compacted chain ID')
                agrees(t,load(t,fp-0x90+4*k,4).reversed,ds[j]+1,'compacted chain counter')
                agrees(t,load(t,fp-0xb0+4*k,4).reversed,14-ds[j],'compacted remaining rounds')
                out = load(t,lo+16*k,16)
                if n>16:
                    out = c.Concat(out,load(t,hi+16*k,n-16))
                packed = c.Concat(*(w.reversed for w in expected[j].chop(32)))
                agrees(t,out,packed,'compacted SHA-256 tail value')
        return origin,incoming,mutable,closed
    agrees(s,s.regs.x0,state,'WOTS seed state')
    def frame(reg,size):
        at = integer(s,getattr(s.regs,reg))
        require(integer(s,s.regs.sp)<=at and at+size<=STACK,'WOTS batch input outside frame')
        return at
    shared,chains,starts,lo,hi = [frame(reg,sz) for reg,sz in
                                   [('x1',48),('x2',16),('x3',16),('x5',64),('x6',64)]]
    for j,v in enumerate(head):
        agrees(s,load(s,shared+16*j,16).reversed,v,'WOTS precomputed address and rounds')
    minimum = 15-ds[0]
    for j,idx in enumerate(ids):
        rem = 15-ds[j]
        minimum = c.If(c.ULT(rem,minimum),rem,minimum)
        agrees(s,load(s,chains+4*j,4).reversed,idx[31:0],'WOTS active chain index')
        agrees(s,load(s,starts+4*j,4).reversed,ds[j],'WOTS active chain counter')
        packed = c.Concat(*(w.reversed for w in rows[j].chop(32)))
        actual = load(s,lo+16*j,16)
        if n>16:
            actual = c.Concat(actual,load(s,hi+16*j,n-16))
        agrees(s,actual,packed,'WOTS active chain digest')
    agrees(s,s.regs.x4,minimum.zero_extend(32),'WOTS first minimum step count')
