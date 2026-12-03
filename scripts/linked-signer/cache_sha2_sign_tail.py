"""Prove the inline one-to-three-lane SHA-2 fused signing tails."""
from cache_tail_live import trace_reads,check_backedge
from wots_chains import agrees,blob,c,integer,load,put,require,wrbytes


def verify(env,pc,words,links,heads,secret,initial,address,sha,regs,vec,stack,resume):
    n = env.n
    count = 2*n+3
    layer,tree,kp = address
    templates,edges = {},[]
    for lanes in (1,2,3):
        sample = next(st for st,k,_ in links if k==lanes)
        for mask in range(1<<lanes):
            s = sample.copy()
            fp,sp = integer(s,s.regs.x29),integer(s,s.regs.sp)
            lo = sp+(0x1d0 if n==16 else 0x1f0)
            hi,base = lo+64,lo+128
            tail = s.addr
            ids,starts,lefts,outputs = [],[],[],[]
            mutable = set()
            for j in range(lanes):
                prf = bool(mask & (1<<j))
                idx = c.BVS('tail_sign_id',7).zero_extend(57)
                digit = c.BVS('tail_sign_digit',4).zero_extend(28)
                start = c.BVV(0,32) if prf else c.BVS('tail_sign_counter',4).zero_extend(28)
                s.add_constraints(c.ULT(idx,count))
                if not prf:
                    s.add_constraints(c.ULT(start,digit))
                value = secret if prf else blob('tail_sign_value',n)
                left = 1+digit if prf else digit-start
                def field(at,v,k):
                    put(s,at,v,k)
                    mutable.update(('mem',i) for i in range(at,at+k))
                field(fp-0x100+8*j,idx,8)
                field(fp-0xc0+4*j,start,4)
                field(fp-0xd8+4*j,left,4)
                field(fp-0xc4+j,int(prf),1)
                for k,v in enumerate(heads[5 if prf else 0]):
                    field(base+48*j+16*k,v,16)
                packed = c.Concat(*(w.reversed for w in value.chop(32)))
                field(lo+j*16,packed.get_bytes(0,16).reversed,16)
                if n>16:
                    field(hi+j*16,packed.get_bytes(16,n-16).reversed,n-16)
                if n<32:
                    field(hi+j*16+n-16,blob('unused_sign_vector',32-n),32-n)
                prefix = c.Concat(layer[7:0],tree,c.BVV(5 if prf else 0,8),kp,c.BVV(0,16))
                msg = c.Concat(prefix,idx[15:0],start,value)
                used = msg.size()//8
                pad = bytes([128])+bytes(61-used)+((64+used)*8).to_bytes(2,'big')
                outputs.append(c.Concat(*sha.block(initial,c.Concat(msg,c.BVV(pad)))).get_bytes(0,n))
                ids.append(idx)
                starts.append(start)
                lefts.append(left)
            s.globals['sign_step'] = c.BVV(count,64),[],[],outputs,[left==1 for left in lefts],ids
            s.globals['writes'] = ()
            s.globals['refills'] = 0
            origin = s.copy()
            incoming = trace_reads(s,stack)
            full = c.Solver()
            full.add(tuple(s.solver.constraints))
            require(full.satisfiable(),'unreachable symbolic signing tail case')
            todo,ends = [(s,0)],[]
            while todo:
                t,i = todo.pop()
                if i and t.addr in (tail,resume):
                    t.globals['trace_tail'] = False
                    ends.append(t)
                    continue
                require(i<1400 and pc<=t.addr<pc+4*len(words),'unexpected fused signing tail exit')
                nx = env.project.factory.successors(t)
                require(nx.flat_successors and not nx.unconstrained_successors,'unresolved signing tail')
                todo.extend((kid,i+1) for kid in nx.flat_successors)
            require(not full.satisfiable(extra_constraints=[~c.Or(*(c.And(*t.solver.constraints) for t in ends))]),
                    'signing tail lost a live input case')
            for t in ends:
                active = [j for j,left in enumerate(lefts) if t.solver.satisfiable(extra_constraints=[left!=1])]
                writes = sorted((j,k) for j,off,size in t.globals['writes'] for k in range(off,off+size))
                require(writes==[(j,k) for j in range(lanes) if j not in active for k in range(n)],
                        'missing or repeated signing tail output')
                require((t.addr==resume)==(not active),'wrong signing tail termination')
                if t.addr==resume:
                    agrees(t,t.regs.sp,stack,'signing tail returned stack')
                    for j,v in enumerate(regs,18):
                        agrees(t,getattr(t.regs,f'x{j}'),v,'signing tail returned register')
                    for j,v in enumerate(vec,8):
                        agrees(t,getattr(t.regs,f'q{j}')[63:0],v,'signing tail returned SIMD register')
                    continue
                agrees(t,t.regs.x8,len(active),'next signing tail count')
                for k,j in enumerate(active):
                    agrees(t,lefts[j]!=1,True,'finished lane survived signing tail')
                    counter = starts[j]+int(not (mask & (1<<j)))
                    agrees(t,load(t,fp-0x100+8*k,8).reversed,ids[j],'signing tail ID')
                    agrees(t,load(t,fp-0xc0+4*k,4).reversed,counter,'signing tail counter')
                    agrees(t,load(t,fp-0xd8+4*k,4).reversed,lefts[j]-1,'signing tail remaining')
                    agrees(t,load(t,fp-0xc4+k,1),0,'signing tail PRF transition')
                    for z,v in enumerate(heads[0]):
                        agrees(t,load(t,base+48*k+16*z,16).reversed,v,'signing tail hash head')
                    buf = load(t,lo+16*k,16)
                    if n>16:
                        buf = c.Concat(buf,load(t,hi+16*k,n-16))
                    agrees(t,buf,c.Concat(*(w.reversed for w in outputs[j].chop(32))),'compacted signing tail digest')
                edges.append((t,len(active),0))
            templates[lanes,mask] = origin,incoming,mutable
    for st,k,mask in links+edges:
        origin,incoming,mutable = templates[k,mask]
        check_backedge(st,origin,incoming,mutable)
