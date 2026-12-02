"""Replay the linked immutable cached signing API and its indexed/linear subtree lookup."""
from wots_batch import READBUF
from wots_chains import KEY,RESULT,RETURN,STACK,agrees,angr,blob,c,integer,load,put,require,return_call,wrbytes


def verify(env,geometry):
    n = env.n
    h,d,hp,a,k = geometry
    pc,end = env.fun(f'12TopTreeCacheKj{n:x}_E4signB4_'.encode(),b'5cache')
    compat,_ = env.fun(f'12TopTreeCacheKj{n:x}_E17assert_compatibleB4_'.encode(),b'5cache')
    drop, = [addr for name,addr in env.image.symbols if name.endswith(b'___rust_dealloc')]
    family_calls = {}
    for typ,stem in enumerate((b'5cache8sha2_ops',b'5cache9shake_ops')):
        for fn in (b'11pure_digest',b'16sign_from_digest'):
            at,_ = env.fun(fn+f'Kj{n:x}_EB6_'.encode(),stem)
            family_calls[at] = typ,fn
    cache,params,key,msg,ctx,rnd,digest = [KEY+0x240000+j*65536 for j in range(7)]
    nodes,entries,payload = [blob(v,8) for v in ('top_nodes','cache_rows','subtree_nodes')]
    count,top,size = [blob(v,8) for v in ('cache_count','top_size','subtree_size')]
    sel = c.BVS('family',1).zero_extend(7)
    context_len,message_len = blob('context_length',8),blob('message_length',8)
    md = (a*k+7)//8
    tb = (h-hp+7)//8
    m = md+tb+(hp+7)//8
    hashed,randomizer = blob('message_digest',m),blob('randomizer',n)
    target = (hashed.get_bytes(md,tb)[h-hp-1:0].zero_extend(64-(h-hp)))
    target = c.LShR(target,(d-2)*hp)
    capacity = c.BVS('digest_capacity',63).zero_extend(1)
    keys = [blob('key_field',n) for j in range(4)]
    descriptor = blob('returned_signature_vec',24)
    s = env.blank(pc)
    for j,v in enumerate((cache,params,msg,message_len,ctx,context_len,key,4*n)):
        setattr(s.regs,f'x{j}',v)
    s.regs.x8 = RESULT
    put(s,STACK,rnd,8)
    wrbytes(s,key,c.Concat(*keys))
    for off,v in ((16,h),(20,d),(24,hp),(28,a),(32,k)):
        put(s,params+off,v,4)
    for off,v in ((8,nodes),(16,top),(32,entries),(40,count)):
        put(s,cache+off,v,8)
    put(s,cache+n+64,sel,1)
    # Vec allocation bounds ensure every visited 32-byte record is distinct.
    s.add_constraints(c.ULE(count,((1<<63)-1)//32),payload!=0,c.UGE(capacity,m))
    wrbytes(s,digest,hashed)
    scan = pc+4*(122 if n==24 else 118)
    i = blob('scan_index',8)
    fast_tag,slow_tag = blob('indexed_tree',8),blob('scanned_tree',8)
    saved = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    s.globals['stage'] = 0
    s.globals['scan'] = False
    s.globals['tagged'] = False
    s.globals['row_bytes'] = frozenset()
    def access(st,ev):
        p = getattr(st.inspect,ev+'_address')
        w = getattr(st.inspect,ev+'_length')
        if w is None:
            w = getattr(st.inspect,ev+'_expr').size()//8
        if not isinstance(p,int) and p.symbolic:
            require(ev=='mem_read','public wrapper wrote through a cache pointer')
            index = i if st.globals['scan'] else target
            agrees(st,c.ULT(index,count),True,'subtree lookup beyond live records')
            delta = integer(st,p-(entries+32*index))
            if delta==24 and w==8:
                v = slow_tag if st.globals['scan'] else fast_tag
                st.globals['tagged'] = True
            else:
                require(st.globals['tagged'] and 8<=delta and delta+w<=24,'invalid subtree row read')
                agrees(st,slow_tag if st.globals['scan'] else fast_tag,target,'selected wrong subtree ID')
                st.globals['row_bytes'] |= frozenset(range(delta,delta+w))
                v = c.Concat(payload.reversed,size.reversed).get_bytes(delta-8,w).reversed
            st.memory.store(READBUF,v,endness='Iend_LE',inspect=False)
            st.inspect.mem_read_address = READBUF
            return
        at = integer(st,p)
        ranges = [(integer(st,st.regs.sp),STACK),(RESULT,RESULT+24)]
        if ev=='mem_read':
            ranges += [(STACK,STACK+8),(params+16,params+36),(cache+8,cache+24),(cache+32,cache+48),
                       (cache+n+64,cache+n+65),(key,key+4*n),(digest+md,digest+md+tb)]
        require(any(a<=at and at+w<=b for a,b in ranges),'public signing access outside arguments')
        if ev=='mem_write' and st.globals['scan'] and scan<=st.addr<=scan+20:
            raise ValueError('subtree scan modified memory')
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:access(st,e))
    def frame(st,p,k):
        addr = integer(st,p)
        require(integer(st,st.regs.sp)<=addr and addr+k<=STACK,'public signing result outside frame')
        return addr
    def finish(st):
        agrees(st,st.regs.sp,STACK,'public signing return stack')
        for j,v in enumerate(saved,18):
            agrees(st,getattr(st.regs,f'x{j}'),v,'public signing return register')
    domain = tuple(s.solver.constraints)
    todo,ends = [(s,0)],[]
    general = []
    while todo:
        st,t = todo.pop()
        require(t<220,'unbounded public signer replay')
        stage = st.globals['stage']
        if st.addr==RETURN:
            finish(st)
            if stage==0:
                agrees(st,c.UGT(context_len,255),True,'incorrect rejected context')
                agrees(st,load(st,RESULT,8).reversed,(1<<64)-1,'public None niche')
            else:
                require(stage==4,'returned before forwarding signature and dropping digest')
                agrees(st,load(st,RESULT,24),descriptor,'returned public signature descriptor')
            ends.append(st)
            continue
        if st.addr==scan:
            if st.globals['scan']:
                agrees(st,slow_tag!=target,True,'matched subtree bypassed')
                agrees(st,c.ULT(i+1,count),True,'linear search continued beyond last row')
                agrees(st,st.regs.x8,i+1,'linear subtree scan index')
                agrees(st,st.regs.x10,entries+32*(i+1)+24,'linear subtree scan pointer')
                for j,v in st.globals['preserved']:
                    agrees(st,getattr(st.regs,j),v,'subtree scan clobbered live state')
                ends.append(st)
                continue
            agrees(st,c.Or(c.UGE(target,count),fast_tag!=target),True,'linear search bypassed a direct hit')
            agrees(st,st.regs.x8,0,'subtree scan starts at first row')
            agrees(st,st.regs.x10,entries+24,'subtree scan starts at first tree ID')
            agrees(st,st.regs.x1,count,'subtree scan bound')
            agrees(st,st.regs.x0,target,'subtree lookup target')
            st.globals['preserved'] = [(f'x{j}',getattr(st.regs,f'x{j}')) for j in range(31) if j not in (8,10,11)]
            st.globals['preserved'] += [('sp',st.regs.sp)]+[(f'q{j}',getattr(st.regs,f'q{j}')) for j in range(32)]
            general.append(tuple(st.solver.constraints))
            st.add_constraints(c.ULT(i,count))
            st.regs.x8,st.regs.x10 = i,entries+32*i+24
            st.globals['scan'] = True
            st.globals['tagged'] = False
        if st.addr==compat:
            require(stage==0,'duplicate cache compatibility call')
            agrees(st,c.ULE(context_len,255),True,'compatibility before context check')
            for j,v in enumerate((cache,params,key,4*n)):
                agrees(st,getattr(st.regs,f'x{j}'),v,'cache compatibility argument')
            st.globals['stage'] = 1
            return_call(st)
        elif st.addr in family_calls:
            typ,fn = family_calls[st.addr]
            agrees(st,sel,typ,'cached signing hash family')
            agrees(st,st.regs.x0,params,'public signing parameters')
            if fn==b'11pure_digest':
                require(stage==1,'digest call before compatibility')
                for j in range(1,4):
                    agrees(st,load(st,frame(st,getattr(st.regs,f'x{j}'),n),n),keys[j],'digest key component')
                for j,v in enumerate((rnd,ctx,context_len,msg),4):
                    agrees(st,getattr(st.regs,f'x{j}'),v,'pure digest framing argument')
                agrees(st,load(st,integer(st,st.regs.sp),8).reversed,message_len,'message extent')
                out = frame(st,st.regs.x8,n+24)
                wrbytes(st,out,randomizer)
                for j,v in enumerate((capacity,digest,m)):
                    put(st,out+n+8*j,v,8)
                st.globals['stage'] = 2
            else:
                require(stage==2,'signature call before digest')
                for j,v in enumerate((keys[0],keys[2],randomizer),1):
                    agrees(st,load(st,frame(st,getattr(st.regs,f'x{j}'),n),n),v,'cached signer input block')
                for j,v in enumerate((digest,m,nodes,top),4):
                    agrees(st,getattr(st.regs,f'x{j}'),v,'cached signer digest or top tree')
                sp = integer(st,st.regs.sp)
                option = load(st,sp,8).reversed
                if st.globals['row_bytes']:
                    require(st.globals['row_bytes']==frozenset(range(8,24)),'incomplete subtree descriptor')
                    agrees(st,option,payload,'cached subtree payload')
                    agrees(st,load(st,sp+8,8).reversed,size,'cached subtree length')
                else:
                    agrees(st,option,0,'cache miss niche')
                    if st.globals['scan']:
                        agrees(st,slow_tag!=target,True,'ignored matching subtree')
                        agrees(st,i+1,count,'subtree search missed an unvisited entry')
                    else:
                        agrees(st,count,0,'nonempty cache skipped its search')
                wrbytes(st,frame(st,st.regs.x8,24),descriptor)
                st.globals['stage'] = 3
            return_call(st)
        elif st.addr==drop:
            require(stage==3,'unexpected cache digest destruction')
            for j,v in enumerate((digest,capacity,1)):
                agrees(st,getattr(st.regs,f'x{j}'),v,'digest deallocation')
            st.globals['stage'] = 4
            return_call(st)
        else:
            require(pc<=st.addr<end,'unexpected public signing transfer')
            nx = env.project.factory.successors(st,extra_stop_points={scan})
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved public signing branch')
            todo.extend((kid,t+1) for kid in nx.flat_successors)
            continue
        todo.append((st,t+1))
    full = c.Solver()
    full.add(domain)
    # Every ordinary entry reaches either a terminal path or the scan cut.
    seen = [c.And(*st.solver.constraints) for st in ends if not st.globals['scan']]
    require(general and not full.satisfiable(extra_constraints=[~c.Or(*(seen+[c.And(*g) for g in general]))]),
            'incomplete cached signing public entry')
    scanned = c.Or(*(c.And(*st.solver.constraints) for st in ends if st.globals['scan']))
    for g in general:
        full = c.Solver()
        full.add(g)
        require(not full.satisfiable(extra_constraints=[c.ULT(i,count),~scanned]),'restricted linear subtree search')
