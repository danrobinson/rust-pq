"""Verify public cached signing's SHAKE transcript and both SHA-2 message routes."""
from dataclasses import dataclass
from wots_chains import KEY,RESULT,STACK,agrees,angr,blob,c,integer,load,put,require,return_call,unsigned,wrbytes


@dataclass(frozen=True)
class SliceAbsorb:
    result: object
    before: object
    cursor: object
    source: object
    address: int
    length: object


def verify(env,shake,m,*,inputs=None,slice_lengths=None):
    n = env.n
    stem = b'5cache9shake_ops' if shake else b'5cache8sha2_ops'
    pc,_ = env.fun(f'11pure_digestKj{n:x}_EB6_'.encode(),stem)
    params,prf,seed,root,rnd,ctx,msg,framed,digest = [KEY+0x280000+j*65536 for j in range(9)]
    ctx_len = blob('valid_context_length',1).zero_extend(56)
    msg_len = blob('message_length',8)
    r,h = blob('prf_result',n),blob('message_digest',m)
    capacity = c.BVS('digest_capacity',63).zero_extend(1)
    s = env.blank(pc)
    if inputs is not None:
        require(shake,'concrete transcript requires SHAKE')
        fields = tuple(inputs)
        require(len(fields)==6 and all(len(v)==n for v in fields[:4]) and len(fields[4])<=255,
                'invalid concrete SHAKE transcript')
        ctx_len,msg_len = slice_lengths or tuple(c.BVV(len(v),64) for v in fields[4:])
        for at,data in zip((prf,rnd,seed,root,ctx,msg),fields):
            if data:
                wrbytes(s,at,c.BVV(data))
    s.add_constraints(c.UGE(capacity,m))
    if shake:
        s.add_constraints(c.ULT(msg_len,1<<63))
    for j,v in enumerate((params,prf,seed,root,rnd,ctx,ctx_len,msg)):
        setattr(s.regs,f'x{j}',v)
    s.regs.x8 = RESULT
    put(s,params+8,m,8)
    put(s,STACK,msg_len,8)
    end = replay(env,s,shake,m,framed,digest,capacity,r,h)
    return load(end,RESULT,n),load(end,digest,m)


def replay(env,s,shake,m,framed,digest,capacity,r,h):
    """Run pure_digest with the live caller frame, including both SHA-2 routes."""
    n = env.n
    stem = b'5cache9shake_ops' if shake else b'5cache8sha2_ops'
    pc,end = env.fun(f'11pure_digestKj{n:x}_EB6_'.encode(),stem)
    require(s.addr==pc,'digest replay entered at the wrong symbol')
    def fn(name,part):
        return env.fun(name,part)[0]
    params,prf,seed,root,rnd,ctx = [integer(s,getattr(s.regs,f'x{i}')) for i in range(6)]
    ctx_len,msg = s.regs.x6,integer(s,s.regs.x7)
    stack = integer(s,s.regs.sp)
    result,resume = integer(s,s.regs.x8),integer(s,s.regs.lr)
    msg_len = s.memory.load(stack,8,endness='Iend_LE')
    total = 2+ctx_len+msg_len
    # Both SHAKE transcripts borrow the same immutable context and message.
    source = s.copy() if shake else None
    if not shake:
        from cache_sha2_randomizer import LiveRandomizer
        hmac = LiveRandomizer(env,s,prf,rnd,ctx,ctx_len,msg,msg_len)
        r = hmac.result
    s.globals['public_randomizer'] = r
    s.globals['calls'] = ()
    saved = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    def access(st,ev):
        p = integer(st,getattr(st.inspect,ev+'_address'))
        k = getattr(st.inspect,ev+'_length')
        if k is None:
            k = getattr(st.inspect,ev+'_expr').size()//8
        ranges = [(integer(st,st.regs.sp),stack),(result,result+n+24),(digest,digest+m)]
        if ev=='mem_read':
            ranges.extend(((params+8,params+16),(stack,stack+8)))
        require(any(a<=p and p+k<=b for a,b in ranges),'digest caller escaped live storage')
    def guard_caller(st):
        return [(ev,st.inspect.b(ev,when=angr.BP_BEFORE,action=lambda t,e=ev:access(t,e)))
                for ev in ('mem_read','mem_write')]
    s.globals['digest_guards'] = guard_caller(s)
    if shake:
        calls = {fn(b'6Sponge6absorb',b'8shake256'):'absorb',fn(b'6Sponge6finish',b'8shake256'):'finish'}
        for suffix,label in ((b'___rust_alloc_zeroed','allocate'),(b'___rust_no_alloc_shim_is_unstable_v2','shim')):
            addr, = [addr for name,addr in env.image.symbols if name.endswith(suffix)]
            calls[addr] = label
    else:
        calls = {fn(b'17with_pure_context',b'5cache'):'frame'}
        for name,fnstem,label in ((b'7prf_msg',b'4hash','prf'),(b'5h_msg',b'4hash','hash'),
                                 (b'10randomizer',b'3slh7message','seg_prf'),(b'6digest',b'3slh7message','seg_hash')):
            suffix = 4 if fnstem==b'4hash' else 6
            calls[fn(name+f'Kj{n:x}_EB{suffix}_'.encode(),fnstem)] = label
        drop, = [addr for name,addr in env.image.symbols if name.endswith(b'___rust_dealloc')]
        calls[drop] = 'drop'
    def local(st,v,k):
        p = integer(st,v)
        require(integer(st,st.regs.sp)<=p and p+k<=stack,'hash argument outside digest frame')
        return p
    def args(st,vs):
        for j,v in enumerate(vs):
            if v is not None:
                agrees(st,getattr(st.regs,f'x{j}'),v,'cached message hash argument')
    def output_vec(st,p,cap):
        for j,v in enumerate((cap,digest,m)):
            put(st,p+8*j,v,8)
        wrbytes(st,digest,h)
    init = tuple(s.solver.constraints)
    todo,ends = [(s,0)],[]
    while todo:
        st,i = todo.pop()
        require(i<240,'digest replay did not return')
        seq = st.globals['calls']
        if st.addr==resume:
            if shake:
                require(seq==('absorb',)*5+('finish',)+('absorb',)*6+('shim','allocate','finish'),
                        'incomplete SHAKE message transcript')
            else:
                require(seq in (('frame','prf','hash','drop'),('seg_prf','seg_hash')),'wrong SHA-2 digest route')
                agrees(st,c.ULT(msg_len,1024),seq[0]=='frame','SHA-2 message boundary')
            if shake:
                from cache_sponge_contract import certify_digest
                certify_digest(env.image,*st.globals['completed_fields'])
            agrees(st,load(st,result,n),r,'returned randomizer')
            agrees(st,load(st,result+n,24),c.Concat(c.BVV(m,64).reversed if shake else capacity.reversed,
                    c.BVV(digest,64).reversed,c.BVV(m,64).reversed),'returned digest descriptor')
            agrees(st,load(st,digest,m),h,'returned digest allocation')
            agrees(st,st.regs.sp,stack,'digest return frame')
            for j,v in enumerate(saved,18):
                agrees(st,getattr(st.regs,f'x{j}'),v,'digest return register')
            for ev,bp in st.globals['digest_guards']:
                st.inspect.remove_breakpoint(ev,bp=bp)
            ends.append(st)
            continue
        name = calls.get(st.addr)
        if name is None:
            require(pc<=st.addr<end,'unexpected cached digest transfer')
            nx = env.project.factory.successors(st)
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved digest branch')
            todo.extend((kid,i+1) for kid in nx.flat_successors)
            continue
        ret = None
        if name=='frame':
            args(st,(msg,msg_len,ctx,ctx_len))
            local(st,st.regs.x8,24)
            from cache_context_frame import replay as frame_message
            memcpy, = [at for at,symbol in env.stubs.items() if symbol=='memcpy']
            for ev,bp in st.globals['digest_guards']:
                st.inspect.remove_breakpoint(ev,bp=bp)
            for framed_state in frame_message(env,st,memcpy,framed):
                framed_state.globals['digest_guards'] = guard_caller(framed_state)
                framed_state.globals['calls'] = seq+(name,)
                todo.append((framed_state,i+1))
            continue
        elif name in ('prf','seg_prf'):
            args(st,(prf,rnd,framed,total) if name=='prf' else (prf,rnd,ctx,ctx_len,msg,msg_len))
            out = local(st,st.regs.x8,n)
            if name=='seg_prf':
                for ev,bp in st.globals['digest_guards']:
                    st.inspect.remove_breakpoint(ev,bp=bp)
                st = hmac.replay(st)
                st.globals['digest_guards'] = guard_caller(st)
                st.globals['calls'] = seq+(name,)
                todo.append((st,i+1))
                continue
            wrbytes(st,out,r)
        elif name in ('hash','seg_hash'):
            args(st,(params,None,seed,root,framed,total) if name=='hash' else
                    (params,None,seed,root,ctx,ctx_len,msg,msg_len))
            agrees(st,load(st,local(st,st.regs.x1,n),n),r,'SHA-2 H_msg randomizer')
            dst = integer(st,st.regs.x8)
            if dst!=result+n:
                local(st,dst,24)
            output_vec(st,dst,capacity)
        elif name=='drop':
            args(st,(framed,total,1))
        elif name=='absorb':
            second = 'finish' in seq
            chunk = seq.count('absorb')-(5 if second else 0)
            ptr,sz = ([(None,n),(seed,n),(root,n),(None,2),(ctx,ctx_len),(msg,msg_len)] if second else
                      [(prf,n),(rnd,n),(None,2),(ctx,ctx_len),(msg,msg_len)])[chunk]
            args(st,(None,ptr,sz))
            if ptr is None:
                sz = int(sz)
                used = load(st,local(st,st.regs.x1,sz),sz)
                agrees(st,used,r if second and chunk==0 else c.Concat(c.BVV(0,8),ctx_len[7:0]),'SHAKE framed input')
                field = 'R' if second and chunk==0 else 'domain'
            else:
                field = {prf:'prf',rnd:'rand',seed:'seed',root:'root',ctx:'ctx',msg:'msg'}[integer(st,st.regs.x1)]
            st.globals['fields'] = (st.globals['fields'] if chunk else ())+(field,)
            p = local(st,st.regs.x0,208)
            agrees(st,load(st,p,208),st.globals['sponge'] if chunk else 0,'SHAKE input sponge')
            length = st.regs.x2
            agrees(st,c.ULT(length,1<<63),True,'slice outside linked absorb induction domain')
            # At most six valid slices contribute. Widen before adding so that
            # the byte count is exact even at the largest admitted slice length.
            count = st.globals['absorbed_bytes'] if chunk else c.BVV(0,67)
            count = count+length.zero_extend(3)
            pos = (count%136)[7:0].zero_extend(56)
            st.globals['absorbed_bytes'] = count
            previous_cursor = st.globals['cursor'] if chunk else c.BVV(0,64)
            previous = st.globals['sponge'].get_bytes(0,200) if chunk else c.BVV(0,1600)
            if length.concrete and length.concrete_value<136 and previous_cursor.concrete:
                from cache_fors_recover import absorb_field
                offset = previous_cursor.concrete_value
                src = integer(st,st.regs.x1)
                for ev,bp in st.globals['digest_guards']:
                    st.inspect.remove_breakpoint(ev,bp=bp)
                data = load(st,src,length.concrete_value) if length.concrete_value else None
                st,value,offset = absorb_field(env,st,env.fun(b'6Sponge6absorb',b'8shake256'),
                                               p,src,data,previous,offset)
                agrees(st,pos,offset,'public SHAKE prefix consumed the wrong number of bytes')
                st.globals['sponge'],st.globals['cursor'] = value,pos
                st.globals['digest_guards'] = guard_caller(st)
                st.globals['calls'] = seq+(name,)
                todo.append((st,i+1))
                continue
            lanes = blob('absorbed_keccak_lanes',200)
            require(field in ('msg','ctx'),'unexpected variable-length SHAKE absorb')
            symbol, = lanes.variables
            env.shake_absorbs[symbol] = SliceAbsorb(lanes,previous,previous_cursor,source,
                                                    integer(st,st.regs.x1),length)
            value = c.Concat(lanes,pos.reversed)
            st.globals['cursor'] = pos
            wrbytes(st,p,value)
            st.globals['sponge'] = value
        elif name=='finish':
            second = 'finish' in seq
            st.globals['completed_fields'] = st.globals.get('completed_fields',())+(st.globals['fields'],)
            p = local(st,st.regs.x0,208)
            agrees(st,load(st,p,208),st.globals['sponge'],'SHAKE final sponge')
            agrees(st,st.regs.x2,m if second else n,'SHAKE squeeze length')
            require((m if second else n)<=136,'public squeeze exceeds certified first block')
            agrees(st,load(st,p+200,8).reversed,st.globals['cursor'],'public padding cursor')
            dst = integer(st,st.regs.x1)
            if second:
                require(dst==digest,'SHAKE digest squeeze target')
            else:
                local(st,dst,n)
            from cache_sponge_finish import finish,padded_lanes
            for ev,bp in st.globals['digest_guards']:
                st.inspect.remove_breakpoint(ev,bp=bp)
            cursor = st.globals['cursor']
            padded = padded_lanes([unsigned(st,p+8*j) for j in range(25)],cursor)
            permutation = env.packed_lanes.apply(c.Concat(*(word.reversed for word in padded)))
            value = permutation.get_bytes(0,m if second else n)
            if second:
                h = value
            else:
                r = st.globals['public_randomizer'] = value
            st = finish(env,st,p,dst,value,cursor,permutation=permutation)
            st.globals['digest_guards'] = guard_caller(st)
            st.globals['calls'] = seq+(name,)
            todo.append((st,i+1))
            continue
        elif name=='allocate':
            args(st,(m,1))
            ret = digest
        st.globals['calls'] = seq+(name,)
        return_call(st,ret)
        todo.append((st,i+1))
    full = c.Solver()
    full.add(init)
    require(not full.satisfiable(extra_constraints=[~c.Or(*(c.And(*st.solver.constraints) for st in ends))]),
            'restricted cached digest inputs')
    if len(ends)==1:
        # The preceding coverage proof shows this sole continuation accepts
        # every original input, including every deferred cryptographic value.
        ends[0].solver.reload_solver(list(init))
        return ends[0]
    merged,_,_ = ends[0].merge(*ends[1:])
    return merged
