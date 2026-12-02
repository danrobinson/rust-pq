"""Check an arbitrary builder ticket, its leaf batch, Vec publication and next ticket."""
from cache_tail_live import check_backedge,trace_reads
from wots_chains import (KEY,STACK,RETURN,agrees,angr,blob,c,integer,load,put,require,
                         return_call,unsigned,wrbytes)


def verify(env,hp,chunk,shake,zero):
    n,leaves = env.n,1<<hp
    count = (leaves+chunk-1)//chunk
    family = b'9shake_ops' if shake else b'8sha2_ops'
    pc,words = env.image.function(b'21build_leaves_parallel'+f'Kj{n:x}_Es_0B8_'.encode(),family)
    head = pc+4*((36 if n==24 else 33) if shake else {16:35,24:42,32:37}[n])
    init, = [p for name,p in env.image.symbols if name.startswith(b'__RINvM') and
             f'3VecAhj{n:x}_EE10initialize'.encode() in name and b'10try_insert' in name]
    shim,alloc,calloc = [env.fun(name,b'___rustc')[0] for name in
                         (b'___rust_no_alloc_shim_is_unstable_v2',b'___rust_alloc',b'___rust_alloc_zeroed')]
    fill = (env.fun(b'4simd16fill_xmss_leaves'+f'Kj{n:x}_EB8_'.encode(),family)[0] if shake else
            env.fun(b'4wots3arm6pk_gen'+env.suffix,b'6slhdsa')[0] if n==16 else None)
    endpoint = env.fun(b'16wots_endpoints_1'+env.suffix,b'8arm_wide')[0] if n>16 and not shake else None
    compress = env.fun(b'15compress_tlen_1'+env.suffix,b'4wots3arm')[0] if endpoint else None
    closure,counter,vec,width,num,sk,ctx,ad,out = [KEY+0x2800000+i*65536 for i in range(9)]
    s = env.blank(pc)
    s.regs.x0 = closure
    for i,v in enumerate((counter,vec,width,num,sk,ctx,ad)):
        put(s,closure+8*i,v,8)
    ticket,nxt,slots = [blob(label,8) for label in ('ticket','next_ticket','slots')]
    index_bits = (count-1).bit_length()
    def bounded(t):
        return t[index_bits-1:0].zero_extend(64-index_bits)
    offset_bits = (((1<<index_bits)-1)*chunk).bit_length()
    start = (bounded(ticket)[offset_bits-1:0]*chunk).zero_extend(64-offset_bits)
    extent = c.If(c.ULT(start+chunk,leaves),start+chunk,c.BVV(leaves,64))-start
    put(s,vec+8,slots,8)
    put(s,vec+16,count,8)
    put(s,width,chunk,8)
    put(s,num,leaves,8)
    native = blob('builder_address',32)
    wrbytes(s,ad,native)
    vals = [] if shake else [blob('leaf_value',n) for _ in range(chunk)]
    if shake:
        from cache_shake_leaves import fill_certified
        secret,seed = blob('worker_secret_seed',n),blob('worker_public_seed',n)
        wrbytes(s,sk,secret)
        wrbytes(s,ctx,seed)
    total = {16:640,24:1280,32:2304}[n]
    payload = n*(2*n+3)
    endpoints = [blob('endpoint_values',payload) for _ in range(chunk)] if endpoint else []
    s.globals['written'] = 0
    s.globals['allocated'] = s.globals['endpoints'] = s.globals['acquired'] = s.globals['published'] = False
    def access(st,ev):
        at = integer(st,getattr(st.inspect,ev+'_address'))
        size = getattr(st.inspect,ev+'_length')
        if size is None:
            size = getattr(st.inspect,ev+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),STACK)]
        if st.globals['allocated']:
            spans.append((out,out+n*st.globals['length']))
        if ev=='mem_read':
            spans += [(closure,closure+56),(vec+8,vec+24),(width,width+8),(num,num+8),(ad,ad+32)]
            if shake:
                spans += [(sk,sk+n),(ctx,ctx+n)]
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'builder worker escaped its live memory')
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:access(st,e))
    saved = [getattr(s.regs,f'x{i}') for i in range(18,31)]
    simd = [getattr(s.regs,f'd{i}') for i in range(8,16)]
    rmws = [(i,w) for i,w in enumerate(words) if w&0xffe0fc00==0xf8200000]
    require(len(rmws)==2,'missing builder relaxed RMW')
    after_bounds = {pc+4*(i+4):(w&31,value) for (i,w),value in zip(rmws,(ticket,nxt),strict=True)}
    for j,(i,w) in enumerate(rmws):
        def fetch(st,w=w,value=(nxt if j else ticket)):
            agrees(st,getattr(st.regs,f'x{(w>>5)&31}'),counter,'wrong builder ticket counter')
            agrees(st,getattr(st.regs,f'x{(w>>16)&31}'),1,'wrong builder ticket increment')
            setattr(st.regs,f'x{w&31}',value)
        env.project.hook(pc+4*i,fetch,length=4)
    ins, = [(i,w) for i,w in enumerate(words) if w&0xfffffc00==0xf8bfc000]
    def acquire(st):
        w = ins[1]
        agrees(st,getattr(st.regs,f'x{(w>>5)&31}'),slots+32*ticket,'wrong builder Once')
        require(st.globals['written']==st.globals['length'] and not st.globals['acquired'],'incorrect builder acquire order')
        setattr(st.regs,f'x{w&31}',3)
        st.globals['acquired'] = True
    env.project.hook(pc+4*ins[0],acquire,length=4)
    def simplify_exit(st):
        st.inspect.exit_guard = c.simplify(st.inspect.exit_guard)
    s.inspect.b('exit',when=angr.BP_BEFORE,action=simplify_exit)
    def walk(origin):
        pending,ends = [(origin,0)],[]
        while pending:
            st,steps = pending.pop()
            at = st.addr
            if steps and at in (head,RETURN):
                st.globals['trace_tail'] = False
                ends.append(st)
                continue
            require(steps<20*chunk+130,'unbounded builder ticket')
            class Arguments:
                def __getitem__(self,index):
                    return getattr(st.regs,f'x{index}')
            x = Arguments()
            i = st.globals['written']
            def args(values):
                for index,v in enumerate(values):
                    if v is not None:
                        agrees(st,x[index],v,'builder worker arguments')
            if at in after_bounds:
                reg,value = after_bounds[at]
                agrees(st,getattr(st.regs,f'x{reg}'),bounded(value),'ticket exceeds its bounded representation')
                setattr(st.regs,f'x{reg}',bounded(value))
            if at==shim:
                return_call(st)
            elif at in (alloc,calloc):
                length = st.globals['length']
                args([length*n,1])
                require(not st.globals['allocated'],'duplicate worker allocation')
                st.globals['allocated'] = True
                if at==calloc:
                    wrbytes(st,out,c.BVV(0,length*n*8))
                return_call(st,out)
            elif at==zero:
                args([None,total])
                for j in range(0,total,64):
                    wrbytes(st,x[0]+j,c.BVV(0,8*min(64,total-j)))
                return_call(st)
            elif at==fill or at==endpoint or at==compress:
                length = st.globals['length']
                require(st.globals['allocated'] and i<length,'worker produced too many leaves')
                base = st.globals['base']
                address = c.Concat(native.get_bytes(0,12),c.BVV(0,32),(base+i)[31:0].reversed,c.BVV(0,64))
                if at==fill and shake:
                    args([sk,ctx,None,start,out,length])
                    agrees(st,load(st,x[2],28),native.get_bytes(0,28),'worker SHAKE leaf address')
                    st,produced = fill_certified(env,st,length)
                    for j,leaf in enumerate(produced):
                        name, = leaf.variables
                        value,pk,priv,tree,index = env.wots_leaf_calls[name]
                        for actual,expected in ((value,leaf),(pk,seed),(priv,secret),
                                                (tree,native.get_bytes(0,28)),(index,(base+j)[31:0])):
                            agrees(st,actual,expected,'worker WOTS leaf provenance')
                    st.globals['leaves'] = tuple(produced)
                    st.globals['written'] = length
                elif at==fill:
                    args([sk,ctx])
                    agrees(st,load(st,x[2],28),address,'worker WOTS address')
                    wrbytes(st,x[8],vals[i])
                    st.globals['written'] += 1
                elif at==endpoint:
                    require(not st.globals['endpoints'],'duplicate worker endpoints')
                    args([ctx+(64 if n==24 else 96),sk,None,None,total])
                    agrees(st,load(st,x[2],28),address,'worker WOTS endpoint address')
                    agrees(st,load(st,x[3],total),0,'worker WOTS initialization')
                    for j in range(0,payload,n):
                        wrbytes(st,x[3]+22+j,endpoints[i].get_bytes(j,n))
                    st.globals['endpoints'] = True
                else:
                    require(st.globals['endpoints'],'missing worker endpoints')
                    args([None,ctx])
                    agrees(st,load(st,x[2],28),address,'worker WOTS compression address')
                    agrees(st,load(st,x[3],total),c.Concat(c.BVV(0,176),endpoints[i],c.BVV(0,8*(total-22-payload))),'worker endpoint frame')
                    wrbytes(st,x[0],vals[i])
                    st.globals['written'] += 1
                    st.globals['endpoints'] = False
                if not (shake and at==fill):
                    return_call(st)
            elif at==init:
                length = st.globals['length']
                require(st.globals['acquired'] and not st.globals['published'],'misplaced Vec publication')
                args([slots+32*ticket])
                for j,v in enumerate((length,out,length)):
                    agrees(st,unsigned(st,x[1]+8*j),v,'worker published Vec descriptor')
                published = st.globals['leaves'] if shake else vals[:length]
                for j,v in enumerate(published):
                    agrees(st,load(st,out+j*n,n),v,'worker published leaf')
                put(st,x[1],(1<<64)-1,8)
                st.globals['allocated'] = False
                st.globals['published'] = True
                return_call(st)
            else:
                require(pc<=at<pc+4*len(words),f'unknown worker callee {at:#x}')
                nx = env.project.factory.successors(st,extra_stop_points={head,*after_bounds})
                require(nx.flat_successors and not nx.unconstrained_successors,'unresolved builder ticket')
                pending.extend((u,steps+1) for u in nx.flat_successors)
                continue
            pending.append((st,steps+1))
        agrees(origin,c.Or(*(c.And(*u.solver.constraints) for u in ends)),True,'builder ticket cases omitted inputs')
        return ends
    def finish(st):
        agrees(st,st.regs.sp,STACK,'worker return SP')
        for i,v in enumerate(saved,18):
            agrees(st,getattr(st.regs,f'x{i}'),v,'worker return ABI')
        for i,v in enumerate(simd,8):
            agrees(st,getattr(st.regs,f'd{i}'),v,'worker return SIMD ABI')
    entry = walk(s)
    active, = [u for u in entry if u.addr==head]
    exhausted, = [u for u in entry if u.addr==RETURN]
    agrees(exhausted,c.UGE(ticket,count),True,'builder skipped valid ticket')
    finish(exhausted)
    agrees(active,c.ULT(ticket,count),True,'builder accepted exhausted ticket')
    cases = {min(chunk,leaves-i*chunk) for i in range(count)}
    agrees(active,c.Or(*(extent==k for k in cases)),True,'builder empty or oversized range')
    def replay(unconstrained):
        arms = []
        # Large scalar batches have few possible start tickets. Splitting them
        # here keeps address and end-index comparisons concrete across the loop.
        partitions = [(length,[i for i in range(count) if min(chunk,leaves-i*chunk)==length])
                      for length in cases]
        if chunk>=16 and not shake:
            partitions = [(length,[i]) for length,indices in partitions for i in indices]
        require(sorted(i for _,group in partitions for i in group)==list(range(count)),'incomplete builder ticket partition')
        for length,matching in partitions:
            origin = active.copy()
            origin.add_constraints(extent==length)
            if len(matching)==1:
                origin.add_constraints(ticket==matching[0])
                base = c.BVV(chunk*matching[0],64)
            else:
                base = start
            interval = c.And(c.UGE(ticket,matching[0]),c.ULE(ticket,matching[-1]))
            agrees(s,c.And(*origin.solver.constraints),interval,'worker ticket interval')
            origin.solver.reload_solver([interval])
            origin.globals['base'] = base
            origin.globals['length'] = length
            for space,at in unconstrained:
                obj = origin.memory if space=='mem' else origin.registers
                obj.store(at,blob('arbitrary_incoming_byte',1),inspect=False)
            live = trace_reads(origin)
            if not shake:
                first,last,rows,bytes_ = {16:(28,25,19,24),24:(24,21,25,23),32:(25,19,22,24)}[n]
                for reg,normal in ((first,base),(last,base+length),(rows,length),(bytes_,n*length)):
                    name = f'x{reg}'
                    agrees(origin,getattr(origin.regs,name),normal,'builder worker range at allocation')
                    setattr(origin.regs,name,normal)
            ends = walk(origin)
            for st in ends:
                require(st.globals['published'] and not st.globals['allocated'],'incomplete builder ticket')
                agrees(st,c.ULT(nxt,count),st.addr==head,'builder next-ticket branch')
                if st.addr==RETURN:
                    finish(st)
            back, = [u for u in ends if u.addr==head]
            arms.append((back,live))
        return arms,set.union(*(reads for _,reads in arms))
    arms,live = replay(set())
    replace = {ticket.hash():nxt}
    # Vector moves sometimes read unused address padding. Establish that bytes
    # absent from the invariant may be arbitrary on entry to every job.
    omitted = set()
    for space,at in live:
        obj = active.memory if space=='mem' else active.registers
        expected = c.replace_dict(obj.load(at,1,inspect=False),replace)
        for back,_ in arms:
            actual = (back.memory if space=='mem' else back.registers).load(at,1,inspect=False)
            if not c.is_true(c.simplify(actual==expected)) and back.solver.satisfiable(extra_constraints=[actual!=expected]):
                omitted.add((space,at))
                break
    if omitted:
        arms,live = replay(omitted)
    for back,_ in arms:
        check_backedge(back,active,live,omitted,replace)
