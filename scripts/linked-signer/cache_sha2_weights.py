"""Check WOTS recovery weights, direct completed-chain copies, and the empty schedule."""
from angr.state_plugins.sim_action_object import SimActionObject
from wots_chains import KEY,STACK,RETURN,c,integer,load,put,wrbytes,agrees,require,blob,return_call,angr


def verify(env,path):
    n = env.n
    count = 2*n+3
    capacity = {16:640,24:1280,32:2304}[n]
    state,addr,sig,digits,buffer = [KEY+(j+10)*65536 for j in range(5)]
    pc,end = env.fun(f'8arm_wide12wots_recoverKj{n:x}_EB6_'.encode(),b'6slhdsa')
    sort,_ = env.fun(b'8arm_wide15sort_descending',b'6slhdsa')
    head = pc+4*(41 if n==24 else 39)
    s = env.blank(pc)
    length = c.BVS('xmss_signature_len',63).zero_extend(1)
    s.add_constraints(c.UGE(length,count*n))
    for j,v in enumerate((state,addr,sig,length,digits,count,buffer,capacity)):
        setattr(s.regs,f'x{j}',v)
    words = [c.BVS('wots_digit',4).zero_extend(28) for _ in range(count)]
    inputs = [blob('signature_block',n) for _ in range(count)]
    original = [blob('unwritten_endpoint',n) for _ in range(count)]
    for j,w in enumerate(words):
        put(s,digits+4*j,w,4)
        wrbytes(s,sig+j*n,inputs[j])
        wrbytes(s,buffer+22+j*n,original[j])
    regs = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    vec = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    # Prove both possible outcomes of one digit before allowing the next
    # loop iteration. Concrete indices let each branch read only its own row.
    at = -1
    def access(st,ev):
        p = integer(st,getattr(st.inspect,ev+'_address'))
        k = getattr(st.inspect,ev+'_length')
        if k is None:
            k = getattr(st.inspect,ev+'_expr').size()//8
        ranges = [(integer(st,st.regs.sp),STACK)]
        if 0<=at<count:
            if ev=='mem_read':
                ranges.extend(((digits+4*at,digits+4*at+4),(sig+at*n,sig+(at+1)*n)))
            else:
                ranges.append((buffer+22+at*n,buffer+22+(at+1)*n))
        require(any(a<=p and p+k<=b for a,b in ranges),'WOTS weight access outside current row or frame')
    bounds = {ev:s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:access(st,e))
              for ev in ('mem_read','mem_write')}
    def run_to(st,target):
        todo,done = [(st,0)],[]
        while todo:
            t,i = todo.pop()
            if i and t.addr==target:
                done.append(t)
                continue
            require(i<90 and pc<=t.addr<end,'unexpected WOTS weight-loop exit')
            # Stop exactly before the next digit load even on a fallthrough.
            nxt = env.project.factory.successors(t,num_inst=1)
            require(nxt.flat_successors and not nxt.unconstrained_successors,'unresolved WOTS weight branch')
            todo.extend((kid,i+1) for kid in nxt.flat_successors)
        return done
    s, = run_to(s,head)
    weights = integer(s,s.regs.x13)
    require(integer(s,s.regs.sp)<=weights<=STACK-67*4,'WOTS weights outside live frame')
    agrees(s,s.memory.load(weights,67*4,inspect=False),0,'remaining-weight initialization')
    domain = tuple(s.solver.constraints)
    for at,w in enumerate(words):
        target = head if at+1<count else sort
        results = run_to(s,target)
        require(len(results)==2,'missing WOTS zero-work or active-digit path')
        yes,no = sorted(results,key=lambda st: st.solver.satisfiable(extra_constraints=[w!=15]))
        for t,finished in ((yes,True),(no,False)):
            cond = w==15 if finished else w!=15
            agrees(t,cond,True,'invalid WOTS weight branch')
            full = c.Solver()
            full.add(domain)
            require(not full.satisfiable(extra_constraints=[cond,~c.And(*t.solver.constraints)]),
                    'restricted WOTS weight inputs')
            agrees(t,t.memory.load(weights+4*at,4,endness='Iend_LE',inspect=False),15-w,'WOTS remaining rounds')
            agrees(t,t.memory.load(buffer+22+at*n,n,endness='Iend_BE',inspect=False),
                   inputs[at] if finished else original[at],'WOTS direct endpoint copy')
            # Both paths now name the same byte order before VEX merges the
            # pages. The native vector stores may have used little endian.
            t.memory.store(buffer+22+at*n,inputs[at] if finished else original[at],endness='Iend_BE',inspect=False)
            t.memory.store(weights+4*at,15-w,endness='Iend_LE',inspect=False)
        s,_,_ = yes.merge(no,merge_conditions=([SimActionObject(w==15)],[SimActionObject(w!=15)]))
    at = count
    agrees(s,s.regs.x0,weights,'WOTS sort weights')
    agrees(s,s.regs.x1,count,'WOTS sort chain count')
    order = integer(s,s.regs.x2)
    require(integer(s,s.regs.sp)<=order<=STACK-67,'WOTS sort array escaped frame')
    for j,w in enumerate(words):
        agrees(s,s.memory.load(weights+4*j,4,endness='Iend_LE',inspect=False),15-w,'WOTS sort weight table')
        agrees(s,s.memory.load(buffer+22+j*n,n,endness='Iend_BE',inspect=False),
               c.If(w==15,inputs[j],original[j]),'WOTS active or completed endpoint')
    from cache_sha2_gather import verify_batches
    active = s.copy()
    for ev,bp in bounds.items():
        active.inspect.remove_breakpoint(ev,bp=bp)
    verify_batches(env,path,active,(state,addr,sig,digits,buffer),order,regs,vec)
    # If the sort returns zero, the proven histogram contains no positive
    # weights; every endpoint has already been copied to its physical offset.
    return_call(s,0)
    s, = run_to(s,RETURN)
    agrees(s,s.regs.sp,STACK,'empty recovery stack')
    for j,v in enumerate(regs,18):
        agrees(s,getattr(s.regs,f'x{j}'),v,'empty recovery return register')
    for j,v in enumerate(vec,8):
        agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'empty recovery return SIMD')
