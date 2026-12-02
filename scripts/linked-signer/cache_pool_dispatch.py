"""Check selection, fallback, claim, and per-slot notifications in the linked signer and tree-builder dispatchers."""
from cache_tail_live import trace_reads,check_backedge
from reject import branch
from wots_batch import READBUF
from wots_chains import KEY,STACK,RETURN,agrees,angr,blob,c,integer,load,put,require,return_call,unsigned


def verify(env,shake,builder=False):
    image = env.image
    family = b'9shake_ops' if shake else b'8sha2_ops'
    job = b'21build_leaves_parallel' if builder else b'13sign_parallel'
    suffix = family+job+f'Kj{env.n:x}_'.encode()
    def symbol(*parts):
        at, = [a for n,a in image.symbols if all(part in n for part in parts)]
        return at
    pc = symbol(b'4pool7execute',suffix)
    end = image.starts[image.starts.index(pc)+1]
    name, = [name for name,a in image.symbols if a==pc]
    _,words = image.function(name,b'')
    worker = symbol(b'__RNCINvNtNt',suffix)
    trampoline = symbol(b'10trampoline',suffix)
    trampoline_word = int.from_bytes(image.read(b'__text',trampoline,4),'little')
    require(trampoline_word>>26==5 and branch(trampoline,trampoline_word)==worker,'incorrect worker trampoline')
    pool_init = symbol(b'__RINvM',b'4pool4PoolE10initialize',b'11global_pool')
    workers_init = symbol(b'__RINvM',b'8OnceLockjE10initialize',b'14ensure_workers')
    guard = symbol(b'4pool',b'9PoolGuard',b'4Drop4drop')
    count_at = next(a for name,a in image.symbols if name==b'__MergedGlobals' and
                    any(a==addr+16 for n,addr in image.symbols if b'4pool11PARALLELISM' in n))
    pool = count_at+16
    handoff = None
    if not builder:
        from cache_ticket_handoff import verify as check_ticket_handoff
        handoff = check_ticket_handoff(env,family,pc,worker,trampoline,pool)
    closure = KEY+0x6a0000
    slot_ptrs = blob('worker_slot_array',8)
    available = c.BVS('pool_slot_count',60).zero_extend(4)
    spawned = blob('spawned_workers',8)
    limit = blob('max_threads',8)
    helpers = c.If(c.ULT(limit-1,spawned),limit-1,spawned)
    busy = c.BVS('pool_owned',1).zero_extend(7)
    scrub = c.BVS('scrub',1).zero_extend(63)
    have_pool,have_workers = [blob('once_state',8) for _ in range(2)]
    s = env.blank(pc)
    s.regs.x0,s.regs.x1,s.regs.x2 = limit,scrub,closure
    s.add_constraints(c.ULE(spawned,available))
    put(s,count_at+8,spawned,8)
    put(s,pool+8,slot_ptrs,8)
    put(s,pool+16,available,8)
    s.globals['events'] = ()
    s.globals['stores'] = ()
    saved = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    def arg(t,j,val):
        agrees(t,getattr(t.regs,f'x{j}'),val,'pool callee argument')
    def once(t,at,old):
        agrees(t,t.regs.x8,at,'wrong Once flag load')
        t.regs.x8 = old
    for j,at,value in ((16,pool+128,have_pool),(22,count_at,have_workers),(95,count_at,have_workers)):
        require(words[j]==0xf8bfc108,'Once flag must be an acquire')
        env.project.hook(pc+4*j,lambda t,p=at,v=value:once(t,p,v),length=4)
    def claim(t):
        arg(t,10,pool+120)
        arg(t,9,0)
        arg(t,11,1)
        t.regs.x9 = busy.zero_extend(56)
        t.globals['events'] += ('claim',)
    require(words[34]==0x08e97d4b,'wrong acquire compare/exchange')
    env.project.hook(pc+34*4,claim,length=4)
    def access(t,ev):
        p = integer(t,getattr(t.inspect,ev+'_address'))
        n = getattr(t.inspect,ev+'_length')
        if n is None:
            n = getattr(t.inspect,ev+'_expr').size()//8
        if integer(t,t.regs.sp)<=p and p+n<=STACK:
            return
        if ev=='mem_read':
            require((p,n) in ((count_at+8,8),(pool+8,8),(pool+16,8)),'pool read escaped its descriptor')
            return
        agrees(t,busy,0,'unclaimed pool publication')
        require('claim' in t.globals['events'],'pool record changed before ownership')
        expect = {pool+24:(8,trampoline),pool+32:(8,closure),pool+40:(1,scrub[7:0]),
                  pool+80:(8,helpers*2),pool+121:(1,0)}
        require(p in expect and n==expect[p][0],'wrong claimed-pool store')
        agrees(t,t.inspect.mem_write_expr,expect[p][1],'wrong shared job record')
        t.globals['stores'] += (p-pool,)
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda t,e=ev:access(t,e))
    def walk(origin,stops):
        todo,ends = [(origin,0)],[]
        while todo:
            t,i = todo.pop()
            if i and t.addr in stops:
                ends.append(t)
                continue
            require(i<100,'pool entry did not terminate')
            if t.addr in (workers_init,pool_init,worker):
                if t.addr==worker:
                    arg(t,0,closure)
                    t.globals['events'] += ('worker',)
                elif t.addr==workers_init:
                    arg(t,0,count_at)
                    agrees(t,unsigned(t,t.regs.x1),pool,'worker initialization pool')
                    t.globals['events'] += ('workers_init',)
                else:
                    arg(t,0,pool)
                    t.globals['events'] += ('pool_init',)
                return_call(t)
                todo.append((t,i+1))
            else:
                require(pc<=t.addr<end,'unexpected pool entry call')
                nx = env.project.factory.successors(t,extra_stop_points=stops)
                require(nx.flat_successors and not nx.unconstrained_successors,'unresolved pool branch')
                todo.extend((kid,i+1) for kid in nx.flat_successors)
        return ends
    head = pc+51*4
    ends = walk(s,{head,RETURN})
    require(not c.Solver().satisfiable(extra_constraints=[*s.solver.constraints,
            ~c.Or(*(c.And(*t.solver.constraints) for t in ends))]),'restricted dispatcher inputs')
    for t in ends:
        dispatched = t.addr==head
        multi = c.UGE(limit,2)
        seq = t.globals['events']
        for who,cond in [('pool_init',c.And(multi,have_pool!=0)),('workers_init',c.And(multi,have_workers!=0)),
                         ('claim',c.And(multi,helpers!=0)),('worker',not dispatched)]:
            agrees(t,cond,who in seq,'dispatcher event condition')
        require(seq==tuple(who for who in ('pool_init','workers_init','claim','worker') if who in seq),
                'dispatcher event order')
        agrees(t,c.And(multi,helpers!=0,busy==0),dispatched,'wrong caller fallback')
        if dispatched:
            require(t.globals['stores']==(24,32,40,80,121),'incorrect shared writes before pending')
            for r,v in ((8,helpers*8),(9,0),(10,slot_ptrs),(11,2),(19,closure),(21,pool)):
                arg(t,r,v)
            agrees(t,unsigned(t,t.regs.sp+8),pool,'guard pool at publication')
        else:
            require(not t.globals['stores'],'fallback changed a claimed pool')
            agrees(t,t.regs.sp,STACK,'pool fallback stack')
            for r,v in enumerate(saved,18):
                arg(t,r,v)
    template = next(t for t in ends if t.addr==head)
    check_slot_loop(env,pc,words,head)
    check_completion(env,pc,words,template,worker,guard,pool,closure,saved)
    return handoff


def check_slot_loop(env,pc,words,head):
    # Generalize the current pointer, remaining slots, and prior wake decision.
    t = env.blank(head)
    t.regs.sp = STACK-64
    cursor = blob('current_slot_address',8)
    remaining = c.BVS('remaining_slots',60).zero_extend(4)
    wake = c.BVS('earlier_parked',1).zero_extend(63)
    old = blob('old_slot_state',4)
    arc = blob('current_arc_pointer',8)
    t.add_constraints(remaining!=0)
    t.regs.x8,t.regs.x9,t.regs.x10,t.regs.x11 = remaining*8,wake,cursor,2
    t.globals['exchanges'] = 0
    t.globals['handle_reads'] = 0
    def read(st):
        require(st.scratch.ins_addr==head and st.globals['exchanges']==0,'slot read outside publication cursor load')
        st.globals['handle_reads'] += 1
        agrees(st,st.inspect.mem_read_address,cursor,'wrong worker slot pointer')
        require(integer(st,st.inspect.mem_read_length)==8,'wrong worker slot load width')
        st.memory.store(READBUF,arc,endness='Iend_LE',inspect=False)
        st.inspect.mem_read_address = READBUF
    t.inspect.b('mem_read',when=angr.BP_BEFORE,action=read)
    t.inspect.b('mem_write',when=angr.BP_BEFORE,action=lambda _:require(False,'unexpected worker-array write'))
    def exchange(st):
        require(st.globals['handle_reads']==1,'slot exchange without exactly one handle load')
        agrees(st,st.regs.x12,arc+128,'wrong worker state address')
        agrees(st,st.regs.w11,2,'wrong pending state')
        st.regs.x12 = old.zero_extend(32)
        st.globals['exchanges'] += 1
    require(words[53]==0xb8eb818c,'worker pending swap must be acquire-release')
    env.project.hook(pc+53*4,exchange,length=4)
    preserved = {j:getattr(t.regs,f'x{j}') for j in range(18,31)}
    before = t.copy()
    used = trace_reads(t)
    todo,ends = [(t,0)],[]
    while todo:
        st,i = todo.pop()
        if i and st.addr in (head,pc+59*4):
            st.globals['trace_tail'] = False
            ends.append(st)
            continue
        require(i<6 and head<=st.addr<pc+59*4,'worker swap left its loop')
        nx = env.project.factory.successors(st,extra_stop_points={head,pc+59*4})
        require(nx.flat_successors and not nx.unconstrained_successors,'unresolved worker swap branch')
        todo.extend((kid,i+1) for kid in nx.flat_successors)
    require(len(ends)==2 and not c.Solver().satisfiable(extra_constraints=[remaining!=0,
            ~c.Or(*(c.And(*st.solver.constraints) for st in ends))]),'restricted worker-slot iteration')
    for st in ends:
        agrees(st,remaining==1,st.addr!=head,'wrong last worker')
        require(st.globals['exchanges']==1,'wrong number of pending swaps')
        new_wake = c.If(old==1,c.BVV(1,64),wake)
        agrees(st,st.regs.x9,new_wake,'wrong notification decision')
        agrees(st,st.regs.x8,(remaining-1)*8,'wrong remaining slots')
        agrees(st,st.regs.x10,cursor+8,'wrong next worker address')
        check_backedge(st,before,used,set(),{cursor.hash():cursor+8,
                       wake.args[-1].hash():new_wake[0:0],remaining.args[-1].hash():(remaining-1)[59:0]})
        # Completion uses the same installed job and guard after any iteration.
        for j,v in preserved.items():
            agrees(st,getattr(st.regs,f'x{j}'),v,'worker loop clobbered caller')


def check_completion(env,pc,words,template,worker,guard,pool,closure,saved):
    def one(*parts):
        addr, = [addr for name,addr in env.image.symbols if all(p in name for p in parts) and name.endswith(parts[-1])]
        return addr
    lock = one(b'4unix4sync5mutex',b'5Mutex4lock')
    unlock = one(b'4unix4sync5mutex',b'5Mutex6unlock')
    notify = one(b'6poison7condvar',b'10notify_all')
    slow = one(b'11panic_count17is_zero_slow_path')
    panic_count = one(b'11panic_count18GLOBAL_PANIC_COUNT')
    mutex_init = one(b'__RINvM',b'7OnceBox',b'5Mutex3get0',b'6slhdsa')
    addr = KEY+0x6b0000
    wake,initialized = [c.BVS(s,1) for s in ('need_notify','mutex_initialized')]
    before,after = [blob('panic_count',8) for _ in range(2)]
    quiet = [c.BVS('zero_slow_result',1).zero_extend(63) for _ in range(2)]
    # Recreate the dispatcher frame from the checked claimed entry, then
    # allow all memory observations made by the notification path.
    s = env.blank(pc+59*4)
    s.regs.sp = STACK-64
    s.regs.x9,s.regs.x19,s.regs.x21 = wake.zero_extend(63),closure,pool
    s.regs.x29 = STACK-16
    for j in range(18,31):
        if j not in (19,21,29,30):
            setattr(s.regs,f'x{j}',saved[j-18])
    for off in range(8,64,8):
        put(s,STACK-64+off,unsigned(template,STACK-64+off),8)
    s.globals['events'] = ()
    def flag(t):
        agrees(t,t.regs.x21,pool,'wrong park-lock receiver')
        t.regs.x0 = c.If(initialized==1,c.BVV(addr,64),c.BVV(0,64))
    require(words[60]==0xd94302a0,'park mutex pointer must be acquired')
    env.project.hook(pc+60*4,flag,length=4)
    def access(t,ev):
        at = integer(t,getattr(t.inspect,ev+'_address'))
        n = integer(t,getattr(t.inspect,ev+'_length'))
        if integer(t,t.regs.sp)<=at and at+n<=STACK:
            return
        seq = t.globals['events']
        if ev=='mem_read' and at==panic_count and n==8:
            putval = after if 'notify' in seq else before
        elif ev=='mem_read' and at==pool+48 and n==8:
            putval = c.BVV(addr,64)
        elif at==pool+56 and n==1:
            if ev=='mem_write':
                agrees(t,t.inspect.mem_write_expr,1,'wrong poison flag')
                return
            putval = blob('poisoned',1)
        else:
            raise ValueError('unexpected parked notification memory access')
        t.memory.store(READBUF,putval,endness='Iend_LE',inspect=False)
        t.inspect.mem_read_address = READBUF
    for e in ('mem_read','mem_write'):
        s.inspect.b(e,when=angr.BP_BEFORE,action=lambda t,ev=e:access(t,ev))
    todo,ends = [s],[]
    calls = {lock:'lock',unlock:'unlock',notify:'notify',slow:'panic_check',mutex_init:'mutex_init',worker:'worker',guard:'guard'}
    while todo:
        t = todo.pop()
        seq = t.globals['events']
        if t.addr==RETURN:
            remaining = tuple(e for e in seq if e not in ('panic_check','mutex_init'))
            require(remaining in (('worker','guard'),('lock','notify','unlock','worker','guard')),'wrong dispatch completion order')
            agrees(t,wake==1,'notify' in remaining,'lost or spurious park notification')
            agrees(t,c.And(wake==1,initialized==0),'mutex_init' in seq,'wrong park mutex initialization')
            agrees(t,t.regs.sp,STACK,'dispatch return stack')
            for j,v in enumerate(saved,18):
                agrees(t,getattr(t.regs,f'x{j}'),v,'dispatch return register')
            ends.append(t)
        elif t.addr in calls:
            name = calls[t.addr]
            t.globals['events'] += (name,)
            ret = None
            if name=='panic_check':
                ret = quiet[int('notify' in seq)]
            elif name=='guard':
                agrees(t,t.regs.x0,t.regs.sp+8,'wrong guard descriptor')
                agrees(t,unsigned(t,t.regs.x0),pool,'wrong guard pool')
            else:
                agrees(t,t.regs.x0,{'lock':addr,'unlock':addr,'mutex_init':pool+48,'worker':closure,
                                    'notify':pool+64}[name],'notification/callback receiver')
                if name=='mutex_init':
                    ret = addr
            return_call(t,ret)
            todo.append(t)
        else:
            require(pc<=t.addr<pc+len(words)*4 and len(seq)<=10,'unexpected wait or control in dispatcher')
            nx = env.project.factory.successors(t)
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved notification branch')
            todo.extend(nx.flat_successors)
    require(ends and not c.Solver().satisfiable(extra_constraints=[~c.Or(*(c.And(*t.solver.constraints) for t in ends))]),
            'missing dispatcher notification history')
