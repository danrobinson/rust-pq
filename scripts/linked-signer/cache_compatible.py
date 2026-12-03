"""Derive the cache/key compatibility predicate from all normal and panic exits."""
from wots_batch import READBUF
from wots_chains import KEY,STACK,RETURN,agrees,angr,blob,c,integer,put,require,wrbytes


def replay_matching(env,st,entry,end):
    """Run a successful native check for every value admitted by the caller."""
    require(st.addr==entry,'wrong cache compatibility entry')
    stack,resume = integer(st,st.regs.sp),integer(st,st.regs.lr)
    initial = tuple(st.solver.constraints)
    for _ in range(90):
        if st.addr==resume:
            agrees(st,st.regs.sp,stack,'compatibility return SP')
            domain = c.Solver()
            domain.add(initial)
            require(domain.satisfiable() and not domain.satisfiable(extra_constraints=[~c.And(*st.solver.constraints)]),
                    'cache compatibility excluded a valid generated or matching key')
            st.solver.reload_solver(list(initial))
            return st
        require(entry<=st.addr<end,'compatible key or cache rejected')
        successors = env.project.factory.successors(st)
        require(len(successors.flat_successors)==1 and not successors.unconstrained_successors,'ambiguous compatibility')
        st = successors.flat_successors[0]
    raise ValueError('cache compatibility failed to return')


def verify(env):
    n = env.n
    pc,end = env.fun(f'12TopTreeCacheKj{n:x}_E17assert_compatibleB4_'.encode(),b'5cache')
    panic = {a for name,a in env.image.symbols if b'9panicking' in name and
             any(x in name for x in (b'9panic_fmt',b'13assert_failed',b'18panic_bounds_check'))}
    cache,params,key = [KEY+0x220000+j*65536 for j in range(3)]
    s = env.blank(pc)
    length,block,nodes,base = [blob(tag,8) for tag in ('key_len','param_n','node_count','node_ptr')]
    cached_seed,cached_root,key_seed,key_root = [blob(tag,n) for tag in ('cache_seed','cache_root','key_seed','key_root')]
    hp,d,ch,cd = [blob(tag,4) for tag in ('param_hp','param_d','cache_hp','cache_d')]
    for j,v in enumerate((cache,params,key,length)):
        setattr(s.regs,f'x{j}',v)
    for at,v in ((params,block),(params+20,d),(params+24,hp),(cache+8,base),(cache+16,nodes),
                 (cache+56+n,ch),(cache+60+n,cd)):
        put(s,at,v,v.size()//8)
    wrbytes(s,cache+48,cached_seed)
    wrbytes(s,key+2*n,key_seed)
    wrbytes(s,key+3*n,key_root)
    compatible = c.And(block==n,hp==ch,d==cd,length==4*n,cached_seed==key_seed,nodes!=0,cached_root==key_root)
    saved = [getattr(s.regs,f'x{i}') for i in range(18,31)]
    def access(st,ev):
        p = getattr(st.inspect,ev+'_address')
        k = getattr(st.inspect,ev+'_length')
        if k is None:
            k = getattr(st.inspect,ev+'_expr').size()//8
        if not isinstance(p,int) and p.symbolic:
            require(ev=='mem_read','compatibility check writes to its tree')
            delta = integer(st,p-(base+(nodes-1)*n))
            require(0<=delta and delta+k<=n,'root comparison reads outside final tree node')
            agrees(st,nodes!=0,True,'root comparison in empty tree')
            st.memory.store(READBUF,cached_root.get_bytes(delta,k),endness='Iend_BE',inspect=False)
            st.inspect.mem_read_address = READBUF
            return
        at = integer(st,p)
        ranges = [(integer(st,st.regs.sp),STACK)]
        if ev=='mem_read':
            ranges.extend(((params,params+8),(params+20,params+28),(cache+8,cache+24),
                           (cache+48,cache+48+n),(cache+56+n,cache+64+n)))
            if key+2*n<=at<key+4*n:
                agrees(st,length==4*n,True,'public fields read before key length check')
                ranges.append((key+2*n,key+4*n))
        require(any(a<=at and at+k<=b for a,b in ranges),'invalid compatibility access')
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:access(st,e))
    todo,ends = [(s,0)],[]
    while todo:
        st,i = todo.pop()
        if st.addr in panic or st.addr==RETURN:
            agrees(st,compatible,st.addr==RETURN,'incorrect cache compatibility result')
            ends.append(st)
            if st.addr==RETURN:
                agrees(st,st.regs.sp,STACK,'compatibility return frame')
                for j,v in enumerate(saved,18):
                    agrees(st,getattr(st.regs,f'x{j}'),v,'compatibility return register')
            continue
        require(i<90 and pc<=st.addr<end,'unexpected cache compatibility exit')
        nx = env.project.factory.successors(st)
        require(nx.flat_successors and not nx.unconstrained_successors,'unresolved compatibility branch')
        todo.extend((kid,i+1) for kid in nx.flat_successors)
    require(not c.Solver().satisfiable(extra_constraints=[~c.Or(*(c.And(*st.solver.constraints) for st in ends))]),
            'incomplete key and cache compatibility cases')
