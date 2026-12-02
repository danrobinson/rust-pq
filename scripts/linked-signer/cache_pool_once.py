"""Check the linked global Once captures, worker-count probe and constructed pool publication."""
import re
import subprocess
from wots_chains import (KEY,RESULT,RETURN,STACK,agrees,angr,blob,c,integer,load,put,
                         require,return_call,unsigned,wrbytes)


def entries(env,label):
    names = [name for name,p in env.image.symbols if label in name and b'10initialize' in name]
    return [env.fun(next(n for n in names if n.startswith(prefix)),b'') for prefix in
            (b'__RINvM',b'__RNS',b'__RNC')]


def verify(env,path,imports):
    symbols = dict(env.image.symbols)
    def unique(tag):
        p, = [p for name,p in symbols.items() if tag in name]
        return p
    avail = unique(b'4pool11PARALLELISM')
    backend = unique(b'5queueNtB2_4Once4call')
    fixups = subprocess.check_output(['xcrun','dyld_info','-fixups',path],text=True)
    rebases = {int(at,16):int(v,16) for at,v in re.findall(r'__DATA_CONST\s+__const\s+(0x\w+)\s+rebase\s+(0x\w+)',fixups)}
    outlines = [(p,env.image.starts[env.image.starts.index(p)+1]) for name,p in env.image.symbols
                if re.fullmatch(rb'_OUTLINED_FUNCTION_\d+',name)]
    captures = KEY+0x2500000
    for label in (b'17available_threads',b'11global_pool',b'14ensure_workers'):
        ((pc,end),(vt,_),(cb,_)) = entries(env,label)
        pool = label==b'11global_pool'
        spawn = label==b'14ensure_workers'
        record = avail+(32 if pool else 16 if spawn else 0)
        flag,payload = (record+128,record) if pool else (record,record+8)
        s = env.blank(pc)
        s.regs.x0,s.regs.x1 = record,captures
        state = blob('once_state',8)
        def acquire(st):
            agrees(st,st.regs.x0,record,'global Once record')
            st.regs.x8 = state
        w = int.from_bytes(env.image.read(b'__text',pc,4),'little')
        require(w==(0xd9480008 if pool else 0xf8bfc008),'global Once acquire encoding')
        env.project.hook(pc,acquire,length=4)
        def memory(st,ev):
            at = integer(st,getattr(st.inspect,ev+'_address'))
            size = getattr(st.inspect,ev+'_length')
            if size is None:
                size = getattr(st.inspect,ev+'_expr').size()//8
            require(integer(st,st.regs.sp)<=at and at+size<=STACK,'global Once accessed outside closure frame')
        for ev in ('mem_read','mem_write'):
            s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:memory(st,e))
        s.globals['published'] = False
        preserved = [getattr(s.regs,f'x{i}') for i in range(18,31)]
        pending,ends = [(s,0)],[]
        while pending:
            st,steps = pending.pop()
            require(steps<20,'unbounded global Once trampoline')
            if st.addr==RETURN:
                agrees(st,state!=0,st.globals['published'],'global Once missing or redundant backend call')
                agrees(st,st.regs.sp,STACK,'global Once SP')
                for i,v in enumerate(preserved,18):
                    agrees(st,getattr(st.regs,f'x{i}'),v,'global Once ABI')
                ends.append(st)
            elif st.addr==backend:
                require(not st.globals['published'],'duplicate global Once backend')
                agrees(st,st.regs.x0,flag,'global Once backend flag')
                agrees(st,st.regs.x1,1,'global Once force')
                ptr = integer(st,unsigned(st,st.regs.x2))
                stored = (captures,payload) if spawn else (payload,)
                for i,v in enumerate(stored):
                    agrees(st,unsigned(st,ptr+8*i),v,'global Once callback capture')
                table = integer(st,st.regs.x3)
                require([rebases.get(table+i) for i in (24,32)]==[vt,cb],'incorrect global Once callback relocations')
                st.globals['published'] = True
                return_call(st)
                pending.append((st,steps+1))
            else:
                require(pc<=st.addr<end or any(lo<=st.addr<hi for lo,hi in outlines),'unexpected Once callee')
                nx = env.project.factory.successors(st)
                require(nx.flat_successors and not nx.unconstrained_successors,'unresolved global Once branch')
                pending.extend((t,steps+1) for t in nx.flat_successors)
        agrees(s,c.Or(*(c.And(*t.solver.constraints) for t in ends)),True,'global Once state coverage')
    for label in (b'17available_threads',b'11global_pool'):
        for pc,end in entries(env,label)[1:]:
            check_callback(env,imports,avail,pc,end,label==b'11global_pool')


def check_callback(env,imports,avail,pc,end,pool):
    def fn(name):
        return env.fun(name,b'')
    probe = fn(b'9functions21available_parallelism')
    configure, = [p for name,p in env.image.symbols if name.endswith(b'19set_functions_inner')]
    os_table, = [p for name,p in env.image.symbols if name.endswith(b'12OS_FUNCTIONS')]
    top,size,_ = env.image.sections[b'__text']
    allowed = [(pc,end),probe,(configure,top+size)]
    construct = fn(b'4pool8new_pool')[0]
    initialize = entries(env,b'17available_threads')[0][0]
    s = env.blank(pc)
    arg,cap,errno = [KEY+0x2600000+i*256 for i in range(3)]
    s.regs.x0 = arg
    put(s,arg,cap,8)
    put(s,cap,RESULT,8)
    observed,flag = blob('sysconf_return',8),blob('parallelism_once',8)
    threads = c.If(c.Or(observed==0,observed==(1<<64)-1),c.BVV(1,64),observed)
    constructed = blob('constructed_pool',128)
    put(s,errno,blob('errno',4),4)
    put(s,os_table,blob('previous_error_table',8),8)
    put(s,avail+8,threads,8)
    if pool:
        _,words = env.image.function(next(name for name,p in env.image.symbols if p==pc),b'')
        site, = [j for j,w in enumerate(words) if w==0xf8bfc108]
        def once(st):
            agrees(st,st.regs.x8,avail,'pool parallelism Once')
            st.regs.x8 = flag
        env.project.hook(pc+4*site,once,length=4)
    s.globals['events'] = ()
    def guard(st,ev):
        at = integer(st,getattr(st.inspect,ev+'_address'))
        size = getattr(st.inspect,ev+'_length')
        if size is None:
            size = getattr(st.inspect,ev+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),STACK),(cap,cap+8),(RESULT,RESULT+(128 if pool else 8))]
        if ev=='mem_read':
            spans += [(arg,arg+8),(avail+8,avail+16),(errno,errno+4),(os_table,os_table+8)]
        if configure<=st.addr<top+env.image.sections[b'__text'][1]:
            spans.append((os_table,os_table+8))
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'pool callback escaped its inputs')
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:guard(st,e))
    saved = [getattr(s.regs,f'x{i}') for i in range(18,31)]
    pending,ends = [(s,0)],[]
    while pending:
        st,steps = pending.pop()
        at = st.addr
        require(steps<42,'unbounded cold-pool callback')
        if at==RETURN:
            seq = st.globals['events']
            if pool:
                require(seq in (('construct',),('initialize','construct')),'pool constructed out of order')
                agrees(st,flag!=0,seq[0]=='initialize','pool skipped parallelism initialization')
            else:
                require(seq in (('probe',),('probe','errno')),'worker probe sequence')
                agrees(st,observed==(1<<64)-1,len(seq)==2,'wrong worker probe failure path')
            agrees(st,load(st,RESULT,128) if pool else unsigned(st,RESULT),constructed if pool else threads,'global Once result')
            agrees(st,unsigned(st,cap),0,'global callback capture still live')
            agrees(st,st.regs.sp,STACK,'global callback SP')
            for i,v in enumerate(saved,18):
                agrees(st,getattr(st.regs,f'x{i}'),v,'global callback ABI')
            ends.append(st)
            continue
        if at==construct:
            agrees(st,st.regs.x0,threads-1,'new pool slot count')
            wrbytes(st,st.regs.x8,constructed)
            st.globals['events'] += ('construct',)
            return_call(st)
        elif at==initialize:
            agrees(st,st.regs.x0,avail,'parallelism initialization target')
            st.globals['events'] += ('initialize',)
            return_call(st)
        elif imports.get(at)=='_sysconf':
            agrees(st,st.regs.x0,58,'Darwin online processor sysconf selector')
            st.globals['events'] += ('probe',)
            return_call(st,observed)
        elif imports.get(at)=='___error':
            st.globals['events'] += ('errno',)
            return_call(st,errno)
        else:
            require(any(lo<=at<hi for lo,hi in allowed),f'unexpected pool callback callee {at:#x}')
            nx = env.project.factory.successors(st)
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved cold pool callback')
            pending.extend((t,steps+1) for t in nx.flat_successors)
            continue
        pending.append((st,steps+1))
    agrees(s,c.Or(*(c.And(*t.solver.constraints) for t in ends)),True,'cold pool input coverage')
