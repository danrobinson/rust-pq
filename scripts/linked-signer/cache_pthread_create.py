"""Verify Thread::new hands the owned startup record to the linked Darwin pthread entry."""
from wots_chains import (KEY,STACK,RETURN,agrees,angr,blob,c,integer,put,
                         require,return_call,unsigned)


def verify(env,imports):
    pc,end = env.fun(b'4unixNtB5_6Thread3new',b'3std3sys6thread')
    start = env.fun(b'12thread_start',b'3std3sys6thread')[0]
    drop = env.fun(b'10ThreadInitEEB1g_',b'4core3ptr9drop_glue')[0]
    panic = env.fun(b'13assert_failedllECs94ywNuU4lQG_3std',b'4core')[0]
    os_table, = [p for name,p in env.image.symbols if name.endswith(b'12OS_FUNCTIONS')]
    configure, = [p for name,p in env.image.symbols if name.endswith(b'19set_functions_inner')]
    text,size,_ = env.image.sections[b'__text']
    arg = KEY+0x2f00000
    requested,page,handle = [blob(n,8) for n in ('requested_stack','page_size','pthread')]
    init,first,second,create,destroy = [blob(n,4) for n in ('attr_init','attr_set','attr_retry','pthread_create','attr_destroy')]
    stack_size = c.If(c.ULT(requested,16384),c.BVV(16384,64),requested)
    s = env.blank(pc)
    s.regs.x0,s.regs.x1 = requested,arg
    put(s,os_table,blob('os_error_functions',8),8)
    s.globals['events'] = ()
    saved = [getattr(s.regs,f'x{i}') for i in range(18,31)]
    simd = [getattr(s.regs,f'd{i}') for i in range(8,16)]
    def guard(st,ev):
        at = integer(st,getattr(st.inspect,ev+'_address'))
        n = getattr(st.inspect,ev+'_length')
        if n is None:
            n = getattr(st.inspect,ev+'_expr').size()//8
        require(integer(st,st.regs.sp)<=at and at+n<=STACK or at==os_table and n==8
                and (ev=='mem_read' or configure<=st.addr<text+size),'pthread wrapper escaped caller storage')
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:guard(st,e))
    pending,ends = [(s,0)],[]
    attr = STACK-0x78
    ready = c.And(init==0,c.Or(first==0,c.And(first==22,second==0)))
    rejected_size = c.And(first==22,second!=0)
    panics = c.Or(init!=0,c.And(first!=0,first!=22),destroy!=0)
    while pending:
        st,steps = pending.pop()
        require(steps<40,'unbounded pthread startup wrapper')
        at,seq = st.addr,st.globals['events']
        if at in (RETURN,panic):
            agrees(st,panics,at==panic,'incorrect pthread attribute failure path')
            agrees(st,ready,'create' in seq,'missing or extra pthread_create')
            if at==RETURN:
                success = c.And(ready,create==0)
                agrees(st,st.regs.x0,c.If(success,c.BVV(0,64),c.BVV(1,64)),'thread startup Result tag')
                agrees(st,success,'drop' not in seq,'thread startup record ownership')
                require(seq.count('destroy')==1,'attribute destruction count')
                if 'drop' not in seq:
                    agrees(st,st.regs.x1,handle,'returned pthread handle')
                elif 'create' in seq:
                    agrees(st,st.regs.x1,c.Concat(create,c.BVV(2,32)),'pthread error propagation')
                else:
                    agrees(st,rejected_size,True,'unexplained startup failure')
                agrees(st,st.regs.sp,STACK,'thread startup SP')
                for i,v in enumerate(saved,18):
                    agrees(st,getattr(st.regs,f'x{i}'),v,'thread startup ABI')
                for i,v in enumerate(simd,8):
                    agrees(st,getattr(st.regs,f'd{i}'),v,'thread startup SIMD ABI')
            ends.append(st)
            continue
        op = imports.get(at)
        if op=='_pthread_attr_init':
            require(not seq,'duplicate attribute initialization')
            agrees(st,st.regs.x0,attr,'attribute initialization pointer')
            name,result = 'init',init
        elif op=='_pthread_attr_setstacksize':
            require(seq in (('init',),('init','set','page')),'unexpected stack-size call')
            retry = len(seq)>1
            agrees(st,st.regs.x0,attr,'stack-size attribute pointer')
            agrees(st,st.regs.x1,((stack_size+page-1)&-page) if retry else stack_size,'pthread stack size')
            name,result = ('retry',second) if retry else ('set',first)
        elif op=='_sysconf':
            require(seq==('init','set'),'unexpected page-size call')
            agrees(st,st.regs.x0,29,'Darwin page-size selector')
            name,result = 'page',page
        elif op=='_pthread_create':
            require(seq in (('init','set'),('init','set','page','retry')),'pthread launch order')
            args = (STACK-56,attr,start,arg)
            for i,v in enumerate(args):
                agrees(st,getattr(st.regs,f'x{i}'),v,'pthread start function, argument, or attributes')
            put(st,st.regs.x0,handle,8)
            name,result = 'create',create
        elif op=='_pthread_attr_destroy':
            require('destroy' not in seq and seq[0]=='init','duplicate attribute destruction')
            agrees(st,st.regs.x0,attr,'pthread destroy pointer')
            name,result = 'destroy',destroy
        elif at==drop:
            require('drop' not in seq,'startup record already released')
            agrees(st,st.regs.x0,arg,'released a different thread startup record')
            name,result = 'drop',None
        else:
            require(pc<=at<end or configure<=at<text+size,f'unknown pthread startup call {at:#x}')
            nx = env.project.factory.successors(st)
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved pthread startup branch')
            pending.extend((u,steps+1) for u in nx.flat_successors)
            continue
        st.globals['events'] += (name,)
        return_call(st,result.zero_extend(32) if result is not None and result.size()==32 else result)
        pending.append((st,steps+1))
    agrees(s,c.Or(*(c.And(*t.solver.constraints) for t in ends)),True,'pthread startup omitted an OS result')
