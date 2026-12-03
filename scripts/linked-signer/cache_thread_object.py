"""Check the linked thread-ID CAS loop and the ThreadInner Arc supplied to the child."""
from wots_chains import (KEY,RETURN,STACK,agrees,angr,blob,c,integer,put,require,return_call,unsigned)


def check_id(env):
    pc,end = env.fun(b'8ThreadId3new',b'3std6thread2id')
    exhausted = env.fun(b'8ThreadId3new9exhausted',b'3std6thread2id')[0]
    counter, = [p+56 for n,p in env.image.symbols if n.endswith(b'__MergedGlobals.1423')]
    before,seen = blob('initial_id_counter',8),blob('current_id_counter',8)
    s = env.blank(pc)
    put(s,counter,before,8)
    abi = [getattr(s.regs,f'x{i}') for i in range(18,31)]
    vec = [getattr(s.regs,f'd{i}') for i in range(8,16)]
    head = pc+24
    word = int.from_bytes(env.image.read(b'__text',pc+40,4),'little')
    require(word==0xc8aa7d00,'incorrect ThreadId compare-exchange')
    def cas(st):
        agrees(st,st.regs.x8,counter,'different ThreadId counter at CAS')
        agrees(st,st.regs.x10,before,'incorrect expected ThreadId')
        agrees(st,st.regs.x0,before+1,'incorrect proposed ThreadId')
        st.globals['cas'] = True
        put(st,counter,c.If(seen==before,st.regs.x0,seen),8)
        st.regs.x10 = seen
    env.project.hook(pc+40,cas,length=4)
    s.globals['cas'] = False
    def mem(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        length = getattr(st.inspect,event+'_length')
        require(integer(st,st.regs.sp)<=at and at+length<=STACK or at==counter and length==8 and
                (event=='mem_read' or st.addr==pc+40),'ThreadId accessed unrelated storage')
    for event in ('mem_read','mem_write'):
        s.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:mem(st,e))
    entry, = env.project.factory.successors(s,extra_stop_points={head}).flat_successors
    require(entry.addr==head and not entry.solver.constraints,'ThreadId entry')
    agrees(entry,entry.regs.x9,before,'incorrect initial ThreadId observation')
    agrees(entry,entry.regs.x8,counter,'wrong global ID counter')
    saved = entry.memory.load(STACK-16,16)
    pending,ends = [(entry,0)],[]
    while pending:
        st,steps = pending.pop()
        at = st.addr
        if steps and at in (RETURN,exhausted,head):
            agrees(st,before==(1<<64)-1,at==exhausted,'ThreadId exhausted branch')
            agrees(st,st.globals['cas'],at!=exhausted,'ThreadId CAS occurrence')
            if at==RETURN:
                agrees(st,seen,before,'ThreadId returned after lost CAS')
                agrees(st,st.regs.x0,seen+1,'returned ThreadId')
                agrees(st,unsigned(st,counter),st.regs.x0,'ID differs from stored counter')
                agrees(st,st.regs.x0!=0,True,'zero ThreadId')
                agrees(st,st.regs.sp,STACK,'ThreadId return SP')
                for i,v in enumerate(abi,18):
                    agrees(st,getattr(st.regs,f'x{i}'),v,'ThreadId return ABI')
            elif at==head:
                agrees(st,before!=seen,True,'unnecessary ID retry')
                agrees(st,st.regs.x9,seen,'retry lost observed counter')
                agrees(st,unsigned(st,counter),seen,'lost CAS changed counter')
                agrees(st,st.regs.x8,counter,'retry changed counter address')
                agrees(st,st.regs.sp,STACK-16,'ThreadId retry SP')
                agrees(st,st.memory.load(STACK-16,16),saved,'ThreadId retry frame')
                for i,v in enumerate(abi[:11],18):
                    agrees(st,getattr(st.regs,f'x{i}'),v,'ThreadId retry ABI')
            if at!=exhausted:
                for i,v in enumerate(vec,8):
                    agrees(st,getattr(st.regs,f'd{i}'),v,'ThreadId SIMD ABI')
            ends.append(st)
            continue
        require(pc<=at<end and steps<12,'unexpected ThreadId instruction')
        nx = env.project.factory.successors(st,extra_stop_points={head})
        require(nx.flat_successors and not nx.unconstrained_successors,'unresolved ThreadId CAS')
        pending.extend((u,steps+1) for u in nx.flat_successors)
    agrees(s,c.Or(*(c.And(*t.solver.constraints) for t in ends)),True,'uncovered ThreadId inputs')


def check_object(env,imports):
    pc,end = env.fun(b'6thread6threadNtB4_6Thread3new',b'3std')
    convert = env.fun(b'6StringE4from',b'16ThreadNameString')[0]
    panic = env.fun(b'9panicking9panic_fmt',b'4core')[0]
    oom = env.fun(b'18handle_alloc_error',b'5alloc')[0]
    layout,layout_end = env.fun(b'32arcinner_layout_for_value_layout',b'5alloc4sync')
    obj,name,utf8 = [KEY+0x3500000+256*i for i in range(3)]
    ident,capacity,length,sem = [blob(t,8) for t in ('id','name_capacity','converted_length','semaphore')]
    alloc_ok = c.BVS('thread_allocated',1)==1
    s = env.blank(pc)
    s.regs.x0,s.regs.x1 = ident,name
    put(s,name,capacity,8)
    s.add_constraints(length!=0,ident!=0)
    s.globals['allocation'] = s.globals['converted'] = s.globals['semaphore'] = False
    abi = [getattr(s.regs,f'x{i}') for i in range(18,31)]
    simd = [getattr(s.regs,f'd{i}') for i in range(8,16)]
    def access(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        spans = [(integer(st,st.regs.sp),STACK)]
        if st.globals['allocation']:
            spans.append((obj,obj+72))
        if event=='mem_read':
            spans.append((name,name+24))
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'thread constructor storage')
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:access(st,e))
    pending,ends = [(s,0)],[]
    while pending:
        st,steps = pending.pop()
        at = st.addr
        require(steps<40,'unbounded thread constructor')
        if at in (RETURN,oom,panic):
            agrees(st,alloc_ok,at!=oom,'wrong thread allocation outcome')
            agrees(st,c.And(alloc_ok,sem==0),at==panic,'wrong thread semaphore outcome')
            agrees(st,capacity!=(1<<64)-1,st.globals['converted'],'wrong thread-name branch')
            if at==RETURN:
                agrees(st,st.regs.x0,obj,'constructed Thread Arc')
                for off,value in ((0,1),(8,1),(16,ident),(24,utf8 if st.globals['converted'] else 0),(40,3),(56,sem)):
                    agrees(st,unsigned(st,obj+off),value,'incorrect ThreadInner field')
                if st.globals['converted']:
                    agrees(st,unsigned(st,obj+32),length,'incorrect thread name length')
                agrees(st,unsigned(st,obj+64,1),0,'thread parker initialization')
                agrees(st,st.regs.sp,STACK,'thread constructor SP')
                for i,v in enumerate(abi,18):
                    agrees(st,getattr(st.regs,f'x{i}'),v,'thread constructor ABI')
                for i,v in enumerate(simd,8):
                    agrees(st,getattr(st.regs,f'd{i}'),v,'thread constructor SIMD ABI')
            ends.append(st)
            continue
        if at==convert:
            agrees(st,st.regs.x0,name,'thread-name string conversion')
            require(not st.globals['converted'],'duplicate thread-name conversion')
            st.globals['converted'] = True
            return_call(st,utf8)
            st.regs.x1 = length
        elif imports.get(at)=='_malloc':
            agrees(st,st.regs.x0,72,'thread Arc allocation size')
            require(not st.globals['allocation'],'duplicate thread Arc allocation')
            st.globals['allocation'] = True
            return_call(st,c.If(alloc_ok,c.BVV(obj,64),c.BVV(0,64)))
        elif imports.get(at)=='_dispatch_semaphore_create':
            agrees(st,st.regs.x0,0,'thread semaphore initial count')
            require(st.globals['allocation'] and not st.globals['semaphore'],'thread semaphore call order')
            st.globals['semaphore'] = True
            return_call(st,sem)
        else:
            require(pc<=at<end or layout<=at<layout_end,f'unknown thread constructor call {at:#x}')
            nx = env.project.factory.successors(st)
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved thread constructor')
            pending.extend((u,steps+1) for u in nx.flat_successors)
            continue
        pending.append((st,steps+1))
    agrees(s,c.Or(*(c.And(*t.solver.constraints) for t in ends)),True,'uncovered thread constructor input')
