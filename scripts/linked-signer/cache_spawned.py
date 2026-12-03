"""Check the prefix of pool slots handed to successful native thread spawns."""
from cache_pool_once import entries
from cache_tail_live import check_backedge,trace_reads
from wots_batch import READBUF
from wots_chains import (KEY,RESULT,RETURN,STACK,agrees,angr,blob,c,integer,load,put,
                         require,return_call,unsigned,wrbytes)


def verify(env,vtable):
    _,vt,cb = entries(env,b'14ensure_workers')
    pc,end = cb
    head = pc+4*35
    def sym(*parts):
        p, = [p for name,p in env.image.symbols if all(part in name for part in parts)]
        return p
    fmt = sym(b'3fmt6format12format_inner')
    namefn = sym(b'7Builder4name')
    spawn = sym(b'__RINvNtNt',b'15spawn_uncheckedNCNCNvNtCs',b'14ensure_workers00uEB14_')
    detach = sym(b'4unixNtB5_6ThreadNt',b'4Drop4drop')
    drop1 = sym(b'3ArcNtNtNt',b'6thread6thread5Inner',b'9drop_slow')
    drop2 = sym(b'3ArcINtNtNt',b'6PacketuEE9drop_slow')
    drop_error = sym(b'11CustomOwner',b'4Drop4drop')
    arg,cap,ref,pool = [KEY+0x2d00000+i*256 for i in range(4)]
    count,index,table,slot = [blob(n,8) for n in ('slot_count','previous_successes','slot_table','owned_slot_arc')]
    result_ok = c.BVS('spawn_success',1)==1
    thread,packet,handle,err = [blob(n,8) for n in ('thread_arc','packet_arc','native_handle','io_error')]
    packet_refs,thread_refs = blob('packet_refs',8),blob('thread_refs',8)
    name_bytes,builder = blob('formatted_name',24),blob('named_builder',48)
    s = env.blank(vt[0] if vtable else pc)
    s.regs.x0 = arg
    for p,v in ((arg,cap),(cap,ref),(cap+8,RESULT),(ref,pool),(pool+8,table),(pool+16,count)):
        put(s,p,v,8)
    s.add_constraints(c.ULE(count,((1<<63)-1)//8),thread!=0,packet!=0,thread_refs!=0,packet_refs!=0)
    for event in ('clone','spawn','detach','thread','packet','drop1','drop2','errdrop'):
        s.globals[event] = False
    saved = [getattr(s.regs,f'x{i}') for i in range(18,31)]
    simd = [getattr(s.regs,f'd{i}') for i in range(8,16)]
    def guard(st,ev):
        p = getattr(st.inspect,ev+'_address')
        size = getattr(st.inspect,ev+'_length')
        if size is None:
            size = getattr(st.inspect,ev+'_expr').size()//8
        if not isinstance(p,int) and p.symbolic:
            require(ev=='mem_read' and size==8,'invalid spawn vector access')
            agrees(st,p,table+8*index,'wrong spawn slot index')
            st.inspect.mem_read_address = READBUF
            st.memory.store(READBUF,slot,endness='Iend_LE',inspect=False)
            return
        at = integer(st,p)
        spans = [(integer(st,st.regs.sp),STACK),(cap,cap+8),(RESULT,RESULT+8)]
        if ev=='mem_read':
            spans += [(arg,arg+8),(cap,cap+16),(ref,ref+8),(pool+8,pool+24)]
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'spawn loop escaped live storage')
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:guard(st,e))
    words = [int.from_bytes(env.image.read(b'__text',pc+i*4,4),'little') for i in range(83)]
    for i,key,addr,old,incr in ((36,'clone',slot,1,1),(69,'thread',thread,thread_refs,-1),
                                (76,'packet',packet,packet_refs,-1)):
        w = words[i]
        require(w&0xffe0fc00==(0xf8200000 if incr==1 else 0xf8600000),'wrong spawn Arc operation')
        def atomic(st,w=w,key=key,addr=addr,old=old,incr=incr):
            agrees(st,getattr(st.regs,f'x{(w>>5)&31}'),addr,'wrong Arc refcount')
            agrees(st,getattr(st.regs,f'x{(w>>16)&31}'),incr%(1<<64),'wrong Arc refcount delta')
            require(not st.globals[key],'duplicate Arc operation')
            if key=='thread':
                require(st.globals['detach'],'thread refcount released before detach')
            if key=='packet':
                require(st.globals['thread'],'packet refcount released before thread')
            st.globals[key] = True
            setattr(st.regs,f'x{w&31}',old)
        env.project.hook(pc+4*i,atomic,length=4)
    def walk(origin):
        pending,ends = [(origin,0)],[]
        while pending:
            st,steps = pending.pop()
            at = st.addr
            if steps and at in (head,RETURN):
                st.globals['trace_tail'] = False
                ends.append(st)
                continue
            require(steps<38,'spawn iteration failed to terminate')
            if at==fmt:
                agrees(st,unsigned(st,unsigned(st,st.regs.x1)),index,'wrong formatted worker number')
                wrbytes(st,st.regs.x8,name_bytes)
                return_call(st)
            elif at==namefn:
                agrees(st,load(st,st.regs.x1,24),name_bytes,'wrong thread name')
                wrbytes(st,st.regs.x8,builder)
                return_call(st)
            elif at==spawn:
                require(st.globals['clone'] and not st.globals['spawn'],'unowned or duplicated spawn')
                agrees(st,st.regs.x1,builder.get_bytes(0,8).reversed,'spawn builder field')
                agrees(st,st.regs.x2,builder.get_bytes(8,8).reversed,'spawn builder field')
                agrees(st,st.regs.x3,builder.get_bytes(40,1).zero_extend(56),'spawn builder field')
                agrees(st,load(st,st.regs.x0,24),builder.get_bytes(16,24),'spawn name descriptor')
                agrees(st,st.regs.x5,pool,'spawn captured wrong pool')
                agrees(st,st.regs.x6,slot,'spawn captured wrong slot')
                agrees(st,st.regs.x4,0,'wrong spawn hook flag')
                put(st,st.regs.x8,c.If(result_ok,thread,c.BVV(0,64)),8)
                put(st,st.regs.x8+8,c.If(result_ok,packet,err),8)
                put(st,st.regs.x8+16,handle,8)
                st.globals['spawn'] = True
                return_call(st)
            elif at in (detach,drop1,drop2,drop_error):
                expected = {detach:handle,drop1:thread,drop2:packet,drop_error:err-1}[at]
                agrees(st,unsigned(st,st.regs.x0),expected,'thread or error destructor target')
                if at==detach:
                    require(not st.globals['detach'],'duplicate detach')
                    st.globals['detach'] = True
                if at in (drop1,drop2):
                    field = 'drop1' if at==drop1 else 'drop2'
                    require(not st.globals[field],'duplicate final Arc release')
                    st.globals[field] = True
                if at==drop_error:
                    st.globals['errdrop'] = True
                return_call(st)
            else:
                require(pc<=at<end or vt[0]<=at<vt[1],f'unknown spawn callback callee {at:#x}')
                nx = env.project.factory.successors(st,extra_stop_points={head})
                require(nx.flat_successors and not nx.unconstrained_successors,'unresolved spawn path')
                pending.extend((u,steps+1) for u in nx.flat_successors)
                continue
            pending.append((st,steps+1))
        agrees(origin,c.Or(*(c.And(*u.solver.constraints) for u in ends)),True,'spawn callback omitted execution')
        return ends
    def finish(st,expected):
        agrees(st,unsigned(st,RESULT),expected,'reported spawned count')
        agrees(st,unsigned(st,cap),0,'spawn callback consumed capture')
        agrees(st,st.regs.sp,STACK,'spawn callback return SP')
        for i,v in enumerate(saved,18):
            agrees(st,getattr(st.regs,f'x{i}'),v,'spawn callback ABI')
        for i,v in enumerate(simd,8):
            agrees(st,getattr(st.regs,f'd{i}'),v,'spawn callback SIMD ABI')
    initial = walk(s)
    require(len(initial)==2,'missing spawn entry case')
    active, = [st for st in initial if st.addr==head]
    empty, = [st for st in initial if st.addr==RETURN]
    agrees(empty,count,0,'nonempty worker table skipped')
    finish(empty,0)
    sp = integer(active,active.regs.sp)
    agrees(active,unsigned(active,sp+8),0,'initial worker prefix')
    agrees(active,active.regs.x24,count*8,'initial worker bound')
    for reg in ('x8','x25'):
        agrees(active,getattr(active.regs,reg),table,'initial spawn cursor')
        setattr(active.regs,reg,table+index*8)
    active.add_constraints(c.ULT(index,count))
    active.regs.x24 = 8*(count-index)
    put(active,sp+8,index,8)
    template = active.copy()
    live = trace_reads(active)
    for st in walk(active):
        require(st.globals['spawn'],'worker iteration skipped spawn')
        for flag in ('detach','thread','packet'):
            agrees(st,result_ok,st.globals[flag],'incorrect success cleanup')
        for flag,refs in (('drop1',thread_refs),('drop2',packet_refs)):
            agrees(st,c.And(result_ok,refs==1),st.globals[flag],'incorrect final Arc release')
        agrees(st,c.And(~result_ok,err[1:0]==1),st.globals['errdrop'],'incorrect spawn error cleanup')
        agrees(st,c.And(result_ok,index+1!=count),st.addr==head,'spawn continued after error or final worker')
        if st.addr==RETURN:
            finish(st,c.If(result_ok,index+1,index))
        else:
            check_backedge(st,template,live,set(),{index.hash():index+1})
