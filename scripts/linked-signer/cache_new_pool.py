"""Check the native pool constructor and the decreasing Arc allocation loop."""
from cache_tail_live import check_backedge,trace_reads
from wots_batch import READBUF
from wots_chains import (KEY,RESULT,RETURN,STACK,agrees,angr,blob,c,integer,load,put,
                         require,return_call,unsigned,wrbytes)


def verify(env):
    pc,end = env.fun(b'4pool8new_pool',b'6slhdsa')
    head = pc+43*4
    shim,alloc = [env.fun(name,b'___rustc')[0] for name in (b'___rust_no_alloc_shim_is_unstable_v2',b'___rust_alloc')]
    error, = [p for name,p in env.image.symbols if name.endswith(b'7raw_vec12handle_error')]
    count,index = blob('requested_slots',8),blob('already_constructed',8)
    maximum = ((1<<63)-1)//8
    table,slot = blob('owned_slot_vector',8),KEY+0x2e00000
    s = env.blank(pc)
    s.regs.x0,s.regs.x8 = count,RESULT
    s.add_constraints(table!=0)
    saved = [getattr(s.regs,f'x{i}') for i in range(18,31)]
    simd = [getattr(s.regs,f'd{i}') for i in range(8,16)]
    s.globals['vector'] = s.globals['arc'] = s.globals['pushed'] = False
    def guard(st,ev):
        p = getattr(st.inspect,ev+'_address')
        size = getattr(st.inspect,ev+'_length')
        if size is None:
            size = getattr(st.inspect,ev+'_expr').size()//8
        if not isinstance(p,int) and p.symbolic:
            require(ev=='mem_write' and size==8 and st.globals['arc'] and not st.globals['pushed'],
                    'pool constructor changed an existing slot or read an uninitialized pointer')
            agrees(st,p,table+8*index,'pool slot vector index')
            agrees(st,st.inspect.mem_write_expr,slot,'pool slot pointer')
            st.inspect.mem_write_address = READBUF
            st.globals['pushed'] = True
            return
        at = integer(st,p)
        spans = [(integer(st,st.regs.sp),STACK),(RESULT,RESULT+128)]
        if st.globals['arc']:
            spans.append((slot,slot+256))
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'new pool accessed outside owned storage')
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:guard(st,e))
    def walk(origin):
        pending,ends = [(origin,0)],[]
        while pending:
            st,steps = pending.pop()
            at = st.addr
            if steps and at in (head,RETURN,error):
                st.globals['trace_tail'] = False
                ends.append(st)
                continue
            require(steps<36,'pool constructor escaped its allocation loop')
            if at==shim:
                return_call(st)
            elif at==alloc:
                if st.globals['vector']:
                    require(not st.globals['arc'],'duplicate allocation for a pool slot')
                    agrees(st,st.regs.x0,256,'worker Arc allocation size')
                    agrees(st,st.regs.x1,128,'worker Arc alignment')
                    st.globals['arc'] = True
                    return_call(st,slot)
                else:
                    agrees(st,st.regs.x0,8*count,'worker vector allocation size')
                    agrees(st,st.regs.x1,8,'worker vector allocation alignment')
                    st.globals['vector'] = True
                    return_call(st,table)
                pending.append((st,steps+1))
                continue
            else:
                require(pc<=at<end,'unknown pool constructor call')
                nx = env.project.factory.successors(st,extra_stop_points={head,error})
                require(nx.flat_successors and not nx.unconstrained_successors,'unresolved pool constructor path')
                pending.extend((u,steps+1) for u in nx.flat_successors)
                continue
            pending.append((st,steps+1))
        agrees(origin,c.Or(*(c.And(*u.solver.constraints) for u in ends)),True,'pool constructor omitted input')
        return ends
    def finish(st,p):
        for i,v in enumerate((count,p,count)):
            agrees(st,unsigned(st,RESULT+8*i),v,'worker vector descriptor')
        for off,width,v in ((40,1,2),(48,8,0),(56,1,0),(64,32,0),(96,1,0),(104,16,0),(120,2,0)):
            agrees(st,unsigned(st,RESULT+off,width),v,'pool initialization fields')
        agrees(st,st.regs.sp,STACK,'pool constructor SP')
        for i,v in enumerate(saved,18):
            agrees(st,getattr(st.regs,f'x{i}'),v,'pool constructor ABI')
        for i,v in enumerate(simd,8):
            agrees(st,getattr(st.regs,f'd{i}'),v,'pool constructor SIMD ABI')
    entry = walk(s)
    oversized,empty,initial = [next(st for st in entry if st.addr==at) for at in (error,RETURN,head)]
    require(len(entry)==3,'unexpected pool constructor partition')
    agrees(oversized,c.UGT(count,maximum),True,'representable slot count failed')
    agrees(empty,count,0,'nonempty pool returned without slots')
    finish(empty,8)
    agrees(initial,c.And(count!=0,c.ULE(count,maximum)),True,'invalid pool allocation')
    sp = integer(initial,initial.regs.sp)
    agrees(initial,unsigned(initial,sp+32),0,'initial pool vector length')
    agrees(initial,initial.regs.x20,count,'initial pool worker count')
    initial.add_constraints(c.ULT(index,count))
    put(initial,sp+32,index,8)
    initial.regs.x20 = count-index
    template = initial.copy()
    live = trace_reads(initial)
    ends = walk(initial)
    require(len(ends)==2,'pool slot did not reach return or loop')
    for st in ends:
        require(st.globals['pushed'],'worker Arc was not installed')
        for off,width,v in ((0,8,1),(8,8,1),(128,4,0)):
            agrees(st,unsigned(st,slot+off,width),v,'new worker Arc fields')
        agrees(st,index+1==count,st.addr==RETURN,'worker allocation loop endpoint')
        if st.addr==RETURN:
            finish(st,table)
        else:
            check_backedge(st,template,live,set(),{index.hash():index+1})
