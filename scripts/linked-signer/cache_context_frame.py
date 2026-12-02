"""Check the owned SHA-2 short-message transcript handed to PRF_msg and H_msg."""
from wots_chains import KEY,RESULT,STACK,RETURN,agrees,angr,blob,c,integer,load,require,return_call


def verify(env,memcpy):
    pc,end = env.fun(b'5cache17with_pure_context',b'6slhdsa')
    alloc, = [a for n,a in env.image.symbols if n.endswith(b'___rust_alloc')]
    shim, = [a for n,a in env.image.symbols if n.endswith(b'___rust_no_alloc_shim_is_unstable_v2')]
    ctx,msg,dst = [KEY+0x2f0000+j*65536 for j in range(3)]
    cn = c.BVS('context_bytes',8).zero_extend(56)
    mn = c.BVS('short_message_bytes',10).zero_extend(54)
    size = 2+cn+mn
    s = env.blank(pc)
    for j,v in enumerate((msg,mn,ctx,cn)):
        setattr(s.regs,f'x{j}',v)
    s.regs.x8 = RESULT
    s.globals['events'] = ()
    saved = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    def access(st,ev):
        p = integer(st,getattr(st.inspect,ev+'_address'))
        k = getattr(st.inspect,ev+'_length')
        if k is None:
            k = getattr(st.inspect,ev+'_expr').size()//8
        if ev=='mem_write' and dst<=p<dst+2:
            require(k==1 and 'alloc' in st.globals['events'],'domain write outside owned byte allocation')
            agrees(st,st.inspect.mem_write_expr,cn[7:0] if p==dst+1 else 0,'wrong pure-domain byte')
            st.globals['events'] += (p-dst,)
            return
        ranges = ((integer(st,st.regs.sp),STACK),(RESULT,RESULT+24))
        require(any(a<=p and p+k<=b for a,b in ranges),'short framing touched bytes outside its frame')
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda t,e=ev:access(t,e))
    todo,ends = [(s,0)],[]
    while todo:
        t,i = todo.pop()
        events = t.globals['events']
        if t.addr==RETURN:
            require(events[:4]==('shim','alloc',0,1),'invalid framed prefix')
            agrees(t,cn!=0,'ctx' in events,'omitted context copy')
            agrees(t,mn!=0,'msg' in events,'omitted message copy')
            for j,v in enumerate((size,dst,size)):
                agrees(t,load(t,RESULT+8*j,8).reversed,v,'short framed descriptor')
            agrees(t,t.regs.sp,STACK,'short frame return stack')
            for j,v in enumerate(saved,18):
                agrees(t,getattr(t.regs,f'x{j}'),v,'short frame return register')
            ends.append(t)
            continue
        ret = None
        if t.addr==shim:
            require(not events,'unexpected allocation shim')
            event = 'shim'
        elif t.addr==alloc:
            require(events==('shim',),'duplicate frame allocation')
            agrees(t,t.regs.x0,size,'pure signing frame size')
            agrees(t,t.regs.x1,1,'pure signing frame alignment')
            event,ret = 'alloc',dst
        elif t.addr==memcpy:
            require(events[:4]==('shim','alloc',0,1),'copy before domain initialization')
            src = integer(t,t.regs.x1)
            require(src in (ctx,msg),'unknown pure signing copy source')
            event = 'ctx' if src==ctx else 'msg'
            require(event not in events and 'msg' not in events,'wrong pure signing copy order')
            agrees(t,t.regs.x0,dst+2 if src==ctx else dst+2+cn,'pure signing copy destination')
            agrees(t,t.regs.x2,cn if src==ctx else mn,'pure signing copy length')
            ret = t.regs.x0
        else:
            require(i<160 and pc<=t.addr<end,'unexpected framing branch or allocation')
            nx = env.project.factory.successors(t)
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved framing branch')
            todo.extend((kid,i+1) for kid in nx.flat_successors)
            continue
        t.globals['events'] += (event,)
        return_call(t,ret)
        todo.append((t,i+1))
    require(not c.Solver().satisfiable(extra_constraints=[~c.Or(*(c.And(*t.solver.constraints) for t in ends))]),
            'restricted short framing inputs')
