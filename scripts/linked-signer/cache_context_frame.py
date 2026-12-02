"""Check the owned SHA-2 short-message transcript handed to PRF_msg and H_msg."""
from wots_chains import KEY,RESULT,agrees,angr,blob,c,integer,load,require,return_call


def verify(env,memcpy):
    ctx,msg,dst = [KEY+0x2f0000+j*65536 for j in range(3)]
    cn = c.BVS('context_bytes',8).zero_extend(56)
    mn = c.BVS('short_message_bytes',10).zero_extend(54)
    s = env.blank(env.fun(b'5cache17with_pure_context',b'6slhdsa')[0])
    for j,v in enumerate((msg,mn,ctx,cn)):
        setattr(s.regs,f'x{j}',v)
    s.regs.x8 = RESULT
    replay(env,s,memcpy,dst)


def replay(env,s,memcpy,dst):
    """Use the actual caller's frame and prove the origin of any selected output byte."""
    pc,end = env.fun(b'5cache17with_pure_context',b'6slhdsa')
    alloc, = [a for n,a in env.image.symbols if n.endswith(b'___rust_alloc')]
    shim, = [a for n,a in env.image.symbols if n.endswith(b'___rust_no_alloc_shim_is_unstable_v2')]
    require(s.addr==pc,'wrong context framing entry')
    msg,mn,ctx,cn = s.regs.x0,s.regs.x1,s.regs.x2,s.regs.x3
    msg,ctx = integer(s,msg),integer(s,ctx)
    result,stack,resume = [integer(s,v) for v in (s.regs.x8,s.regs.sp,s.regs.lr)]
    agrees(s,c.And(c.ULE(cn,255),c.ULT(mn,1024)),True,'short framing lengths')
    size = 2+cn+mn
    # Origin is either a literal (tag 1) or a physical input byte address (tag 0).
    # The sentinel (tag 2) makes missing writes observable, including for zero bytes.
    probe = blob('framed_byte_offset',8)
    def origin(tag,value):
        return c.Concat(c.BVV(tag,2),value)
    s.globals['frame_origin'] = origin(2,c.BVV(0,64))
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
            st.globals['frame_origin'] = c.If(probe==p-dst,origin(1,st.inspect.mem_write_expr.zero_extend(56)),
                                              st.globals['frame_origin'])
            st.globals['events'] += (p-dst,)
            return
        ranges = ((integer(st,st.regs.sp),stack),(result,result+24))
        require(any(a<=p and p+k<=b for a,b in ranges),'short framing touched bytes outside its frame')
    guards = [(ev,s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda t,e=ev:access(t,e)))
              for ev in ('mem_read','mem_write')]
    initial = tuple(s.solver.constraints)
    todo,ends = [(s,0)],[]
    while todo:
        t,i = todo.pop()
        events = t.globals['events']
        if t.addr==resume:
            require(events[:4]==('shim','alloc',0,1),'invalid framed prefix')
            agrees(t,cn!=0,'ctx' in events,'omitted context copy')
            agrees(t,mn!=0,'msg' in events,'omitted message copy')
            for j,v in enumerate((size,dst,size)):
                agrees(t,load(t,result+8*j,8).reversed,v,'short framed descriptor')
            agrees(t,t.regs.sp,stack,'short frame return stack')
            for j,v in enumerate(saved,18):
                agrees(t,getattr(t.regs,f'x{j}'),v,'short frame return register')
            expected = c.If(probe==0,origin(1,c.BVV(0,64)),
                       c.If(probe==1,origin(1,cn),
                       c.If(c.ULT(probe,2+cn),origin(0,ctx+probe-2),origin(0,msg+probe-2-cn))))
            actual = t.globals['frame_origin']
            agrees(t,c.Or(c.UGE(probe,size),actual==expected),True,'incorrect framed byte origin')
            for ev,bp in guards:
                t.inspect.remove_breakpoint(ev,bp=bp)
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
            offset = t.regs.x0-dst
            inside = c.And(c.UGE(probe,offset),c.ULT(probe-offset,t.regs.x2))
            t.globals['frame_origin'] = c.If(inside,origin(0,t.regs.x1+probe-offset),t.globals['frame_origin'])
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
    domain = c.Solver()
    domain.add(initial)
    require(not domain.satisfiable(extra_constraints=[~c.Or(*(c.And(*t.solver.constraints) for t in ends))]),
            'restricted short framing inputs')
    return ends
