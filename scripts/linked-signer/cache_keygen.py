"""Check Algorithm 21 key bytes, cache initialization and rejected lengths in the linked caller."""
from wots_chains import (KEY,RESULT,RETURN,STACK,agrees,angr,blob,c,integer,load,put,
                         require,return_call,unsigned,wrbytes)


def verify(env,d,hp):
    n = env.n
    pc,end = env.fun(b'17keygen_with_cache'+f'Kj{n:x}_EB4_'.encode(),b'6slhdsa5cache')
    builders = {env.fun(b'15build_xmss_tree'+env.suffix,part)[0]:i
                for i,part in enumerate((b'5cache8sha2_ops',b'5cache9shake_ops'))}
    panic, = [a for name,a in env.image.symbols if name.endswith(b'13assert_failedjjEB4_')]
    par,seeds,sk,pk,nodes = [KEY+0xf00000+j*65536 for j in range(5)]
    s = env.blank(pc)
    family = c.BVS('hash_family',1).zero_extend(63)
    widths = [blob('input_width',8) for _ in range(4)]
    data,root = blob('three_seeds',3*n),blob('generated_root',n)
    size = (2<<hp)-1
    cap = c.BVS('node_capacity',63).zero_extend(1)
    s.add_constraints(c.UGE(cap,size),c.ULE(cap,((1<<63)-1)//n))
    for i,v in enumerate((family,par,seeds,widths[1],sk,widths[2],pk,widths[3],RESULT)):
        setattr(s.regs,f'x{i}',v)
    put(s,par,widths[0],8)
    put(s,par+20,d,4)
    put(s,par+24,hp,4)
    wrbytes(s,seeds,data)
    wrbytes(s,nodes+n*(size-1),root)
    accepted = c.And(*(v==w for v,w in zip(widths,(n,3*n,4*n,2*n))))
    s.globals['built'] = False
    def guard(st,ev):
        at = integer(st,getattr(st.inspect,ev+'_address'))
        length = getattr(st.inspect,ev+'_length')
        if length is None:
            length = getattr(st.inspect,ev+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),STACK)]
        if st.globals['built']:
            spans += [(sk,sk+4*n),(pk,pk+2*n),(RESULT,RESULT+72+n)]
        if ev=='mem_read':
            spans += [(par,par+8),(par+20,par+28),(seeds,seeds+3*n),(nodes+n*(size-1),nodes+n*size)]
        require(any(lo<=at and at+length<=hi for lo,hi in spans),'keygen access escaped caller storage')
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:guard(st,e))
    saved = [getattr(s.regs,f'x{i}') for i in range(18,31)]
    simd = [getattr(s.regs,f'q{i}')[63:0] for i in range(8,16)]
    pending,finished = [(s,0)],[]
    while pending:
        st,steps = pending.pop()
        at = st.addr
        require(steps<36,'unbounded keygen path')
        if at==panic:
            agrees(st,accepted,False,'keygen rejected valid dimensions')
            require(not st.globals['built'],'keygen panicked after tree construction')
            finished.append(st)
        elif at==RETURN:
            require(st.globals['built'],'missing keygen tree')
            agrees(st,accepted,True,'keygen accepted invalid dimensions')
            agrees(st,load(st,sk,4*n),c.Concat(data,root),'generated secret key')
            agrees(st,load(st,pk,2*n),c.Concat(data.get_bytes(2*n,n),root),'generated public key')
            for i,v in enumerate((cap,nodes,size,0,8,0)):
                agrees(st,unsigned(st,RESULT+8*i),v,'generated cache vector')
            agrees(st,load(st,RESULT+48,n),data.get_bytes(2*n,n),'generated cache seed')
            for delta,width,v in ((48,8,0),(56,4,hp),(60,4,d),(64,1,family[7:0])):
                agrees(st,unsigned(st,RESULT+n+delta,width),v,'generated cache parameters')
            agrees(st,st.regs.sp,STACK,'keygen SP')
            for i,v in enumerate(saved,18):
                agrees(st,getattr(st.regs,f'x{i}'),v,'keygen return ABI')
            for i,v in enumerate(simd,8):
                agrees(st,getattr(st.regs,f'q{i}')[63:0],v,'keygen return SIMD ABI')
            finished.append(st)
        elif at in builders:
            require(not st.globals['built'],'duplicate tree build')
            agrees(st,accepted,True,'builder received invalid inputs')
            agrees(st,family,builders[at],'wrong keygen family')
            for i,v in enumerate((hp,d-1,0)):
                agrees(st,getattr(st.regs,f'x{i}'),v,'keygen top-tree address')
            for i,start in ((3,0),(4,2*n)):
                agrees(st,load(st,getattr(st.regs,f'x{i}'),n),data.get_bytes(start,n),'keygen tree seeds')
            for i,v in enumerate((cap,nodes,size)):
                put(st,st.regs.x8+8*i,v,8)
            st.globals['built'] = True
            return_call(st)
            pending.append((st,steps+1))
        else:
            require(pc<=at<end,f'unknown keygen callee {at:#x}')
            nx = env.project.factory.successors(st)
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved keygen successor')
            pending.extend((t,steps+1) for t in nx.flat_successors)
    agrees(s,c.Or(*(c.And(*t.solver.constraints) for t in finished)),True,'keygen partitions omitted inputs')
