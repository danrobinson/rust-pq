"""Check the linked descending counting sorts used by SHA-2 WOTS signing and recovery."""
from wots_chains import KEY,RESULT,RETURN,STACK,c,angr,put,load,agrees,integer,require


def verify(env,recover,*,stack=STACK,src=KEY):
    n = env.n
    stem = b'15sort_descending' if recover else f'15wots_sign_fusedKj{n:x}_EB6_'.encode()
    pc,_ = env.fun(stem,b'8arm_wide')
    sp = stack-(176 if recover else 112+(944 if n==16 else 976))
    hist = sp+(0 if recover else 192 if n==16 else 224)
    cursor = hist+16
    out = RESULT if recover else cursor+128
    count,prefix,scatter,exit_at = (13,21,88,100) if recover else (18,26,88,100)
    length = c.BVS('chain_count',7).zero_extend(57) if recover else c.BVV(2*n+3,64)
    initial = [c.BVS('bucket_count',7).zero_extend(57) for _ in range(16)]
    for phase in ('entry','count','prefix','scatter'):
        for digit in (range(16) if phase in ('count','scatter') else [None]):
            index = c.BVS('input_index',7).zero_extend(57)
            remain = 4*(length-index)
            start = {'entry':0,'count':count,'prefix':prefix,'scatter':scatter}[phase]
            stops = {'entry':(count,), 'count':(count,prefix),'prefix':(scatter,),'scatter':(scatter,exit_at)}[phase]
            s = env.blank(pc+4*start)
            s.add_constraints(c.UGE(length,1),c.ULE(length,67),c.ULT(index,length))
            def setx(j,v):
                setattr(s.regs,f'x{j}',v)
            def check(st,j,v):
                agrees(st,getattr(st.regs,f'x{j}'),v,'SHA-2 order register x'+str(j))
            counts = [v[7:0] for v in initial]
            s.regs.sp = stack if phase=='entry' else sp
            saved = {j:getattr(s.regs,f'x{j}') for j in (20,19,29,30)}
            if recover and phase!='entry':
                for j,off in ((20,144),(19,152),(29,160),(30,168)):
                    put(s,sp+off,saved[j],8)
            args = ((0,src),(1,length),(2,out)) if recover else ((3,src),(4,length))
            for j,v in args:
                setx(j,v)
            if not recover and phase!='entry':
                put(s,hist-32,length,8)
            if phase in ('count','prefix'):
                for j,v in enumerate(counts):
                    put(s,hist+j,v,1)
                    if phase=='count':
                        s.add_constraints(c.ULT(v,67))
            if phase!='entry':
                setx(10 if recover else 9,4*length)
            if phase=='count':
                for j,v in (((9,hist),(11,remain),(12,src+4*index)) if recover else
                            ((8,hist),(10,remain),(11,src+4*index))):
                    setx(j,v)
            if phase=='scatter':
                for j,v in enumerate(initial):
                    put(s,cursor+8*j,v,8)
                    s.add_constraints(c.ULT(v,67))
                for j,v in (((10,remain),(13,index),(14,cursor)) if recover else
                            ((9,remain),(10,index),(11,cursor),(12,out))):
                    setx(j,v)
            seal = {j:getattr(s.regs,f'x{j}') for j in ((0,1,2) if recover else (1,2,3))}
            if not recover and phase!='entry':
                seal.update({j:getattr(s.regs,f'x{j}') for j in (18,23,29,30)})
                if phase=='scatter':
                    s.regs.x15 = length
                    s.regs.q0 = 0
            simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(10,16)]
            totals = [getattr(s.regs,r) for r in ('x12','x11')]
            def access(st,ev):
                addr = getattr(st.inspect,ev+'_address')
                k = getattr(st.inspect,ev+'_length')
                if isinstance(addr,int) or addr.concrete:
                    p = integer(st,addr)
                    require(sp<=p and p+k<=stack,'descending sort frame extent')
                    if not recover and phase=='prefix' and ev=='mem_write':
                        require(cursor<=p and p+k<=out+67,'signing sort overwrote preserved frame')
                    if phase=='count' and ev=='mem_write':
                        require(p==hist+digit and k==1,'unexpected histogram write')
                    if phase=='scatter' and ev=='mem_write':
                        require(p==cursor+digit*8 and k==8,'unexpected rank cursor write')
                    return
                if ev=='mem_read':
                    require(k==4 and phase in ('count','scatter'),'unexpected symbolic sort read')
                    agrees(st,addr,src+4*index,'wrong order input address')
                    st.memory.store(src,c.BVV(digit,32),endness='Iend_LE',inspect=False)
                    st.inspect.mem_read_address = src
                    st.globals['reads'] = st.globals.get('reads',0)+1
                else:
                    require(phase=='scatter' and k==1,'unexpected indexed order store')
                    agrees(st,addr,out+initial[digit],'wrong descending sort rank')
                    agrees(st,st.inspect.mem_write_expr,index[7:0],'wrong sorted chain ID')
                    st.inspect.mem_write_address = 0x900000
                    st.globals['writes'] = st.globals.get('writes',0)+1
            for ev in ('mem_read','mem_write'):
                s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:access(st,e))
            domain = tuple(s.solver.constraints)
            todo,done = [(s,0)],[]
            while todo:
                t,steps = todo.pop()
                at = (t.addr-pc)//4
                require(steps<110,'descending sort phase bound')
                if steps and at in stops:
                    done.append(t)
                    break_loop = at!=start
                    agrees(t,t.regs.sp,sp,'descending sort frame')
                    if recover:
                        for j,off in ((20,144),(19,152),(29,160),(30,168)):
                            agrees(t,t.memory.load(sp+off,8,endness='Iend_LE',inspect=False),saved[j],
                                   'descending sort saved register spill')
                    if not recover:
                        for j,v in enumerate(simd,10):
                            agrees(t,getattr(t.regs,f'q{j}')[63:0],v,'signing sort preserved SIMD')
                    for j,v in seal.items():
                        check(t,j,v)
                    if phase in ('entry','count'):
                        vs = [0]*16 if phase=='entry' else [v+int(j==digit and (not recover or digit!=0))
                                                             for j,v in enumerate(counts)]
                        for j,v in enumerate(vs):
                            agrees(t,t.memory.load(hist+j,1,inspect=False),v,'incorrect descending sort histogram')
                        if phase=='count':
                            agrees(t,(length-index)==1,break_loop,'histogram exit')
                        check(t,9 if recover else 8,hist)
                        check(t,12 if recover else 11,src+(0 if phase=='entry' else (index+1)*4))
                        check(t,11 if recover else 10,4*length if phase=='entry' else remain-4)
                        check(t,10 if recover else 9,4*length)
                    else:
                        if phase=='prefix':
                            ranks = [sum(initial[j+1:]) if not recover or j else 0 for j in range(16)]
                            if recover:
                                agrees(t,t.regs.x12+t.regs.x11,sum(initial[1:]),'positive chain count')
                            idx,rem = 0,4*length
                        else:
                            ranks = [v+int(j==digit and (not recover or digit!=0)) for j,v in enumerate(initial)]
                            idx,rem = index+1,remain-4
                            agrees(t,(length-index)==1,break_loop,'scatter exit')
                            require(t.globals.get('writes',0)==int(not recover or digit!=0),'missing order store')
                            if recover:
                                agrees(t,t.regs.x12+t.regs.x11,sum(totals),'scatter lost positive chain count')
                        for j,v in enumerate(ranks):
                            agrees(t,t.memory.load(cursor+j*8,8,endness='Iend_LE',inspect=False),v,
                                   'incorrect descending order cursor')
                        check(t,13 if recover else 10,idx)
                        check(t,10 if recover else 9,rem)
                        check(t,14 if recover else 11,cursor)
                        if not recover:
                            check(t,12,out)
                            check(t,15,length)
                            agrees(t,t.regs.q0,0,'signing order lost zero vector')
                    if phase in ('count','scatter'):
                        require(t.globals.get('reads')==1,'missing sort digit')
                    continue
                nx = env.project.factory.successors(t,num_inst=1)
                require(nx.flat_successors and not nx.unconstrained_successors,'unresolved descending sort branch')
                todo.extend((kid,steps+1) for kid in nx.flat_successors)
            full = c.Solver()
            full.add(domain)
            require(done and not full.satisfiable(extra_constraints=[~c.Or(*(c.And(*t.solver.constraints) for t in done))]),
                    'restricted descending sort input')

    if recover:
        t = env.blank(pc+4*exit_at)
        t.regs.sp = sp
        saved = {}
        for j,off in ((20,144),(19,152),(29,160),(30,168)):
            saved[j] = RETURN if j==30 else c.BVS('saved_sort_register',64)
            put(t,sp+off,saved[j],8)
        total = t.regs.x12+t.regs.x11
        for _ in range(6):
            if t.addr==RETURN:
                break
            require(pc+4*exit_at<=t.addr<=pc+4*(exit_at+4),'unexpected descending sort epilogue')
            nx = env.project.factory.successors(t,num_inst=1)
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'unresolved sort return')
            t, = nx.flat_successors
        require(t.addr==RETURN and not t.solver.constraints,'restricted descending sort return')
        agrees(t,t.regs.x0,total,'returned positive chain count')
        agrees(t,t.regs.sp,stack,'descending sort returned stack')
        for j,v in saved.items():
            agrees(t,getattr(t.regs,f'x{j}'),v,'descending sort result ABI')
