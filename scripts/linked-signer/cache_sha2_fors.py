"""Check the cached Arm SHA-2 FORS recovery schedule and its exact SHA inputs."""
from wots_chains import (KEY, STACK, RESULT, RETURN, agrees, b32, blob, c, integer,
                         load, put, require, return_call, wrbytes, angr)
from cell_drop import prove


def verify(env,imports,hp,count):
    image,n = env.image,env.n
    suffix = f'Kj{n:x}_EB6_'.encode()
    body = env.fun(b'4fors3arm11pk_from_sig'+suffix,b'6slhdsa')
    leaves = env.fun(b'18fors_verify_leaves'+suffix,b'8arm_wide')[0]
    slow = env.fun(b'4hash10thash_pair'+f'Kj{n:x}_EB4_'.encode(),b'6slhdsa')[0]
    if n==16:
        path = env.fun(b'18fors_path_level_16',b'8arm_wide')[0]
        multi = env.fun(b'16compress_multi_1',b'8arm_wide')[0]
        packs = {}
    else:
        path = None
        multi = env.fun(b'16compress_multi_1'+suffix,b'6paired')[0]
        packs = {env.fun(stem+suffix,b'6paired')[0]:lanes for stem,lanes in
                 ((b'16compress_parents',2),(b'25compress_parents_4_active',4))}
    par,sig,md,seed,addr,scratch = [KEY+0x100000+i*65536 for i in range(6)]
    size,mdsize = count*(hp+1)*n,(count*hp+7)//8
    s = env.blank(body[0])
    for j,v in enumerate((par,sig,size,md,mdsize,seed,addr)):
        setattr(s.regs,f'x{j}',v)
    s.regs.x8 = RESULT
    put(s,par+28,hp,4)
    put(s,par+32,count,4)
    digest = blob('fors_digest',mdsize)
    wrbytes(s,md,digest)
    indices = [c.ZeroExt(32-hp,digest[digest.size()-hp*j-1:digest.size()-hp*(j+1)])+(j<<hp)
               for j in range(count)]
    tree,layer,kp = blob('tree',8),blob('layer',4),blob('keypair',4)
    native = c.Concat(b32(0),b32(0),kp,b32(3),layer,tree)
    put(s,addr,native,28)
    # Rust copies this by-value Adrs including its four padding bytes.
    block = [[blob('fors_node',n) for _ in range(hp+1)] for _ in range(count)]
    for j,nodes in enumerate(block):
        wrbytes(s,sig+j*(hp+1)*n,c.Concat(*nodes))
    values = [[blob('fors_hash_output',n) for _ in range(count)] for _ in range(hp+1)]
    root = blob('fors_root',n)
    expected = [(leaves,0,0)]
    for h in range(hp):
        if n==16:
            expected.append((path,h,0))
            continue
        at = 0
        while at<count:
            take = 4 if count-at>=4 else 2 if count-at>=2 else 1
            pc = next((p for p,k in packs.items() if k==take),slow)
            expected.append((pc,h,at))
            at += take
    expected.append((multi,hp,0))
    expected.append((RETURN,hp,0))
    regs = [getattr(s.regs,f'x{i}') for i in range(18,31)]
    vec = [getattr(s.regs,f'q{i}')[63:0] for i in range(8,16)]
    const,extent = env.const
    def access(st,ev):
        pointer = getattr(st.inspect,ev+'_address')
        length = getattr(st.inspect,ev+'_length')
        if length is None:
            length = getattr(st.inspect,ev+'_expr').size()//8
        ranges = [(integer(st,st.regs.sp),STACK),(RESULT,RESULT+n)]
        if ev=='mem_read':
            ranges.extend(((par+28,par+36),(sig,sig+size),(md,md+mdsize),(addr,addr+32),(const,const+extent)))
        ptrs = [integer(st,pointer)] if isinstance(pointer,int) or pointer.concrete else st.solver.eval_upto(pointer,3)
        require(ptrs and len(ptrs)<=2 and (len(ptrs)==1 or ev=='mem_read'),'unresolved FORS address')
        for p in ptrs:
            require(any(a<=p and p+length<=b for a,b in ranges),f'SHA-2 FORS memory extent {p:x} at {st.addr:x}')
        if len(ptrs)==2:
            a,b = ptrs
            data = c.If(pointer==a,st.memory.load(a,length,endness='Iend_BE',inspect=False),
                        st.memory.load(b,length,endness='Iend_BE',inspect=False))
            st.memory.store(scratch,data,endness='Iend_BE',inspect=False)
            st.inspect.mem_read_address = scratch
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:access(st,e))
    for target,h,at in expected:
        todo,done = [s],[]
        before = tuple(s.solver.constraints)
        for _ in range(6000):
            if not todo:
                break
            s = todo.pop()
            pc = s.addr
            x = [getattr(s.regs,f'x{i}') for i in range(9)]
            def tmp(v,k):
                p = integer(s,v)
                require(integer(s,s.regs.sp)<=p and p+k<=STACK,'invalid SHA-2 FORS temporary')
                return p
            if pc==RETURN:
                require(pc==target,'early SHA-2 FORS return')
                agrees(s,load(s,RESULT,n),root,'SHA-2 FORS returned root')
                agrees(s,s.regs.sp,STACK,'SHA-2 FORS stack')
                for j,v in enumerate(regs,18):
                    agrees(s,getattr(s.regs,f'x{j}'),v,'FORS saved register')
                for j,v in enumerate(vec,8):
                    agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'FORS saved SIMD')
                done.append(s)
                continue
            if pc in (leaves,path):
                require(pc==target,'unexpected SHA-256 FORS step')
                prove(s,c.And(x[0]==seed+(96 if n==32 else 64),x[2]==sig,x[3]==size,x[5]==count,x[7]==count),
                      'FORS verification slice and seed')
                agrees(s,load(s,tmp(x[1],28),28).reversed,native,'FORS tree address')
                agrees(s,load(s,s.regs.sp,8).reversed,hp,'FORS signature stride')
                ix,vals = tmp(x[4],4*count),tmp(x[6],n*count)
                for j,idx in enumerate(indices):
                    agrees(s,load(s,ix+4*j,4).reversed,c.LShR(idx,h),'FORS global leaf or parent selection')
                if pc==path:
                    agrees(s,load(s,s.regs.sp+8,8).reversed,h,'FORS path height')
                    agrees(s,load(s,vals,n*count),c.Concat(*values[h]),'FORS children passed to path level')
                    for j,idx in enumerate(indices):
                        put(s,ix+4*j,c.LShR(idx,h+1),4)
                wrbytes(s,vals,c.Concat(*values[h+int(pc==path)]))
            elif pc in packs or pc==slow:
                require(pc==target,'unexpected SHA-512 FORS parent group')
                take = packs.get(pc,1)
                for j in range(at,at+take):
                    idx = c.LShR(indices[j],h+1)
                    odd = indices[j][h:h]==1
                    sibling = block[j][h+1]
                    sides = c.If(odd,c.Concat(sibling,values[h][j]),c.Concat(values[h][j],sibling))
                    agrees(s,x[0],seed,'SHA-512 FORS parent seed')
                    if pc==slow:
                        ad = c.Concat(idx,b32(h+1),kp,b32(3),layer,tree)
                        agrees(s,load(s,tmp(x[1],28),28).reversed,ad,'SHA-2 FORS scalar parent address')
                        agrees(s,c.Concat(load(s,tmp(x[2],n),n),load(s,tmp(x[3],n),n)),sides,'FORS scalar child order')
                        wrbytes(s,tmp(x[8],n),values[h+1][j])
                    else:
                        header = c.Concat(layer[7:0],tree,c.BVV(3,8),kp,b32(h+1),idx)
                        data = c.Concat(header,sides)
                        pad = bytes([128])+bytes(128-3-data.size()//8)+((128+data.size()//8)*8).to_bytes(2,'big')
                        agrees(s,load(s,tmp(x[1],take*128)+128*(j-at),128),c.Concat(data,c.BVV(pad)),
                               'FORS SHA-512 packed parent block')
                        agrees(s,x[3],take,'FORS parent output count')
                        wrbytes(s,tmp(x[2],take*n)+n*(j-at),values[h+1][j])
            elif pc==multi:
                require(pc==target,'early SHA-2 FORS roots compression')
                blk = 64 if n==16 else 128
                data = c.Concat(layer[7:0],tree,c.BVV(4,8),kp,c.BVV(0,64),*values[hp])
                size_bytes = data.size()//8
                total = ((size_bytes+1+blk//8+blk-1)//blk)*blk
                pad = bytes([128])+bytes(total-3-size_bytes)+((blk+size_bytes)*8).to_bytes(2,'big')
                agrees(s,x[0],seed+(64 if n==16 else 0),'FORS root compression state')
                agrees(s,x[2],total,'FORS root compression extent')
                agrees(s,load(s,tmp(x[1],total),total),c.Concat(data,c.BVV(pad)),'SHA-2 FORS root blocks')
                p = integer(s,x[8])
                if p!=RESULT or n!=16:
                    tmp(x[8],n+int(n!=16))
                wrbytes(s,p,root if n==16 else c.Concat(c.BVV(1,8),root))
            elif imports.get(pc)=='_bzero':
                p,k = integer(s,x[0]),integer(s,x[1])
                wrbytes(s,tmp(x[0],k),c.BVV(0,8*k))
            elif pc in env.stubs:
                env.library(s)
                todo.append(s)
                continue
            else:
                require(body[0]<=pc<body[1],f'unexpected SHA-2 FORS callee {pc:x}')
                nx = env.project.factory.successors(s)
                require(nx.flat_successors and not nx.unconstrained_successors,'unresolved SHA-2 FORS branch')
                todo.extend(nx.flat_successors)
                continue
            return_call(s)
            (done if pc==target else todo).append(s)
        require(not todo and done and len({st.addr for st in done})==1,'incomplete SHA-2 FORS stage')
        domain = c.Solver()
        domain.add(before)
        require(not domain.satisfiable(extra_constraints=[~c.Or(*(c.And(*st.solver.constraints) for st in done))]),
                'restricted SHA-2 FORS input domain')
        s = done[0]
        if len(done)>1:
            s,_,_ = s.merge(*done[1:])
