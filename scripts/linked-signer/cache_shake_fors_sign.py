"""Verify the serial SHAKE FORS signer in the cached-signing executable."""
from reject import branch
from wots_chains import (KEY,STACK,RESULT,RETURN,agrees,angr,blob,c,integer,load,matrix,padded,
                         put,require,return_call,unsigned,wrbytes)


def verify(env,a,k,zero):
    n = env.n
    def fn(stem):
        return env.fun(b'4simd'+stem+f'Kj{n:x}_EB8_'.encode(),b'5cache9shake_ops')
    begin,end = fn(b'9fors_sign')
    node = fn(b'10fors_nodes')[0]
    allowed = [(begin,end),fn(b'6header')]
    for pc in range(begin,end,4):
        word = int.from_bytes(env.image.read(b'__text',pc,4),'little')
        if word>>26==37:
            target = branch(pc,word)
            for name,addr in env.image.symbols:
                if addr==target and b'7try_map' in name:
                    allowed.append(env.fun(name,b''))
    shim,alloc = [env.fun(stem,b'___rustc')[0] for stem in (b'___rust_no_alloc_shim_is_unstable_v2',b'___rust_alloc_zeroed')]
    par,ids,sk,pk,ad,out = [KEY+0x870000+j*65536 for j in range(6)]
    s = env.blank(begin)
    for j,v in enumerate((par,ids,k,sk,pk,ad)):
        setattr(s.regs,f'x{j}',v)
    s.regs.x8 = RESULT
    native,secret,seed = blob('fors_address',32),blob('secret_seed',n),blob('public_seed',n)
    raw = [(j<<a)+blob('selection',4) for j in range(k)]
    put(s,par+28,a,4)
    for j,v in enumerate(raw):
        put(s,ids+j*4,v-(j<<a),4)
    for p,v in ((ad,native),(sk,secret),(pk,seed)):
        wrbytes(s,p,v)
    tree,layer,kp = [native.get_bytes(o,l).reversed for o,l in ((0,8),(8,4),(16,4))]
    args = [v.reversed for v in [*secret.chop(64),*seed.chop(64)]] if n==16 else [sk,pk]
    abi = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    length = k*(a+1)*n
    allocated = False
    def guard(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),STACK),(RESULT,RESULT+24)]
        if allocated:
            spans.append((out,out+length))
        if event=='mem_read':
            cp,cs = env.const
            spans += [(cp,cp+cs),(par+28,par+32),(ids,ids+4*k),(sk,sk+n),(pk,pk+n),(ad,ad+32)]
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'serial FORS memory extent')
    for event in ('mem_read','mem_write'):
        s.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:guard(st,e))
    first,level,expected = 0,-1,{}
    for _ in range(4000):
        pc = s.addr
        x = [getattr(s.regs,f'x{j}') for j in range(9)]
        if pc==RETURN:
            require(allocated and first>=k and level==-1 and len(expected)==length//n,'incomplete serial FORS signature')
            for j,v in enumerate((length,out,length)):
                agrees(s,unsigned(s,RESULT+j*8),v,'serial FORS result descriptor')
            for i in range(length//n):
                agrees(s,load(s,out+i*n,n),expected[i],'serial FORS returned node')
            agrees(s,s.regs.sp,STACK,'serial FORS SP')
            for j,v in enumerate(abi,18):
                agrees(s,getattr(s.regs,f'x{j}'),v,'serial FORS ABI')
            for j,v in enumerate(simd,8):
                agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'serial FORS SIMD ABI')
            return
        if pc==shim:
            return_call(s)
        elif pc==alloc:
            require(not allocated,'duplicate serial FORS buffer')
            agrees(s,x[0],length,'serial FORS allocation size')
            agrees(s,x[1],1,'serial FORS allocation alignment')
            allocated = True
            wrbytes(s,out,c.BVV(0,8*length))
            return_call(s,out)
        elif pc in (env.permute,node):
            require(allocated and first<k,'misplaced serial FORS calculation')
            indices = [raw[min(first+j,k-1)] for j in range(8)]
            if pc==env.permute:
                require(level==-1,'extra serial FORS secret')
                rows = [padded(c.Concat(seed,layer,c.BVV(0,32),tree,c.BVV(6,32),kp,c.BVV(0,32),idx,secret)) for idx in indices]
                agrees(s,load(s,x[0],1600),matrix(rows),'serial FORS secret input')
                states = [blob('permuted_fors_secret',200) for j in range(8)]
                wrbytes(s,x[0],matrix(states))
                values = [v.get_bytes(0,n) for v in states]
            else:
                require(0<=level<a,'extra serial FORS sibling')
                for j,v in enumerate(args,1):
                    agrees(s,x[j],v,'serial FORS node seed')
                j = len(args)+1
                agrees(s,load(s,x[j],28),native.get_bytes(0,28),'serial FORS node address')
                for lane,v in enumerate(indices):
                    agrees(s,unsigned(s,x[j+1]+4*lane,4),c.LShR(v,level)^1,'serial FORS sibling index')
                agrees(s,x[j+2],level,'serial FORS sibling level')
                values = [blob('fors_sibling',n) for i in range(8)]
                wrbytes(s,x[0],c.Concat(*values))
            for i in range(min(8,k-first)):
                expected[(first+i)*(a+1)+level+1] = values[i]
            level += 1
            if level==a:
                level = -1
                first += 8
            return_call(s)
        elif pc==zero:
            size = integer(s,x[1])
            require(0<size<=1600,'unexpected serial FORS bzero')
            wrbytes(s,x[0],c.BVV(0,8*size))
            return_call(s)
        elif pc in env.stubs:
            env.library(s)
        else:
            require(any(lo<=pc<hi for lo,hi in allowed),f'unknown serial FORS callee {pc:#x}')
            nx = env.project.factory.successors(s)
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'unresolved serial FORS path')
            s = nx.flat_successors[0]
    raise ValueError('serial FORS signer failed to return')
