"""Check packed SHAKE FORS secrets, sibling selection and the recursive forest node."""
from reject import branch
from wots_chains import (KEY,STACK,RESULT,RETURN,agrees,angr,blob,c,integer,load,matrix,padded,
                         put,require,return_call,wrbytes)


def check(env,zero,a,k,mode,first=0):
    n = env.n
    group = mode.startswith('group')
    active = min(8,k-first)
    def body(stem):
        return env.fun(f'4simd{stem}Kj{n:x}_EB8_'.encode(),b'5cache9shake_ops')
    funcs = {tag:body(stem) for tag,stem in [('group_secret','18fors_group_secrets'),('group_level','16fors_group_level'),
             ('node','10fors_nodes'),('secret','12fors_secrets'),('short','5short'),('pair','4pair'),('header','6header')]}
    begin,end = funcs[mode]
    allowed = [(begin,end),funcs['header']]
    for pc in range(begin,end,4):
        word = int.from_bytes(env.image.read(b'__text',pc,4),'little')
        if word>>26==37:
            at = branch(pc,word)
            for name,addr in env.image.symbols:
                if addr==at and b'7try_map' in name:
                    allowed.append(env.fun(name,b''))
    par,sk,pk,ad,ids = [KEY+0x730000+65536*j for j in range(5)]
    secret,seed = blob('secret_seed',n),blob('public_seed',n)
    native = blob('forest_address',32)
    tree,layer,kp = [native.get_bytes(off,size).reversed for off,size in ((0,8),(8,4),(16,4))]
    s = env.blank(begin)
    wrbytes(s,sk,secret)
    wrbytes(s,pk,seed)
    wrbytes(s,ad,native)
    if group:
        digits = [blob('selected_leaf',4) for _ in range(k)]
        raw = [(first+min(j,active-1))*(1<<a)+digits[first+min(j,active-1)] for j in range(8)]
        wrbytes(s,ids,c.Concat(*(d.reversed for d in digits)))
    else:
        raw = [blob('forest_node_index',4) for j in range(8)]
        wrbytes(s,ids,c.Concat(*(d.reversed for d in raw)))
    h = c.BVS('height',4).zero_extend(28)
    s.add_constraints(c.ULT(h,a if group else 15))
    put(s,par+28,a,4)
    by_sk = [v.reversed for v in secret.chop(64)] if n==16 else [sk]
    by_pk = [v.reversed for v in seed.chop(64)] if n==16 else [pk]
    if group:
        args = [par,ids,k,first,active]+([h.zero_extend(32)] if mode=='group_level' else [])+[sk,pk,ad]
        for j,v in enumerate(args):
            if j==8:
                put(s,STACK,v,8)
            else:
                setattr(s.regs,f'x{j}',v)
        s.regs.x8 = RESULT
    else:
        args = [RESULT,*by_sk,*by_pk,ad,ids]+([h.zero_extend(32)] if mode=='node' else [])
        for j,v in enumerate(args):
            setattr(s.regs,f'x{j}',v)
    saved = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    outputs = [blob('permuted',200) for j in range(8)]
    def padded_secret(index):
        adr = c.Concat(layer,c.BVV(0,32),tree,c.BVV(6,32),kp,c.BVV(0,32),index)
        return padded(c.Concat(seed,adr,secret))
    batch = [blob('packed_subresult',8*n) for _ in range(3)]
    def projected(st,pos):
        depth = integer(st,pos)
        require(integer(st,st.regs.sp)<=depth<=STACK-32,'forest ids outside frame')
        return [load(st,depth+4*j,4).reversed for j in range(8)]
    def argvals(st,args,offset=0):
        for j,v in enumerate(args,offset):
            agrees(st,getattr(st.regs,f'x{j}'),v,'packed FORS argument')
    def guard(st,e):
        at = integer(st,getattr(st.inspect,e+'_address'))
        width = getattr(st.inspect,e+'_length')
        if width is None:
            width = getattr(st.inspect,e+'_expr').size()//8
        ranges = [(integer(st,st.regs.sp),STACK),(RESULT,RESULT+8*n)]
        if e=='mem_read':
            cp,cs = env.const
            ranges += [(cp,cp+cs),(sk,sk+n),(pk,pk+n),(ad,ad+32),(ids,ids+4*(k if group else 8)),
                       (par+28,par+32),(STACK,STACK+8 if mode=='group_level' else STACK)]
        require(any(lo<=at and at+width<=hi for lo,hi in ranges),'FORS producer escaped its input or output')
    for e in ('mem_read','mem_write'):
        s.inspect.b(e,when=angr.BP_BEFORE,action=lambda st,ev=e:guard(st,ev))
    s.globals['events'] = ()
    todo,ends = [(s,0)],[]
    while todo:
        st,i = todo.pop()
        seq = st.globals['events']
        require(i<250,'FORS producer failed to return')
        if st.addr==RETURN:
            if mode=='node':
                agrees(st,h==0,seq==('secret','short'),'FORS node base case')
                require(seq in (('secret','short'),('left','right','pair')),'invalid recursive FORS episode')
                expected = batch[-1]
            elif mode=='group_level':
                require(seq==('group',),'missing sibling batch call')
                expected = batch[0]
            else:
                require(seq==('permute',),'incorrect secret generation')
                expected = c.Concat(*(o.get_bytes(0,n) for o in outputs))
            agrees(st,load(st,RESULT,8*n),expected,'packed forest returned bytes')
            agrees(st,st.regs.sp,STACK,'FORS producer frame')
            for j,v in enumerate(saved,18):
                agrees(st,getattr(st.regs,f'x{j}'),v,'FORS producer ABI')
            for j,v in enumerate(simd,8):
                agrees(st,getattr(st.regs,f'q{j}')[63:0],v,'FORS producer SIMD ABI')
            ends.append(st)
            continue
        if st.addr==env.permute:
            ptr = integer(st,st.regs.x0)
            agrees(st,load(st,ptr,1600),matrix([padded_secret(idx) for idx in raw]),'FORS PRF permutation inputs')
            wrbytes(st,ptr,matrix(outputs))
            st.globals['events'] += ('permute',)
            return_call(st)
        elif i and st.addr==funcs['node'][0]:
            if mode=='group_level':
                label,values,height,result = 'group',[c.LShR(v,h)^1 for v in raw],h,batch[0]
            else:
                require(mode=='node' and seq in ((),('left',)),'recursive FORS call order')
                right = int(bool(seq))
                label,values,height,result = ('right' if right else 'left'),[v*2+right for v in raw],h-1,batch[right]
            argvals(st,[*by_sk,*by_pk],1)
            j = 1+len(by_sk)+len(by_pk)
            agrees(st,load(st,getattr(st.regs,f'x{j}'),28),native.get_bytes(0,28),'FORS recursive address')
            for v,w in zip(projected(st,getattr(st.regs,f'x{j+1}')),values):
                agrees(st,v,w,'FORS child index')
            agrees(st,getattr(st.regs,f'x{j+2}'),height.zero_extend(32),'FORS child depth')
            wrbytes(st,integer(st,st.regs.x0),result)
            st.globals['events'] += (label,)
            return_call(st)
        elif mode=='node' and st.addr==funcs['secret'][0]:
            argvals(st,[*by_sk,*by_pk,ad,ids],1)
            wrbytes(st,integer(st,st.regs.x0),batch[0])
            st.globals['events'] += ('secret',)
            return_call(st)
        elif mode=='node' and st.addr in (funcs['pair'][0],funcs['short'][0]):
            pair = st.addr==funcs['pair'][0]
            argvals(st,[RESULT,*by_pk])
            j = 1+len(by_pk)
            at = integer(st,getattr(st.regs,f'x{j}'))
            for lane,idx in enumerate(raw):
                expect = c.Concat(native.get_bytes(0,20),h.reversed,idx.reversed)
                agrees(st,load(st,at+32*lane,28),expect,'FORS address at parent or leaf')
            agrees(st,load(st,getattr(st.regs,f'x{j+1}'),8*n),batch[0],'FORS leaf or left payload')
            if pair:
                agrees(st,load(st,getattr(st.regs,f'x{j+2}'),8*n),batch[1],'FORS right payload')
            wrbytes(st,RESULT,batch[-1])
            st.globals['events'] += ('pair' if pair else 'short',)
            return_call(st)
        elif st.addr==zero:
            length = integer(st,st.regs.x1)
            require(0<length<=1600,'unexpected FORS zero span')
            wrbytes(st,integer(st,st.regs.x0),c.BVV(0,8*length))
            return_call(st)
        elif st.addr in env.stubs:
            env.library(st)
        else:
            require(any(lo<=st.addr<hi for lo,hi in allowed),'unexpected packed FORS callee')
            nx = env.project.factory.successors(st)
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved packed FORS branch')
            todo.extend((t,i+1) for t in nx.flat_successors)
            continue
        todo.append((st,i+1))
    require(ends and not c.Solver().satisfiable(extra_constraints=[*s.solver.constraints,
            ~c.Or(*(c.And(*t.solver.constraints) for t in ends))]),'restricted packed FORS inputs')
