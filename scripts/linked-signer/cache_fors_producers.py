"""Check packed SHAKE FORS secrets, sibling selection and the recursive forest node."""
from driver import load_blocks,store_blocks
from cache_fors_induction import apply_frame
from cache_fors_readback import lane_input
from cache_packed_hash import run as run_packed_hash
from reject import branch
from wots_chains import (KEY,STACK,RESULT,RETURN,agrees,angr,blob,c,integer,load,matrix,padded,
                         put,require,return_call,wrbytes)


def subtree_fits(index,height):
    # Widen before adding or shifting. This bounds every leaf below this node.
    limit = (index.zero_extend(32)+1) << height.zero_extend(32)
    return c.ULE(limit,1<<32)


def check(env,zero,a,k,mode,first=0,*,state=None,induction=False):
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
    if state is None:
        stack,out,resume = STACK,RESULT,RETURN
        par,sk,pk,ad,ids = [KEY+0x730000+65536*j for j in range(5)]
        secret,seed = blob('secret_seed',n),blob('public_seed',n)
        native = blob('forest_address',32)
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
                    put(s,stack,v,8)
                else:
                    setattr(s.regs,f'x{j}',v)
            s.regs.x8 = out
        else:
            args = [out,*by_sk,*by_pk,ad,ids]+([h.zero_extend(32)] if mode=='node' else [])
            for j,v in enumerate(args):
                setattr(s.regs,f'x{j}',v)
    else:
        require(state.addr==begin,'incorrect live FORS producer entry')
        s = state
        stack,resume = integer(s,s.regs.sp),integer(s,s.regs.lr)
        if group:
            out = integer(s,s.regs.x8)
            par,ids = integer(s,s.regs.x0),integer(s,s.regs.x1)
            if mode=='group_level':
                h = s.regs.w5
                sk,pk,ad = integer(s,s.regs.x6),integer(s,s.regs.x7),integer(s,load(s,stack,8).reversed)
                agrees(s,c.ULT(h,a),True,'group height exceeds the FORS tree')
            else:
                sk,pk,ad = [integer(s,getattr(s.regs,f'x{j}')) for j in (5,6,7)]
            secret,seed = load(s,sk,n),load(s,pk,n)
            agrees(s,load(s,par+28,4).reversed,a,'public FORS height')
            digits = [load(s,ids+4*j,4).reversed for j in range(k)]
            raw = [(first+min(j,active-1))*(1<<a)+digits[first+min(j,active-1)] for j in range(8)]
            by_sk = [v.reversed for v in secret.chop(64)] if n==16 else [sk]
            by_pk = [v.reversed for v in seed.chop(64)] if n==16 else [pk]
        else:
            out = integer(s,s.regs.x0)
            if n==16:
                by_sk,by_pk = [s.regs.x1,s.regs.x2],[s.regs.x3,s.regs.x4]
                secret,seed = [c.Concat(*(v.reversed for v in words)) for words in (by_sk,by_pk)]
            else:
                sk,pk = integer(s,s.regs.x1),integer(s,s.regs.x2)
                by_sk,by_pk = [sk],[pk]
                secret,seed = load(s,sk,n),load(s,pk,n)
            j = 1+len(by_sk)+len(by_pk)
            ad,ids = [integer(s,getattr(s.regs,f'x{i}')) for i in (j,j+1)]
            raw = [load(s,ids+4*i,4).reversed for i in range(8)]
            if mode=='node':
                h = getattr(s.regs,f'w{j+2}')
                agrees(s,c.ULT(h,a),True,'recursive FORS height exceeds the tree')
        native = load(s,ad,32)
    tree,layer,kp = [native.get_bytes(off,size).reversed for off,size in ((0,8),(8,4),(16,4))]
    saved = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    outputs = [blob('permuted',200) for j in range(8)]
    def padded_secret(index):
        adr = c.Concat(layer,c.BVV(0,32),tree,c.BVV(6,32),kp,c.BVV(0,32),index)
        return padded(c.Concat(seed,adr,secret))
    batch = [blob('packed_subresult',8*n) for _ in range(3)]
    def projected(st,pos):
        depth = integer(st,pos)
        require(integer(st,st.regs.sp)<=depth<=stack-32,'forest ids outside frame')
        return [load(st,depth+4*j,4).reversed for j in range(8)]
    def argvals(st,args,offset=0):
        for j,v in enumerate(args,offset):
            agrees(st,getattr(st.regs,f'x{j}'),v,'packed FORS argument')
    def guard(st,e):
        at = integer(st,getattr(st.inspect,e+'_address'))
        width = getattr(st.inspect,e+'_length')
        if width is None:
            width = getattr(st.inspect,e+'_expr').size()//8
        ranges = [(integer(st,st.regs.sp),stack),(out,out+8*n)]
        if e=='mem_read':
            cp,cs = env.const
            ranges += [(cp,cp+cs),(ad,ad+32),(ids,ids+4*(k if group else 8))]
            if group or n!=16:
                ranges.extend(((sk,sk+n),(pk,pk+n)))
            if group:
                ranges.append((par+28,par+32))
            if mode=='group_level':
                ranges.append((stack,stack+8))
        require(any(lo<=at and at+width<=hi for lo,hi in ranges),'FORS producer escaped its input or output')
    guards = [(e,s.inspect.b(e,when=angr.BP_BEFORE,action=lambda st,ev=e:guard(st,ev)))
              for e in ('mem_read','mem_write')]
    previous_events = s.globals.get('events',())
    s.globals['events'] = ()
    entry_constraints = tuple(s.solver.constraints)
    todo,ends = [(s,0)],[]
    while todo:
        st,i = todo.pop()
        seq = st.globals['events']
        require(i<250,'FORS producer failed to return')
        # A recursive call can return to a PC inside this same function.
        if st.addr==resume and integer(st,st.regs.sp)==stack:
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
            observed = load(st,out,8*n)
            agrees(st,observed,expected,'packed forest returned bytes')
            if mode=='node' and (state is None or induction):
                # This is the generic induction step. The two child returns
                # are independent arbitrary bytes. All other hashes come from
                # the image's checked permutation, including the nested PRF.
                require(all(not (clause.variables & env.fors_child_calls.keys()) for clause in st.solver.constraints),
                        'FORS induction step restricted a recursive result')
                base = seq==('secret','short')
                free_results = env.packed_lanes.public_return(st)
                domain = c.Concat(layer,c.BVV(0,32),tree,native.get_bytes(12,4).reversed,kp)
                for lane,idx in enumerate(raw):
                    value = observed.get_bytes(lane*n,n)
                    preimage = lane_input(env,st,value)
                    if base:
                        material = preimage.get_bytes(n+32,n)
                        agrees(st,lane_input(env,st,material),padded_secret(idx),'FORS leaf PRF preimage')
                    else:
                        material = c.Concat(*(v.get_bytes(lane*n,n) for v in batch[:2]))
                    depth = c.BVV(0,32) if base else h
                    want = padded(c.Concat(seed,domain,depth,idx,material))
                    agrees(st,preimage,want,'FORS node step differs from its recursive equation')
                    if not induction:
                        free_results(value,expected.get_bytes(lane*n,n),True)
            agrees(st,st.regs.sp,stack,'FORS producer frame')
            for j,v in enumerate(saved,18):
                agrees(st,getattr(st.regs,f'x{j}'),v,'FORS producer ABI')
            for j,v in enumerate(simd,8):
                agrees(st,getattr(st.regs,f'q{j}')[63:0],v,'FORS producer SIMD ABI')
            for event,bp in guards:
                st.inspect.remove_breakpoint(event,bp=bp)
            st.globals['events'] = previous_events
            ends.append((st,observed))
            continue
        if st.addr==env.permute:
            ptr = integer(st,st.regs.x0)
            inputs = [padded_secret(idx) for idx in raw]
            agrees(st,load_blocks(st,ptr,1600),matrix(inputs),'FORS PRF permutation inputs')
            if state is not None:
                outputs = [env.packed_lanes.apply(lane) for lane in inputs]
            store_blocks(st,ptr,matrix(outputs))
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
            if not group:
                require(integer(st,st.regs.sp)<=integer(st,st.regs.x0)<=stack-8*n,
                        'recursive FORS result is outside the parent frame')
            if n!=16:
                agrees(st,load(st,sk,n),secret,'recursive FORS secret seed changed')
                agrees(st,load(st,pk,n),seed,'recursive FORS public seed changed')
            if mode=='group_level':
                for lane,idx in enumerate(values):
                    tree_no = first+min(lane,active-1)
                    digit = digits[tree_no]
                    valid = c.ULT(digit,1<<a)
                    if state is not None:
                        agrees(st,valid,True,'FORS digit exceeds the tree')
                    # Compare with the lane selected by the message, before
                    # truncating any of the index arithmetic to a machine word.
                    depth = h.zero_extend(32)
                    local = c.LShR(digit.zero_extend(32),depth)^1
                    base = c.BVV(tree_no,64) << (a-depth)
                    right_index = idx.zero_extend(32)==base+local
                    agrees(st,c.Or(~valid,c.And(right_index,subtree_fits(idx,h))),True,
                           'FORS sibling differs from the mathematical index or exceeds its word')
            else:
                agrees(st,c.ULT(height,h),True,'recursive FORS height did not decrease')
                for parent,child in zip(raw,values):
                    within = subtree_fits(parent,h)
                    if state is not None:
                        agrees(st,within,True,'live FORS parent exceeds its word')
                    exact = child.zero_extend(32)==parent.zero_extend(32)*2+right
                    agrees(st,c.Or(~within,c.And(exact,subtree_fits(child,height))),True,
                           'recursive FORS child wraps or escapes the induction domain')
            if state is not None and mode=='group_level':
                st,batch[0] = check(env,zero,a,k,'node',state=st)
            else:
                if state is not None:
                    apply_frame(env,st,a,k)
                    lanes = [blob('recursive_FORS_result',n) for _ in values]
                    result = batch[right] = c.Concat(*lanes)
                    addr = load(st,getattr(st.regs,f'x{j}'),20)
                    indices = projected(st,getattr(st.regs,f'x{j+1}'))
                    level = getattr(st.regs,f'w{j+2}')
                    for lane,idx in zip(lanes,indices):
                        name, = lane.variables
                        env.fors_child_calls[name] = (lane,secret,seed,addr,idx,level)
                wrbytes(st,integer(st,st.regs.x0),result)
                return_call(st)
            st.globals['events'] += (label,)
        elif mode=='node' and st.addr==funcs['secret'][0]:
            argvals(st,[*by_sk,*by_pk,ad,ids],1)
            st,batch[0] = check(env,zero,a,k,'secret',state=st)
            st.globals['events'] += ('secret',)
        elif mode=='node' and st.addr in (funcs['pair'][0],funcs['short'][0]):
            pair = st.addr==funcs['pair'][0]
            argvals(st,[out,*by_pk])
            j = 1+len(by_pk)
            at = integer(st,getattr(st.regs,f'x{j}'))
            for lane,idx in enumerate(raw):
                expect = c.Concat(native.get_bytes(0,20),h.reversed,idx.reversed)
                agrees(st,load(st,at+32*lane,28),expect,'FORS address at parent or leaf')
            agrees(st,load(st,getattr(st.regs,f'x{j+1}'),8*n),batch[0],'FORS leaf or left payload')
            if pair:
                agrees(st,load(st,getattr(st.regs,f'x{j+2}'),8*n),batch[1],'FORS right payload')
            kind = 'pair' if pair else 'short'
            inputs = []
            for lane,idx in enumerate(raw):
                address = c.Concat(layer,c.BVV(0,32),tree,native.get_bytes(12,4).reversed,kp,h,idx)
                parts = [v.get_bytes(n*lane,n) for v in batch[:2 if pair else 1]]
                inputs.append(padded(c.Concat(seed,address,*parts)))
            outputs = [env.packed_lanes.apply(lane) for lane in inputs]
            imports = {p:'_'+sym for p,sym in env.stubs.items()}
            imports[zero] = '_bzero'
            st = run_packed_hash(env.project,env.image,imports,n,kind,st,funcs[kind],funcs['header'],
                                 env.permute,inputs,outputs)
            batch[-1] = c.Concat(*(lane.get_bytes(0,n) for lane in outputs))
            st.globals['events'] += (kind,)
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
    require(ends and not c.Solver().satisfiable(extra_constraints=[*entry_constraints,
            ~c.Or(*(c.And(*t.solver.constraints) for t,_ in ends))]),'restricted packed FORS inputs')
    if state is not None:
        require(len(ends)==1,'concrete FORS group has multiple return paths')
        return ends[0]
