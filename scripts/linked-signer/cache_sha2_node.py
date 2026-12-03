"""Check recursive SHA-2 XMSS and FORS node construction and base-case dispatch."""
from sha2_tree_hash import replay_tweak
from wots_chains import (KEY, RESULT, agrees, angr, blob, c, integer, load,
                         require, return_call, wrbytes)


def verify(env, xmss):
    n = env.n
    sk,seed,addr = [KEY+0x710000+j*65536 for j in range(3)]
    name = b'4xmss9xmss_node' if xmss else b'4fors9fors_node'
    pc,_ = env.fun(name+f'Kj{n:x}_EB4_'.encode(),b'6slhdsa')
    s = env.blank(pc)
    ident,height = blob('node_index',4),blob('node_height',4)
    s.add_constraints(c.ULE(height,9 if xmss else 14))
    native,secret = blob('node_address',32),blob('secret_seed',n)
    wrbytes(s,addr,native)
    wrbytes(s,sk,secret)
    for j,v in enumerate((sk,ident.zero_extend(32),height.zero_extend(32),seed,addr)):
        setattr(s.regs,f'x{j}',v)
    s.regs.x8 = RESULT
    replay(env,xmss,s,blob('node_result',n))


def replay(env,xmss,s,result,live=False):
    """Prove the dispatcher's return contract for the supplied native invocation."""
    n = env.n
    domain = tuple(s.solver.constraints)
    require(s.solver.satisfiable(),'empty SHA-2 tree-node input domain')
    def fn(stem, arm=False):
        return env.fun(stem + f'Kj{n:x}_EB{6 if arm else 4}_'.encode(),b'6slhdsa')
    body = fn(b'4xmss9xmss_node' if xmss else b'4fors9fors_node')
    if xmss:
        batch = env.fun(b'4xmss3arm13batch_root_16',b'6slhdsa')[0] if n==16 else fn(b'4xmss3arm10batch_root',True)[0]
        leaf = fn(b'4wots3arm6pk_gen',True)[0] if n==16 else fn(b'4wots11wots_pk_gen')[0]
    else:
        batch = fn(b'4fors3arm7subtree',True)[0]
        leaf = None
    pair = fn(b'4hash10thash_pair')[0]
    require(s.addr==body[0],'wrong SHA-2 node entry')
    sk,seed,addr = [integer(s,getattr(s.regs,f'x{i}')) for i in (0,3,4)]
    ident,height = s.regs.w1,s.regs.w2
    agrees(s,c.ULE(height,9 if xmss else 14),True,'node height outside checked range')
    stack,out,resume = [integer(s,v) for v in (s.regs.sp,s.regs.x8,s.regs.lr)]
    native,secret = load(s,addr,32),load(s,sk,n)
    registers = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    vectors = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    def access(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),stack),(out,out+n)]
        if event=='mem_read':
            spans.extend(((sk,sk+n),(addr,addr+32)))
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'tree-node memory extent')
    def guard(state):
        return [(ev,state.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:access(st,e)))
                for ev in ('mem_read','mem_write')]
    previous_calls = s.globals.get('calls',())
    s.globals['node_guards'] = guard(s)
    def native_batch(st,level,label):
        if xmss:
            from cache_sha2_tree_batch import verify as build
        else:
            from cache_sha2_subtree import verify as build
        for event,bp in st.globals['node_guards']:
            st.inspect.remove_breakpoint(event,bp=bp)
        st,value = build(env,level,env.zero,caller=st)
        st.globals['node_guards'] = guard(st)
        st.globals['sha2_batch_root'] = value
        st.globals['calls'] += (label,)
        return st
    children = [blob('child_root',n) for _ in range(2)]
    s.globals['calls'] = ()
    todo,ends = [(s,0)],[]
    while todo:
        st,steps = todo.pop()
        require(steps<65,'tree-node dispatch failed to finish')
        pc = st.addr
        x = [getattr(st.regs,f'x{j}') for j in range(9)]
        seq = st.globals['calls']
        if pc==resume:
            recursive = c.UGT(height,4 if xmss else 7)
            agrees(st,recursive,seq==('left','right','pair'),'tree-node recursion threshold')
            if xmss:
                agrees(st,height==0,seq==('leaf',),'XMSS height-zero case')
            require(seq in (('batch',),('leaf',),('left','right','pair')),'missing tree-node computation')
            expected = st.globals['parent_hash'] if live and seq==('left','right','pair') else result
            if live and seq in (('leaf',),('batch',)) and st.globals.get('solo_execution'):
                expected = st.globals['sha2_batch_root']
            agrees(st,load(st,out,n),expected,'returned node root')
            agrees(st,st.regs.sp,stack,'node frame restoration')
            for j,v in enumerate(registers,18):
                agrees(st,getattr(st.regs,f'x{j}'),v,'tree-node preserved register')
            for j,v in enumerate(vectors,8):
                agrees(st,getattr(st.regs,f'q{j}')[63:0],v,'tree-node preserved vector')
            for event,bp in st.globals['node_guards']:
                st.inspect.remove_breakpoint(event,bp=bp)
            st.globals['calls'] = previous_calls
            ends.append((st,expected))
            continue
        if pc==batch or (steps and pc==body[0]):
            recur = pc!=batch
            require(seq in ((),('left',)) if recur else not seq,'tree-node dispatch order')
            right = int(bool(seq))
            expected_id = ident*2+right if recur else ident
            expected_h = height-1 if recur else height
            agrees(st,load(st,x[0],n),secret,'node secret seed')
            agrees(st,x[1][31:0],expected_id,'node child index')
            agrees(st,x[2][31:0],expected_h,'node child height')
            agrees(st,x[3],seed+(64 if xmss and n==16 and not recur else 0),'node public seed')
            agrees(st,load(st,x[4],28),native.get_bytes(0,28),'node child address')
            label = ('right' if right else 'left') if recur else 'batch'
            if live and recur and st.globals.get('solo_execution'):
                for event,bp in st.globals['node_guards']:
                    st.inspect.remove_breakpoint(event,bp=bp)
                returns = replay(env,xmss,st,result,live=True)
                require(len(returns)==1,'recursive signing job has multiple child returns')
                st,children[right] = returns[0]
                st.globals['node_guards'] = guard(st)
                st.globals['calls'] = seq+(label,)
                todo.append((st,steps+1))
                continue
            if live and not recur and st.globals.get('solo_execution'):
                todo.append((native_batch(st,integer(st,height),label),steps+1))
                continue
            value = children[right] if recur else result
        elif pc==leaf:
            require(not seq,'misplaced XMSS leaf')
            agrees(st,x[0],sk,'XMSS leaf secret seed')
            agrees(st,x[1],seed,'XMSS leaf public seed')
            expected = c.Concat(native.get_bytes(0,12),c.BVV(0,32),ident.reversed,c.BVV(0,64))
            agrees(st,load(st,x[2],28),expected,'XMSS WOTS leaf address')
            if live and st.globals.get('solo_execution'):
                todo.append((native_batch(st,0,'leaf'),steps+1))
                continue
            label,value = 'leaf',result
        elif pc==pair:
            require(seq==('left','right'),'misplaced parent')
            agrees(st,x[0],seed,'parent public seed')
            prefix = c.Concat(native.get_bytes(0,12),c.BVV(2,32).reversed,c.BVV(0,32)) if xmss else native.get_bytes(0,20)
            expected = c.Concat(prefix,height.reversed,ident.reversed)
            agrees(st,load(st,x[1],28),expected,'tree-node parent address')
            for j,v in enumerate(children,2):
                agrees(st,load(st,x[j],n),v,'tree-node hash child order')
            if live:
                for event,bp in st.globals['node_guards']:
                    st.inspect.remove_breakpoint(event,bp=bp)
                st,expected = replay_tweak(env,st,'pair')
                st.globals['node_guards'] = guard(st)
                st.globals['parent_hash'] = expected
                st.globals['calls'] += ('pair',)
                todo.append((st,steps+1))
                continue
            label,value = 'pair',result
        else:
            require(body[0]<=pc<body[1],'unknown tree-node callee')
            nx = env.project.factory.successors(st)
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved tree-node branch')
            todo.extend((t,steps+1) for t in nx.flat_successors)
            continue
        st.memory.store(integer(st,x[8]),value,size=n,endness='Iend_BE')
        st.globals['calls'] += (label,)
        return_call(st)
        todo.append((st,steps+1))
    require(ends and not c.Solver().satisfiable(extra_constraints=[*domain,
            ~c.Or(*(c.And(*t.solver.constraints) for t,_ in ends))]),'uncovered tree-node input')
    return ends
