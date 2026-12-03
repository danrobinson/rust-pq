"""Check native job construction and unstable sorting for every FIPS geometry and cache shape."""
from capstone import Cs,CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN
from sha256_seed import SeedCompression
from sha2_tree_hash import replay_seed
from cache_fors_readback import check_public_forest
from cache_joined_fors import ForsRecovery,fors_appends
from cache_joined_auth import auth_recovery
from cache_joined_public import enter as enter_public
from cache_joined_return import cached_auth,signature_return
from cache_joined_wots import wots_append
from cache_ticket_handoff import follow_claimed
from wots_chains import (KEY,STACK,agrees,angr,blob,c,integer,load,put,require,
                         return_call,unsigned,wrbytes)


def verify(env,geometry,shake,hit,imports,cold=False,publication=None,*,fresh_key=False):
    n = env.n
    h,d,hp,a,k = geometry
    md = (a*k+7)//8
    m = md+(h-hp+7)//8+(hp+7)//8
    active = d-1-int(hit)
    family = b'9shake_ops' if shake else b'8sha2_ops'
    pc,ws = env.image.function(f'16sign_from_digestKj{n:x}_EB6_'.encode(),family)
    dis = Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    dis.detail = True
    code = list(dis.disasm(env.image.read(b'__text',pc,4*len(ws)),pc))
    hi = next(i for i,op in enumerate(code) if op.mnemonic=='umulh')
    entry = code[hi-(5 if shake else 6)]
    orig = entry.operands[-1].mem.disp-(0 if shake else 8)
    def sym(stem):
        at, = [a for name,a in env.image.symbols if name.endswith(stem)]
        return at
    alloc,shim = sym(b'___rust_alloc'),sym(b'___rust_no_alloc_shim_is_unstable_v2')
    available, = [a for name,a in env.image.symbols if b'4pool11PARALLELISM' in name]
    init, = [a for name,a in env.image.symbols if name.startswith(b'__RINvM') and b'4pool17available_threads' in name and b'10initialize' in name]
    once_state = blob('uninitialized_Once',8) if cold else 0
    def once(t):
        agrees(t,t.regs.x8,available,'wrong parallelism Once address')
        t.regs.x8 = once_state
    acq = next(i for i,w in enumerate(ws) if w==0xf8bfc108)
    env.project.hook(pc+4*acq,once,length=4)
    public_seed = blob('public_seed',n)
    seed_context = None
    if not shake and n==16:
        compression = SeedCompression(public_seed)
        compression.install(env.project,pc,ws[:acq])
        seed_context = compression.seed
    seedfn = env.fun(b'4hash8seed_ctx'+f'Kj{n:x}_EB4_'.encode(),b'6slhdsa')[0] if not shake and n!=16 else None
    decoder = env.fun(b'4util7base_2b',b'6slhdsa')[0]
    par,dig,top,sub,layers,indices,queue = [KEY+0xd00000+65536*j for j in (0,4,5,6,7,8,9)]
    secret_seed = blob('signing_secret_seed',n)
    randomizer = blob('signing_randomizer',n)
    digest = blob('public_digest',m)
    cache_root = blob('joined_penultimate_cache_root',n)
    s,caller = enter_public(env,geometry,shake,hit,pc,par,dig,top,sub,secret_seed,public_seed,randomizer,digest,cache_root,
                            fresh_key=fresh_key)
    randomizer = s.globals['public_randomizer']
    digest = load(s,dig,m)
    tree_bytes = ((2<<hp)-1)*n
    subtrees = [ptr for ptr,_ in caller.eager_subtrees] or [sub]
    s.globals['signer_borrows'] = ((top,top+tree_bytes),(dig,dig+m),(par,par+36),
                                  *((ptr,ptr+tree_bytes) for ptr in subtrees))
    sk,pk,r = [integer(s,getattr(s.regs,f'x{j}')) for j in (1,2,3)]
    output = integer(s,s.regs.x8)
    resume = integer(s,s.regs.lr)
    require(STACK<=output and output+24<=caller.stack,'public signer output outside wrapper frame')
    saved = {name:getattr(s.regs,name) for name in
             (*(f'x{i}' for i in range(18,31)),*(f'd{i}' for i in range(8,16)))}
    workers = blob('available_threads',8)
    s.add_constraints(c.UGE(workers,2))
    if cold:
        s.add_constraints(once_state!=0)
    if not cold:
        put(s,available+8,workers,8)
    digits = [digest[(m*8-1)-a*j:(m*8)-a*(j+1)].zero_extend(32-a) for j in range(k)]
    capacity = active*hp+k*8
    planned = []
    for layer in range(active):
        for level in range(hp):
            slot = layer*hp+level
            planned.append(((0,slot),512<<level,[(8,4,0),(12,4,level),(16,8,layer),(24,8,slot)]))
    cutoff = min(a,7 if shake else 8)
    for i in range(0,k,8 if shake else 1):
        lanes = min(8,k-i)
        if shake:
            small = [(8,4,2),(12,4,cutoff),(16,8,i),(24,8,lanes)]
        else:
            small = [(8,4,2),(12,4,i),(16,4,digits[i]),(20,4,cutoff)]
        planned.append(((2,i),3<<cutoff,small))
        for level in range(cutoff,a):
            slot = i*(a+1)+1+level
            if shake:
                row = [(8,4,1),(12,4,level),(16,8,i),(24,8,lanes)]
                key = (1,i,level)
            else:
                node = (i<<(a-level))+(c.LShR(digits[i],level)^1)
                row = [(8,4,1),(12,4,level),(16,4,node),(24,8,slot)]
                key = (1,slot)
            planned.append((key,3<<level,row))
    def operands(t,borrow):
        require(borrow(3)==sk and borrow(6 if shake else 9)==par,'worker captured different signing inputs')
        if not shake:
            require(seed_context is not None,'signer skipped SHA-2 seed initialization')
            agrees(t,load(t,borrow(4),96+n),seed_context,'worker captured another SHA-2 seed context')
        if shake:
            require(borrow(4)==pk,'worker captured another public seed')
            for j,digit in enumerate(digits):
                agrees(t,unsigned(t,indices+j*4,4),digit,'worker FORS digit differs from message digest')
        stride = borrow(9 if shake else 8)
        agrees(t,unsigned(t,stride),a+1,'worker FORS stride')
        tree_bytes = (h-hp+7)//8
        tree = digest.get_bytes(md,tree_bytes)[h-hp-1:0].zero_extend(64-(h-hp))
        leaf = digest.get_bytes(md+tree_bytes,(hp+7)//8)[hp-1:0].zero_extend(32-hp)
        fors_addr = borrow(8 if shake else 6)
        for off,size,val in ((0,8,tree),(8,4,0),(12,4,3),(16,4,leaf),(20,8,0)):
            agrees(t,unsigned(t,fors_addr+off,size),val,'worker FORS address differs from message digest')
        agrees(t,unsigned(t,borrow(2)+16),d,'worker layer count')
        for layer in range(d):
            row = layers+40*layer
            for off,size,val in ((0,8,tree),(8,4,layer),(12,8,0),(20,8,0),(32,4,leaf)):
                agrees(t,unsigned(t,row+off,size),val,'worker XMSS layer differs from message digest')
            leaf = tree[hp-1:0].zero_extend(32-hp)
            tree = c.LShR(tree,hp)

    def readback(t,arrays,seed,address):
        samples = arrays['FORS']
        capacity = n*(1+k*(a+1)+d*(2*n+3+hp))
        recovery = (env.fun(f'4simd16fors_pk_from_sigKj{n:x}_EB8_'.encode(),family) if shake else
                    env.fun(f'4fors3arm11pk_from_sigKj{n:x}_EB6_'.encode(),b'6slhdsa'))[0]
        args = ForsRecovery(recovery,decoder if shake else None,par,dig,md,a,tuple(digits),seed,address)
        signature = queue+4*65536
        require(capacity<=65536,'signature overlaps temporary allocations')
        resumed,root,ids = fors_appends(env,t,pc,len(ws),alloc,shim,signature,capacity,r,randomizer,samples,args)
        tree = address.get_bytes(0,8).reversed
        leaf = address.get_bytes(16,4).reversed
        prefix = n*(1+len(samples))
        def check_keys(st):
            for ptr,value in ((sk,secret_seed),(seed,public_seed if shake else seed_context)):
                data = st.memory.load(ptr,value.size()//8,endness='Iend_BE',inspect=False)
                agrees(st,data,value,'joined layer changed its signing key or public seed context')

        require(len(arrays['XMSS'])==active*hp,'wrong joined XMSS cell count')
        if shake:
            check_public_forest(env,resumed,geometry,digest,secret_seed,public_seed,samples)
        parts = [randomizer,*(sample.digest for sample in samples)]
        def layer(j,resumed,root,tree,leaf,prefix,parts,subtree,expected):
            root_ptr = subtree+((2<<hp)-2)*n
            key_address = c.Concat(tree.reversed,c.BVV(j,32).reversed,c.BVV(0,32),leaf.reversed,c.BVV(0,64))
            resumed,signed = wots_append(env,resumed,pc,len(ws),imports,shim,shake,root,sk,seed,key_address,
                                         layers+j*40,signature,prefix,ids if j==0 else None,k,
                                         root_ptr if hit and j==d-1 else None,check_keys)
            parts.append(signed)
            if j<active:
                rows = arrays['XMSS'][j*hp:(j+1)*hp]
                if shake:
                    from cache_shake_node import check_public_node
                    for height,row in enumerate(rows):
                        check_public_node(env,resumed,row.digest,secret_seed,public_seed,key_address,height)
                resumed,root = auth_recovery(env,resumed,pc,code,shake,j,root,seed,key_address,par,signature+prefix,
                                             signed,rows,signature+3*65536,check_keys)
                parts.extend(row.digest for row in rows)
            else:
                base = top if j==d-1 else subtree
                original = caller.generated_top if j==d-1 else expected
                for i,node in enumerate(original):
                    agrees(resumed,load(resumed,base+i*n,n),node,'signing changed a generated cache node')
                resumed,rows = cached_auth(env,resumed,pc,len(ws),base,leaf,hp,
                                           signature+prefix+signed.size()//8,signature+3*65536)
                parts.extend(rows)
                root = load(resumed,base+((2<<hp)-2)*n,n)
            prefix += n*(2*n+3+hp)
            leaf = tree[hp-1:0].zero_extend(32-hp)
            tree = c.LShR(tree,hp)
            return resumed,root,tree,leaf,prefix
        state = resumed,root,tree,leaf,prefix
        shared_layers = d-2 if caller.eager_subtrees else d
        for j in range(shared_layers):
            state = layer(j,*state,parts,sub,())
        resumed,root,tree,leaf,prefix = state
        if caller.eager_subtrees:
            from angr.state_plugins.sim_action_object import SimActionObject
            # At layer d-2 the remaining tree bits are exactly the entry index.
            # Keep the common prefix shared and specialize the final two layers
            # to actual heap addresses, then rejoin before universal substitution.
            outcomes = []
            for i,(ptr,row) in enumerate(caller.eager_subtrees):
                guard = tree==i
                arm = resumed.copy()
                arm.add_constraints(guard)
                require(arm.solver.satisfiable(),'empty eager signing partition')
                suffix = []
                branch = arm,root,tree,leaf,prefix
                for j in range(shared_layers,d):
                    branch = layer(j,*branch,suffix,ptr,row)
                outcomes.append((guard,branch[0],suffix))
            guards,states,suffixes = zip(*outcomes)
            agrees(resumed,c.Or(*guards),True,'eager signing omitted a digest index')
            for guard,st in zip(guards,states,strict=True):
                agrees(resumed,c.And(*st.solver.constraints),c.And(*resumed.solver.constraints,guard),
                       'eager signing restricted a selected index')
            merged,_,_ = states[0].merge(*states[1:],merge_conditions=[[SimActionObject(g)] for g in guards])
            agrees(resumed,c.And(*merged.solver.constraints),True,'eager signature merge lost a digest index')
            agrees(merged,c.And(*resumed.solver.constraints),True,'eager signature merge widened the input domain')
            merged.solver.reload_solver(list(resumed.solver.constraints))
            resumed = merged
            for values in zip(*suffixes,strict=True):
                parts.append(c.ite_cases(list(zip(guards[:-1],values[:-1])),values[-1]))
        allocations = {p:(end-p,4 if p==indices else 8) for p,end in spans}
        returned = signature_return(env,resumed,pc,len(ws),allocations,signature,capacity,parts,saved,output,resume)
        caller.finish(env,returned,signature,capacity,parts,k*(a+1) if shake else 0,hp)
    spans = []
    def guard(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        valid = [(integer(st,st.regs.sp),STACK),*spans]
        if event=='mem_read':
            cp,cs = env.const
            valid += [(cp,cp+cs),(available,available+16),(par+16,par+36),(pk,pk+n),(sk,sk+n),(r,r+n),
                      (dig,dig+m),(STACK,STACK+16)]
        require(any(lo<=at and at+size<=end for lo,end in valid),f'queue planner {event} outside live storage {at:#x}')
    guards = [(event,s.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:guard(st,e)))
              for event in ('mem_read','mem_write')]
    allowed = [(pc,pc+4*len(ws))]
    for name,at in env.image.symbols:
        if name.startswith(b'__R') and b'4sort' in name:
            allowed.append((at,env.image.starts[env.image.starts.index(at)+1]))
    stage = 0
    for _ in range(40000):
        at = s.addr
        if at==entry.address:
            require(stage==3,'queued jobs missing their storage or indices')
            p = integer(s,s.regs.sp)+orig
            for delta,val in ((0,capacity),(8,queue),(16,len(planned))):
                agrees(s,unsigned(s,p+delta),val,'wrong sorted vector header')
            todo = {key:(weight,row) for key,weight,row in planned}
            last = 1<<64
            for j in range(len(planned)):
                q = queue+32*j
                tag = integer(s,unsigned(s,q+8,4))
                if tag==0 or (tag==1 and not shake):
                    key = (tag,integer(s,unsigned(s,q+24)))
                elif tag==2:
                    key = (tag,integer(s,unsigned(s,q+(16 if shake else 12),8 if shake else 4)))
                else:
                    key = (tag,integer(s,unsigned(s,q+16)),integer(s,unsigned(s,q+12,4)))
                require(key in todo,'sort lost, copied or invented a worker job')
                weight,fields = todo.pop(key)
                require(weight<=last,'queue sort is not largest-work-first')
                agrees(s,unsigned(s,q),weight,'wrong native job weight')
                for offset,width,value in fields:
                    agrees(s,unsigned(s,q+offset,width),value,'wrong sorted job operand')
                last = weight
            require(not todo,'sort omitted a scheduled job')
            rows = [load(s,queue+32*j+8,24) for j in range(len(planned))]
            check_dispatch_inputs(env,s,spans,alloc,shim,family,queue,capacity,rows,active*hp,k*(a+1),
                                  layers,indices,shake,workers,guards,operands,publication,readback)
            return
        if at==alloc:
            require(stage in (0,2),'unexpected job-planner allocation')
            dest,size = (layers,40*d) if stage==0 else (queue,32*capacity)
            agrees(s,s.regs.x0,size,'job planner allocation size')
            agrees(s,s.regs.x1,8,'job planner allocation alignment')
            spans.append((dest,dest+size))
            stage += 1
            return_call(s,dest)
        elif at==decoder:
            require(stage==1,'misplaced FORS decoder')
            for j,v in enumerate((dig,md,a,k)):
                agrees(s,getattr(s.regs,f'x{j}'),v,'job planner FORS decoder')
            spans.append((indices,indices+4*k))
            for j,v in enumerate(digits):
                put(s,indices+j*4,v,4)
            p = integer(s,s.regs.x8)
            for j,v in enumerate((k,indices,k)):
                put(s,p+j*8,v,8)
            stage = 2
            return_call(s)
        elif at==init:
            require(cold and stage==0,'misplaced worker-count initialization')
            agrees(s,s.regs.x0,available,'wrong worker-count Once')
            s.memory.store(available+8,workers,endness='Iend_LE',inspect=False)
            return_call(s)
        elif at==shim:
            return_call(s)
        elif at==seedfn:
            agrees(s,s.regs.x0,pk,'job planner seed context')
            s,seed_context = replay_seed(env,s,public_seed)
        elif imports.get(at) in ('_memcpy','_memmove'):
            dst,src,size = [integer(s,getattr(s.regs,f'x{j}')) for j in range(3)]
            require(size<=32*capacity,'oversized sort copy')
            if imports[at]=='_memcpy':
                require(src+size<=dst or dst+size<=src,'overlapping sort memcpy')
            words = [load(s,src+j,min(8,size-j)) for j in range(0,size,8)]
            for j,v in enumerate(words):
                wrbytes(s,dst+8*j,v)
            return_call(s,dst)
        else:
            require(any(lo<=at<end for lo,end in allowed),f'unexpected native job-planner callee {at:#x}')
            nx = env.project.factory.successors(s,extra_stop_points={entry.address})
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'symbolic queue control flow')
            s = nx.flat_successors[0]
    raise ValueError('native queue planning failed to finish')

def check_dispatch_inputs(env, sorted_state, spans, alloc, shim, family, queue, capacity, rows,
                          xmss_count, fors_count, layers, indices, shake, workers, guards, operands, publication, readback):
    """Continue the planner's machine state through compaction and cell allocation to dispatch."""
    n = env.n
    dispatch, = [at for name,at in env.image.symbols if b'4pool7execute' in name and
                 family+f'13sign_parallelKj{n:x}_'.encode() in name]
    suffix = family+f'13sign_parallelKj{n:x}_'.encode()
    worker, = [at for name,at in env.image.symbols if name.startswith(b'__RNCINvNtNt') and suffix in name]
    trampoline, = [at for name,at in env.image.symbols if b'10trampoline' in name and suffix in name]
    available, = [at for name,at in env.image.symbols if b'4pool11PARALLELISM' in name]
    pool = available+32
    realloc, = [at for name,at in env.image.symbols if name.endswith(b'___rust_realloc')]
    pc,words = env.image.function(f'16sign_from_digestKj{n:x}_EB6_'.encode(),family)
    moved,xmss,fors = [queue+i*65536 for i in (1,2,3)]
    packed_capacity = capacity*32//24
    shrink = packed_capacity*24 != capacity*32
    ranges = list(spans)
    for dest in ((queue,moved) if shrink else (queue,)):
        spans[:] = ranges
        t = sorted_state.copy()
        allocated = 0
        resized = False
        for _ in range(10000):
            at = t.addr
            if at==dispatch:
                break
            if at==realloc:
                require(shrink and not resized and not allocated,'unexpected packed buffer resize')
                size = packed_capacity*24
                for j,val in enumerate((queue,32*capacity,8,size)):
                    agrees(t,getattr(t.regs,f'x{j}'),val,'packed queue realloc argument')
                # A successful resize preserves the surviving prefix, including padding.
                data = [load(t,queue+j,min(128,size-j)) for j in range(0,size,128)] if dest!=queue else []
                spans.remove((queue,queue+32*capacity))
                spans.append((dest,dest+size))
                for j,chunk in enumerate(data):
                    wrbytes(t,dest+128*j,chunk)
                resized = True
                return_call(t,dest)
            elif at==shim:
                return_call(t)
            elif at==alloc:
                require(allocated<2 and resized==shrink,'cell allocation before compaction or extra allocation')
                address,count = ((xmss,xmss_count),(fors,fors_count))[allocated]
                size = count*(n+8)
                agrees(t,t.regs.x0,size,'signer cell allocation size')
                agrees(t,t.regs.x1,8,'signer cell allocation alignment')
                spans.append((address,address+size))
                allocated += 1
                return_call(t,address)
            else:
                require(pc<=at<pc+4*len(words),'unexpected callee during signer dispatch preparation')
                nx = env.project.factory.successors(t,extra_stop_points={dispatch})
                require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,
                        'unresolved compacted queue or cell initialization branch')
                t = nx.flat_successors[0]
        require(t.addr==dispatch and allocated==2 and resized==shrink,'missing signer dispatch preparation')
        closure = integer(t,t.regs.x2)
        def capture(i):
            return integer(t,unsigned(t,closure+8*i))
        def vector(i,base,length,cap):
            address = capture(i)
            for off,val in ((0,cap),(8,base),(16,length)):
                agrees(t,unsigned(t,address+off),val,'signer dispatched another vector')
        agrees(t,unsigned(t,capture(0)),0,'signer dispatched a used ticket counter')
        agrees(t,t.regs.x0,c.If(c.ULT(workers,len(rows)),workers,c.BVV(len(rows),64)),'signer dispatch limit')
        agrees(t,t.regs.x1,1,'signer dispatch scrub flag')
        vector(1,dest,len(rows),packed_capacity)
        agrees(t,unsigned(t,capture(2)+8),layers,'signer dispatched another layer table')
        if shake:
            agrees(t,unsigned(t,capture(7)+8),indices,'signer dispatched another FORS index table')
        for i,base,count in ((5,xmss,xmss_count),(10 if shake else 7,fors,fors_count)):
            vector(i,base,count,count)
            for j in range(count):
                agrees(t,unsigned(t,base+j*(n+8)+(0 if n==24 else n)),3,'signer dispatched a nonempty cell')
        for j,row in enumerate(rows):
            agrees(t,load(t,dest+24*j,24),row,'signer dispatched different sorted job bytes')
        operands(t,capture)
        seed = capture(4)
        forest_address = load(t,capture(8 if shake else 6),28)
        for event,bp in guards:
            t.inspect.remove_breakpoint(event,bp=bp)
        t.globals['signer_live_allocations'] = tuple(spans)
        follow_claimed(env,t,family,dispatch,worker,trampoline,pool,closure,capture(0),capture(1)+16,
                       c.BVV(len(rows),64),c.BVV(dest,64),sorted_rows=rows,publication=publication,
                       readback=lambda resumed,samples:readback(resumed,samples,seed,forest_address))
