"""Induct over native WOTS chain iterations using the locations live across the back edge."""
import claripy as c
from capstone import Cs,CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN
from image import require
from wots_chains import matrix,padded
from cache_chain_machine import Machine,bits,number


def verify(image,n,imports,*,layout=None,env=None):
    suffix = f'Kj{n:x}_EB8_'.encode()
    pc,ws = image.function(b'4simd6chains'+suffix,b'5cache9shake_ops')
    header,_ = image.function(b'4simd6header'+suffix,b'5cache9shake_ops')
    perm,_ = image.function(b'4sha37permute')
    decoder = Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    code = {i.address:i for i in decoder.disasm(image.read(b'__text',pc,4*len(ws)),pc)}
    if layout is None:
        layout = tuple(0x70000000+0x10000*i for i in range(9))
    sp,seed_at,addr,ids,vals,starts,ends,out,ret = layout
    extent = n*8
    regions = [(sp-4096,sp,True),(seed_at,seed_at+n,True),(addr,addr+28,True),(ids,ids+64,True),
               (vals,vals+extent,True),(starts,starts+32,True),(ends,ends+32,True),(out,out+extent,True)]
    spans = sorted((lo,hi) for lo,hi,_ in regions)
    require(all(0<=lo<hi<=2**64 for lo,hi in spans) and
            all(a[1]<=b[0] for a,b in zip(spans,spans[1:])),'overlapping native chain layout')
    bottom = sp-4096
    m = Machine(code,pc,regions)
    def symbol(name,size):
        return c.BVS(name,size*8)
    def words(name):
        return [symbol(name,4) for _ in range(8)]
    initial_values = [symbol('input_digest',n) for _ in range(8)]
    hashes = [symbol('round_output',200) for _ in range(8)]
    begin,end = words('current'),words('end')
    skey = symbol('public_seed',n)
    chain_ids = [symbol('chain_index',8) for _ in range(8)]
    tree = symbol('tree',8)
    layer,typ,kp = [symbol(x,4) for x in ('layer','type','keypair')]
    m.store(seed_at,skey.reversed)
    for off,v in ((0,tree),(8,layer),(12,typ),(16,kp),(20,symbol('previous_chain',4)),(24,symbol('previous_hash',4))):
        m.store(addr+off,v)
    for j in range(8):
        m.store(ids+8*j,chain_ids[j])
        m.store(vals+n*j,initial_values[j].reversed)
        m.store(starts+4*j,begin[j])
        m.store(ends+4*j,end[j])
    for j in range(31):
        m.setreg(f'x{j}',symbol('caller_register',8))
    m.setreg('sp',bits(sp))
    m.setreg('x30',bits(ret))
    abi = {k:m.reg(k) for k in ['sp',*(f'x{j}' for j in range(18,31))]}
    seed_args = [v.reversed for v in skey.chop(64)] if n==16 else [bits(seed_at)]
    for j,x in enumerate([bits(out),*seed_args,*(bits(v) for v in (addr,ids,vals,starts,ends))]):
        m.setreg(f'x{j}',x)
    m.regions = [(lo,hi,lo in (sp-4096,starts,out)) for lo,hi,_ in regions]
    checked = set()
    def equal(x,y,reason):
        p = c.simplify(x==y)
        if c.is_true(p) or p.hash() in checked:
            return
        require(not c.Solver().satisfiable(extra_constraints=[~p]),reason)
        checked.add(p.hash())
    def call(t,dest):
        t.run_to(lambda i:i.mnemonic=='bl')
        require(code[t.pc].operands[0].imm==dest,'unexpected cached chain callee')
    def memory(t,base,size):
        return t.load(base,size).reversed
    def copy(t):
        dst,src,size = [number(t.reg(f'x{j}')) for j in range(3)]
        require(size==1600 and (dst+size<=src or src+size<=dst),'invalid chain matrix copy')
        t.store(dst,t.load(src,size))
        t.normal_return('memcpy_clobber')
        t.setreg('x0',bits(dst))
    def branch(t,expected,take):
        i = code[t.pc]
        require(i.mnemonic=='b.eq','unknown chain loop condition')
        equal(t.eq,expected,'chain loop exit differs from all eight end counters')
        t.pc = i.operands[0].imm if take else t.pc+4
    def finish(t,values,currents):
        t.run_to(lambda i:i.mnemonic=='ret')
        require(code[t.pc].op_str=='','unexpected chain return register')
        for k,x in abi.items():
            equal(t.reg(k),x,'chain return violates ABI')
        for j,current in enumerate(currents):
            equal(t.load(starts+4*j,4),current,'incorrect returned chain counter')
        equal(memory(t,out,extent),c.Concat(*values),'incorrect returned chain endpoint')
    def address(j,counter):
        return c.Concat(layer,bits(0,32),tree,typ,kp,chain_ids[j][31:0],counter)
    call(m,header)
    p = number(m.reg('x0'))
    a = 3 if n==16 else 2
    arg = number(m.reg(f'x{a}'))
    for j,x in enumerate(seed_args,1):
        equal(m.reg(f'x{j}'),x,'chain header seed')
    equal(m.reg(f'x{a+1}'),bits(2*n+32),'packed chain header size')
    for j in range(8):
        for off,x in ((0,tree),(8,layer),(12,typ),(16,kp),(20,chain_ids[j][31:0]),(24,bits(0,32))):
            equal(m.load(arg+32*j+off,x.size()//8),x,'incorrect chain header address')
    blank = [padded(c.Concat(skey,address(j,bits(0,32)),c.BVV(0,n*8))) for j in range(8)]
    if env is not None:
        from cache_packed_hash import run as run_hash
        require(env.image is image and env.n==n,'chain header image mismatch')
        span = env.fun(f'4simd6headerKj{n:x}_EB8_'.encode(),b'5cache9shake_ops')
        state = env.blank(header)
        frame = number(m.reg('sp'))
        state.regs.sp,state.regs.x30 = frame,m.pc+4
        for j in range(a+2):
            setattr(state.regs,f'x{j}',m.reg(f'x{j}'))
        if n!=16:
            state.memory.store(seed_at,skey,endness='Iend_BE')
        for j in range(8):
            state.memory.store(arg+32*j,m.load(arg+32*j,28),endness='Iend_LE')
        def observe_sp(at):
            nonlocal bottom
            require(at<=frame and at%16==0,'invalid chain header stack')
            bottom = min(bottom,at)
        run_hash(env.project,image,imports,n,'header',state,span,span,perm,blank,[],observe_sp)
    m.store(p,matrix(blank).reversed)
    m.normal_return('header_clobber')
    m.run_to(lambda i:i.mnemonic=='b.eq')
    same = c.And(*(x==y for x,y in zip(begin,end)))
    exiting = m.fork()
    branch(exiting,same,True)
    finish(exiting,initial_values,begin)
    branch(m,same,False)
    memcpy, = [at for at,name in imports.items() if name=='_memcpy']
    call(m,memcpy)
    # The cut is just before the external copy. Discover its live projection
    # by unioning every read-before-write on every possible successor.
    origin = m.fork()
    m.defined.clear()
    m.inputs.clear()
    copy(m)
    call(m,perm)
    p = number(m.reg('x0'))
    if env is not None:
        bottom = min(bottom,env.packed_lanes.frame(number(m.reg('sp')),p))
    equal(memory(m,p,1600),matrix([padded(c.Concat(skey,address(j,begin[j]),initial_values[j]))
                                    for j in range(8)]),'incorrect chain permutation inputs')
    m.store(p,matrix(hashes).reversed)
    m.normal_return('permute_clobber')
    side_conditions = []
    live = set()
    for mask in range(256):
        t = m.fork()
        def active(j):
            return bool(mask & 1<<j)
        guard = 0
        for _ in range(256):
            i = code[t.pc]
            if i.mnemonic=='b.eq':
                break
            if i.mnemonic in ('b.hs','b.lo'):
                require(guard<8,'too many lane updates')
                x,y = t.operands
                equal(x,begin[guard],'wrong lane current counter')
                equal(y,end[guard],'wrong lane end counter')
                take = active(guard)==(i.mnemonic=='b.lo')
                t.pc = i.operands[0].imm if take else t.pc+4
                guard += 1
            else:
                t.step()
        require(guard==8,'incomplete chain lane sweep')
        new_indices = [x+1 if active(j) else x for j,x in enumerate(begin)]
        values = [hashes[j].get_bytes(0,n) if active(j) else x for j,x in enumerate(initial_values)]
        terminal = c.And(*(x==y for x,y in zip(new_indices,end)))
        stop = t.fork()
        branch(stop,terminal,True)
        finish(stop,values,new_indices)
        live.update(stop.inputs)
        branch(t,terminal,False)
        call(t,memcpy)
        require(t.pc==origin.pc,'incorrect chain loop back edge')
        live.update(t.inputs)
        repl = {x.hash():v for x,v in zip(begin+initial_values,new_indices+values)}
        side_conditions.append((t,repl))
    # A subsequent pass reads only this projection. Replacing currents and
    # digests in the cut invariant gives precisely the new projected state.
    for t,repl in side_conditions:
        for loc in live:
            require(loc in origin.cells and loc in t.cells,'missing live chain location')
            expected = c.replace_dict(origin.cells[loc],repl.copy())
            equal(t.cells[loc],expected,'chain back edge lost live location '+str(loc))
    return bottom
