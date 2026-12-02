"""Replay cached SHAKE FORS recovery against eight FIPS lane messages per permutation."""
from driver import load_blocks,store_blocks
from cache_sponge_contract import certified_single
from cache_sponge_finish import finish as finish_sponge,return_permutation
from wots_chains import (SEED, ADDRESS, KEY, STACK, RESULT, RETURN, agrees, b32, blob, c,
                         integer, load, matrix, padded, put, require, return_call, wrbytes, angr)

PARAM,DIGITS,SIG = KEY+512,KEY+1024,KEY+4096


def absorb_field(env,s,entry,sponge,src,data,lanes,position):
    start,end = entry
    length = 0 if data is None else data.size()//8
    stack,resume = integer(s,s.regs.sp),integer(s,s.regs.lr)
    require(length<136 and (src+length<=sponge or sponge+208<=src),'invalid FORS absorb slice')
    used = 0
    transition = None
    while used<length:
        width = min(136-position,length-used)
        mask = data.get_bytes(used,width).zero_extend(8*(200-width)) << (8*(200-position-width))
        lanes ^= mask
        used += width
        position += width
        if position==136:
            output = env.packed_lanes.apply(lanes)
            transition = (lanes,output)
            lanes,position = output,0
    expected = c.Concat(lanes,c.BVV(position,64).reversed)
    single = env.fun(b'4sha36single',b'8shake256')[0]
    def access(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        width = getattr(st.inspect,event+'_length')
        if width is None:
            width = getattr(st.inspect,event+'_expr').size()//8
        width = integer(st,width)
        ranges = [(integer(st,st.regs.sp),stack),(sponge,sponge+208)]
        if event=='mem_read':
            ranges.append((src,src+length))
        require(any(lo<=at and at+width<=hi for lo,hi in ranges),'FORS absorb escaped its operands')
    guards = [(ev,s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:access(st,e)))
              for ev in ('mem_read','mem_write')]
    for _ in range(128):
        if s.addr==resume:
            require(transition is None,'FORS absorb skipped a rate permutation')
            agrees(s,load_blocks(s,sponge,208),expected,'native FORS absorb produced a different state')
            agrees(s,s.regs.sp,stack,'FORS absorb stack')
            for ev,bp in guards:
                s.inspect.remove_breakpoint(ev,bp=bp)
            return s,expected,position
        if s.addr==single:
            require(transition is not None,'unexpected FORS absorb permutation')
            agrees(s,s.regs.x0,sponge,'FORS absorb permutation address')
            before,after = transition
            agrees(s,load_blocks(s,sponge,200),before,'FORS absorb permutation preimage')
            store_blocks(s,sponge,after)
            transition = None
            return_permutation(s,sponge)
        else:
            require(start<=s.addr<end,'unexpected native FORS absorb callee')
            nx = env.project.factory.successors(s)
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'unresolved FORS absorb branch')
            s, = nx.flat_successors
    raise ValueError('native FORS absorb did not finish')


def verify(env,imports,height,count,*,caller=None):
    require(0<height<=14 and 0<count<=35,'unsupported FORS recovery geometry')
    image,n = env.image,env.n
    certified_single(image)
    suffix = f'Kj{n:x}_EB8_'.encode()
    family = b'5cache9shake_ops'
    body = env.fun(b'4simd16fors_pk_from_sig'+suffix,family)
    allowed = [body,env.fun(b'4simd6header'+suffix,family)]
    for name,_ in image.symbols:
        if family+b'4simd16fors_pk_from_sig' in name and b'7try_map' in name:
            allowed.append(env.fun(name,b'4core'))
    absorb_body = env.fun(b'6Sponge6absorb',b'8shake256')
    absorb = absorb_body[0]
    finish = env.fun(b'6Sponge6finish',b'8shake256')[0]
    size = n*(height+1)*count
    if caller is None:
        s = env.blank(body[0])
        params,digits,sig,pk,ad,out,stack,resume = PARAM,DIGITS,SIG,SEED,ADDRESS,RESULT,STACK,RETURN
        for j,v in enumerate((params,digits,count,sig,size,pk,ad)):
            setattr(s.regs,f'x{j}',v)
        s.regs.x8 = out
        put(s,params+28,height,4)
        wrbytes(s,pk,blob('fors_pk_seed',n))
        for off,w in ((0,8),(8,4),(16,4),(20,4),(24,4)):
            put(s,ad+off,blob('fors_address',w),w)
        put(s,ad+12,3,4)
        for i in range(count):
            put(s,digits+4*i,c.BVS('fors_selection',height).zero_extend(32-height),4)
            for j in range(height+1):
                wrbytes(s,sig+(i*(height+1)+j)*n,blob('signature_node',n))
    else:
        s = caller
        require(s.addr==body[0],'incorrect live FORS recovery entry')
        params,digits,sig,pk,ad,out = [integer(s,getattr(s.regs,f'x{j}')) for j in (0,1,3,5,6,8)]
        stack,resume = integer(s,s.regs.sp),integer(s,s.regs.lr)
        for got,want in ((s.regs.x2,count),(s.regs.x4,size),(load(s,params+28,4).reversed,height),
                         (load(s,ad+12,4).reversed,3)):
            agrees(s,got,want,'incorrect live FORS recovery geometry or address')
    entry_constraints = tuple(s.solver.constraints)
    seed = load(s,pk,n)
    tree,layer,kp = [load(s,ad+off,w).reversed for off,w in ((0,8),(8,4),(16,4))]
    def address(typ,h,idx):
        return c.Concat(layer,b32(0),tree,b32(typ),kp,b32(h),b32(idx))
    selections = [load(s,digits+4*i,4).reversed for i in range(count)]
    for digit in selections:
        agrees(s,c.ULT(digit,1<<height),True,'FORS recovery index exceeds its tree')
    blocks = [[load(s,sig+(i*(height+1)+j)*n,n) for j in range(height+1)] for i in range(count)]
    first = level = consumed = 0
    fields = [seed,address(4,0,0)]
    root = None
    state = c.BVV(0,208*8)
    position = 0
    ended = False
    values = []
    abi = [getattr(s.regs,f'x{i}') for i in range(18,31)]
    vec = [getattr(s.regs,f'q{i}')[63:0] for i in range(8,16)]
    const,extent = env.const
    def access(st,ev):
        p = integer(st,getattr(st.inspect,ev+'_address'))
        size_read = getattr(st.inspect,ev+'_length')
        if size_read is None:
            size_read = getattr(st.inspect,ev+'_expr').size()//8
        ranges = [(integer(st,st.regs.sp),stack),(out,out+n)]
        if ev=='mem_read':
            ranges.extend(((params+28,params+32),(digits,digits+4*count),(sig,sig+size),
                           (pk,pk+n),(ad,ad+28),(const,const+extent)))
        require(any(lo<=p and p+size_read<=hi for lo,hi in ranges),'FORS access outside live objects')
    guards = [(ev,s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:access(st,e)))
              for ev in ('mem_read','mem_write')]
    for _ in range(25000):
        pc = s.addr
        if pc==resume:
            break
        if pc==env.permute:
            require(first<count and not ended,'unexpected packed FORS permutation')
            active = min(8,count-first)
            messages = []
            for lane in range(8):
                k = first+min(lane,active-1)
                index = selections[k]+(k<<height)
                data = blocks[k][level]
                if level:
                    odd = index[level-1:level-1]==1
                    data = c.If(odd,c.Concat(data,values[lane]),c.Concat(values[lane],data))
                messages.append(padded(c.Concat(seed,address(3,level,c.LShR(index,level)),data)))
            p = integer(s,s.regs.x0)
            expected = matrix(messages)
            # The representation interleaves 64-bit words. Each small equality
            # covers two lanes and keeps unrelated tree decisions out of the solver.
            for offset in range(0,1600,16):
                agrees(s,load(s,p+offset,16),expected.get_bytes(offset,16),'eight FORS leaf or parent inputs')
            outputs = [env.packed_lanes.apply(message) for message in messages]
            store_blocks(s,p,matrix(outputs))
            values = [v.get_bytes(0,n) for v in outputs]
            if level==height:
                fields.extend(values[:active])
                first += active
                level = 0
            else:
                level += 1
            return_call(s)
        elif pc in (absorb,finish):
            p,src,length = [integer(s,getattr(s.regs,f'x{j}')) for j in range(3)]
            agrees(s,load_blocks(s,p,208),state,'FORS roots sponge handoff')
            if pc==absorb:
                require(not ended and consumed<len(fields),'unexpected FORS absorb')
                data = fields[consumed]
                agrees(s,length,data.size()//8,'FORS absorb length')
                agrees(s,load(s,src,length),data,'FORS roots transcript')
                s,state,position = absorb_field(env,s,absorb_body,p,src,data,state.get_bytes(0,200),position)
                consumed += 1
                continue
            else:
                require(not ended and length==n and consumed==count+2 and first==count,'incomplete FORS roots')
                mask = (31 << (8*(199-position))) ^ (128 << (8*(199-135)))
                final = state.get_bytes(0,200)^mask
                output = env.packed_lanes.apply(final)
                root = output.get_bytes(0,n)
                for ev,bp in guards:
                    s.inspect.remove_breakpoint(ev,bp=bp)
                s = finish_sponge(env,s,p,src,root,c.BVV(position,64),permutation=output)
                guards = [(ev,s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:access(st,e)))
                          for ev in ('mem_read','mem_write')]
                ended = True
                continue
        elif imports.get(pc)=='_bzero':
            p,length = integer(s,s.regs.x0),integer(s,s.regs.x1)
            require(0<length<=1600,'FORS zero extent')
            wrbytes(s,p,c.BVV(0,8*length))
            return_call(s)
        elif pc in env.stubs:
            env.library(s)
        else:
            require(any(a<=pc<b for a,b in allowed),f'unexpected FORS routine {pc:x}')
            nxt = env.project.factory.successors(s)
            require(len(nxt.flat_successors)==1 and not nxt.unconstrained_successors,f'unresolved FORS branch {pc:x}')
            s, = nxt.flat_successors
    require(s.addr==resume and ended and not c.Solver().satisfiable(extra_constraints=[
        *entry_constraints,~c.And(*s.solver.constraints)]),'incomplete or restricted FORS return')
    for ev,bp in guards:
        s.inspect.remove_breakpoint(ev,bp=bp)
    agrees(s,load(s,out,n),root,'FORS recovery root')
    agrees(s,s.regs.sp,stack,'FORS recovery stack')
    for j,v in enumerate(abi,18):
        agrees(s,getattr(s.regs,f'x{j}'),v,'FORS recovery preserved register')
    for j,v in enumerate(vec,8):
        agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'FORS recovery preserved SIMD')
    return s,load(s,out,n)
