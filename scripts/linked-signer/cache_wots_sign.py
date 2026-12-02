"""Replay the cached eight-lane WOTS signature driver for arbitrary ordered chain IDs."""
import angr
import claripy as c
from cell_drop import prove
from driver import clobber_scratch
from image import require


def address_bytes(native,typ,ident,step):
    return c.Concat(native.get_bytes(8,4).reversed,c.BVV(0,32),native.get_bytes(0,8).reversed,
                    typ,native.get_bytes(16,4).reversed,ident,c.BVV(step,32))


def secret_input(public,native,ident,secret):
    from wots_chains import padded
    return padded(c.Concat(public,address_bytes(native,c.BVV(5,32),ident,0),secret))


def chain_endpoint(env,public,native,ident,digit,value):
    from wots_chains import padded
    typ = native.get_bytes(12,4).reversed
    endpoint = value
    for step in range(15):
        data = c.Concat(public,address_bytes(native,typ,ident,step),value)
        value = env.packed_lanes.apply(padded(data)).get_bytes(0,env.n)
        endpoint = c.If(c.UGT(digit,step),value,endpoint)
    return endpoint


def signature_bytes(env,public,secret,native,digits):
    """Specialize the checked rank stores to each original chain identifier."""
    require(len(digits)==2*env.n+3,'incomplete WOTS digit slice')
    values = []
    for id_,digit in enumerate(digits):
        ident = c.BVV(id_,32)
        initial = env.packed_lanes.apply(secret_input(public,native,ident,secret)).get_bytes(0,env.n)
        values.append(chain_endpoint(env,public,native,ident,digit,initial))
    return c.Concat(*values)


def verify(env,layout=None):
    from cache_chain_loop import verify as verify_chains
    from cache_packed_hash import run as run_hash
    from signer_inventory import import_stubs
    from wots_order import prove as prove_order
    project,image,n = env.project,env.image,env.n
    from capstone import Cs,CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN
    count = 2*n+3
    pc,words = image.function(f'4simd9wots_signKj{n:x}_EB8_'.encode(),b'5cache9shake_ops')
    decoder = Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    names = {a:name for name,a in image.symbols}
    def instructions(at,ws):
        return {i.address:i for i in decoder.disasm(image.read(b'__text',at,4*len(ws)),at)}
    code = instructions(pc,words)
    if layout is None:
        layout = tuple(0x70000000+i*0x10000 for i in range(8))
    sp,sk,pk,addr,ds,heap,result,stop = layout
    live = sorted(((sk,sk+n),(pk,pk+n),(addr,addr+28),(ds,ds+4*count),
                   (heap,heap+n*count),(result,result+24)))
    require(all(0<=lo<hi<=2**64 for lo,hi in live) and
            all(a[1]<=b[0] for a,b in zip(live,live[1:])),'aliased WOTS caller layout')
    bottom = sp
    def observe_sp(current):
        nonlocal bottom
        require(0<=current<=sp and current%16==0,'invalid WOTS stack depth or alignment')
        if current<bottom:
            require(all(hi<=current or sp<=lo for lo,hi in live),'WOTS private frame overlaps caller data')
            bottom = current
    s = project.factory.blank_state(addr=pc,add_options={
        angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
    s.regs.sp,s.regs.x30 = sp,stop
    s.regs.x0,s.regs.x1,s.regs.x2,s.regs.x3,s.regs.x4,s.regs.x8 = sk,pk,addr,ds,count,result
    secrets,public = [c.BVS(k,8*n) for k in ('SK_seed','PK_seed')]
    native = c.BVS('adrs',224)
    for a,v in ((sk,secrets),(pk,public),(addr,native)):
        s.memory.store(a,v,endness='Iend_BE')
    ids = [c.BVS('ordered_id',7).zero_extend(57) for _ in range(count)]
    for i in ids:
        s.solver.add(c.ULT(i,count))
    digits = [c.BVS('digit',4).zero_extend(28) for _ in ids]
    # Pure loads from the same arbitrary digit index have the same value.
    # Model each occurrence separately: the proof holds even before specializing
    # these symbols to the values of one consistent digit array.
    at = 0
    active = []
    written = 0
    ends = []
    digest_reads = 0
    ordered = allocated = False
    step_end = None
    phases = []
    chain_frames = {}
    domain = tuple(s.solver.constraints)
    abi = [(f'x{i}',getattr(s.regs,f'x{i}')) for i in range(18,31)]
    preserved = [getattr(s.regs,f'q{i}')[63:0] for i in range(8,16)]
    def number(t,v):
        require(v.concrete,'unresolved WOTS stack pointer')
        return v.concrete_value
    def stack(t,arg,size):
        a = number(t,getattr(t.regs,f'x{arg}'))
        require(number(t,t.regs.sp)<=a and a+size<=sp,'WOTS temporary outside live frame')
        return a
    def read(t,a,size,end='Iend_LE'):
        return t.memory.load(a,size,endness=end,inspect=False)
    def store(t,a,v,end='Iend_LE'):
        t.memory.store(a,v,endness=end,inspect=False)
    def access(t,kind):
        nonlocal digest_reads,written
        a,size = getattr(t.inspect,kind+'_address'),getattr(t.inspect,kind+'_length')
        if a.concrete:
            p = a.concrete_value
            ranges = [(number(t,t.regs.sp),sp),(result,result+24)]
            if kind=='mem_read':
                ranges += [(sk,sk+n),(pk,pk+n),(addr,addr+28)]
            require(any(lo<=p and p+size<=hi for lo,hi in ranges),'cached WOTS access outside input and frame')
            return
        if kind=='mem_read':
            require(step_end is not None and digest_reads<8 and size==4,'unexpected symbolic WOTS digit load')
            rank = active[digest_reads]
            prove(t,a==ds+ids[rank]*4,'cached WOTS loaded another chain digit')
            p = ds+digest_reads*4
            store(t,p,digits[rank])
            digest_reads += 1
        else:
            # Rust scatters one digest at a time, in logical batch order.
            index = written//n
            offset = written%n
            require(index<len(ends) and offset+size<=n,'unexpected WOTS signature store')
            rank = active[index]
            prove(t,a==heap+ids[rank]*n+offset,'cached WOTS wrote the wrong signature offset')
            v = t.inspect.mem_write_expr
            expect = ends[index].get_bytes(offset,size)
            if t.inspect.mem_write_endness=='Iend_LE':
                expect = expect.reversed
            prove(t,v==expect,'cached WOTS wrote a different chain endpoint')
            written += size
            p = heap+rank*n+offset
        setattr(t.inspect,kind+'_address',c.BVV(p,64))
    def watch(t):
        return [(kind,t.inspect.b(kind,when=angr.BP_BEFORE,action=lambda st,k=kind:access(st,k)))
                for kind in ('mem_read','mem_write')]
    guards = watch(s)
    imports = import_stubs(image,env.path)
    for _ in range(5000):
        observe_sp(number(s,s.regs.sp))
        if s.addr==stop:
            break
        if s.addr==step_end:
            require(digest_reads==8,'missing WOTS digit lookup')
            step_end = None
        i = code[s.addr]
        if i.mnemonic!='bl':
            nxt = project.factory.successors(s,num_inst=1)
            require(len(nxt.flat_successors)==1 and not nxt.unconstrained_successors,
                    'unresolved eight-lane WOTS control flow')
            s, = nxt.flat_successors
            continue
        callee = i.operands[0].imm
        name = names[callee]
        resume = i.address+4
        if name.endswith(b'4simd11chain_order'):
            require(not ordered,'duplicate WOTS ordering')
            prove(s,c.And(s.regs.x0==ds,s.regs.x1==count),'incorrect WOTS ordering arguments')
            p = stack(s,8,67*8)
            entry = env.fun(b'4simd11chain_order',b'5cache9shake_ops')
            require(entry[0]==callee,'mismatched WOTS order image')
            observe_sp(number(s,s.regs.sp)-176)
            require(prove_order(env,env.path,entry,stack=number(s,s.regs.sp),
                                digits=ds,result=p,resume=resume)==67,'incomplete WOTS ordering')
            # The order helper owns its frame and zeroes the complete 67-word table.
            store(s,number(s,s.regs.sp)-176,c.BVS('retired_order_frame',176*8))
            store(s,p,c.BVV(0,67*64))
            for k,v in enumerate(ids):
                store(s,p+8*k,v)
            ordered = True
        elif name.endswith(b'___rust_no_alloc_shim_is_unstable_v2'):
            pass
        elif name.endswith(b'___rust_alloc_zeroed'):
            require(ordered and not allocated,'unexpected signature allocation')
            prove(s,c.And(s.regs.x0==count*n,s.regs.x1==1),'incorrect WOTS signature layout')
            allocated = True
        elif b'4simd7secretsK' in name:
            require(not phases or phases==['secrets','digits','chains'],'incorrect previous WOTS batch')
            require(allocated and at<count and written==len(ends)*n,'missing WOTS scatter')
            phases = ['secrets']
            written = 0
            ends = []
            active = [min(at+j,count-1) for j in range(8)]
            first = 6 if n==16 else 4
            if n==16:
                prove(s,c.And(c.Concat(s.regs.x1.reversed,s.regs.x2.reversed)==public,
                              c.Concat(s.regs.x3.reversed,s.regs.x4.reversed)==secrets),
                      'incorrect packed WOTS seeds')
            else:
                prove(s,c.And(s.regs.x1==pk,s.regs.x2==sk),'incorrect WOTS seeds')
            prove(s,getattr(s.regs,f'x{first-1}')==addr,'incorrect WOTS secret address')
            p = stack(s,first,64)
            for j,k in enumerate(active):
                prove(s,read(s,p+8*j,8)==ids[k],'incorrect ordered chain ID')
            inputs = [secret_input(public,native,ids[k][31:0],secrets) for k in active]
            outputs = [env.packed_lanes.apply(v) for v in inputs]
            sec = c.Concat(*(v.get_bytes(0,n) for v in outputs))
            body = env.fun(f'4simd7secretsKj{n:x}_EB8_'.encode(),b'5cache9shake_ops')
            header = env.fun(f'4simd6headerKj{n:x}_EB8_'.encode(),b'5cache9shake_ops')
            for event,bp in guards:
                s.inspect.remove_breakpoint(event,bp=bp)
            s.regs.pc,s.regs.x30 = callee,resume
            s = run_hash(project,image,imports,n,'secrets',s,body,header,env.permute,inputs,outputs,observe_sp,env.packed_lanes.frame)
            guards = watch(s)
            continue
        elif b'4simd9wots_sign' in name and b'7try_map' in name:
            require(phases==['secrets'],'unexpected WOTS digit gather')
            phases.append('digits')
            prove(s,c.And(s.regs.x1==ds,s.regs.x2==count),'incorrect WOTS digit slice')
            _,ws = image.function(name,b'4core')
            code.update(instructions(callee,ws))
            step_end,digest_reads = resume,0
            s.regs.x30,s.regs.pc = resume,callee
            continue
        elif b'4simd6chainsK' in name:
            require(phases==['secrets','digits'],'unexpected WOTS chain invocation')
            phases.append('chains')
            first = 4 if n==16 else 3
            if n==16:
                prove(s,c.Concat(s.regs.x1.reversed,s.regs.x2.reversed)==public,'incorrect packed chain seed')
            else:
                prove(s,s.regs.x1==pk,'incorrect chain seed')
            prove(s,getattr(s.regs,f'x{first-1}')==addr,'incorrect chain address')
            p = stack(s,first,64)
            begin,end = [stack(s,j,32) for j in (first+2,first+3)]
            prove(s,read(s,stack(s,first+1,n*8),n*8,'Iend_BE')==sec,'lost WOTS chain secrets')
            for j,k in enumerate(active):
                prove(s,c.And(read(s,p+j*8,8)==ids[k],read(s,begin+j*4,4)==0,read(s,end+j*4,4)==digits[k]),
                      'incorrect WOTS chain ID, start or endpoint')
            chain_layout = (number(s,s.regs.sp),pk,addr,p,stack(s,first+1,n*8),begin,end,
                            stack(s,0,n*8),resume)
            if chain_layout not in chain_frames:
                chain_frames[chain_layout] = verify_chains(image,n,imports,layout=chain_layout,env=env)
            floor = chain_frames[chain_layout]
            observe_sp(floor)
            store(s,floor,c.BVS('retired_chain_frame',8*(chain_layout[0]-floor)))
            values = []
            for lane,k in enumerate(active):
                values.append(chain_endpoint(env,public,native,ids[k][31:0],digits[k],sec.get_bytes(lane*n,n)))
                store(s,begin+4*lane,digits[k])
            store(s,stack(s,0,8*n),c.Concat(*values),'Iend_BE')
            ends = values[:min(8,count-at)]
            at += len(ends)
        else:
            raise ValueError('unexpected cached WOTS call '+repr(name))
        clobber_scratch(s)
        s.regs.pc,s.regs.x30 = resume,resume
        if name.endswith(b'___rust_alloc_zeroed'):
            s.regs.x0 = heap
    require(s.addr==stop and at==count and written==len(ends)*n,'incomplete WOTS return')
    universal = c.Solver()
    universal.add(domain)
    require(not universal.satisfiable(extra_constraints=[~c.And(*s.solver.constraints)]),
            'cached WOTS replay restricted the input domain')
    prove(s,c.And(*(getattr(s.regs,f'q{i}')[63:0]==v for i,v in enumerate(preserved,8)),
                  read(s,result,8)==n*count,read(s,result+8,8)==heap,read(s,result+16,8)==n*count,
                  s.regs.sp==sp,*(getattr(s.regs,r)==v for r,v in abi)),'incorrect cached WOTS return')
    return bottom
