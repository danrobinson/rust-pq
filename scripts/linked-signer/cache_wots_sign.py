"""Replay the cached eight-lane WOTS signature driver for arbitrary ordered chain IDs."""
import angr
import claripy as c
from cell_drop import prove
from driver import clobber_scratch
from image import require


def verify(project,image,n):
    from capstone import Cs,CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN
    count = 2*n+3
    pc,words = image.function(f'4simd9wots_signKj{n:x}_EB8_'.encode(),b'5cache9shake_ops')
    decoder = Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    names = {a:name for name,a in image.symbols}
    def instructions(at,ws):
        return {i.address:i for i in decoder.disasm(image.read(b'__text',at,4*len(ws)),at)}
    code = instructions(pc,words)
    sp,sk,pk,addr,ds,heap,result,stop = [0x70000000+i*0x10000 for i in range(8)]
    s = project.factory.blank_state(addr=pc,add_options={
        angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
    s.regs.sp,s.regs.x30 = sp,stop
    s.regs.x0,s.regs.x1,s.regs.x2,s.regs.x3,s.regs.x4,s.regs.x8 = sk,pk,addr,ds,count,result
    secrets,public = [c.BVS(k,8*n) for k in ('SK_seed','PK_seed')]
    for a,v in ((sk,secrets),(pk,public),(addr,c.BVS('adrs',224))):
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
    for kind in ('mem_read','mem_write'):
        s.inspect.b(kind,when=angr.BP_BEFORE,action=lambda t,k=kind:access(t,k))
    for _ in range(5000):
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
            sec = c.BVS('eight_secrets',8*8*n)
            store(s,stack(s,0,8*n),sec,'Iend_BE')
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
            values = [c.BVS('chain_output',8*n) for j in range(8)]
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
