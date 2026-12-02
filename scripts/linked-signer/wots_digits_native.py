"""Check WOTS digit writers in the linked AArch64 cached signer."""
import angr
import claripy as c
import arm_vector_ir
from image import require
from cell_drop import prove


def check_stack_digits(project,entry,width):
    s = project.factory.blank_state(addr=entry,add_options={
        angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
    msg,out = c.BVS('message_ptr',64),c.BVS('digits_ptr',64)
    s.regs.x0,s.regs.x1,s.regs.x30 = out,msg,0x73000000
    data = c.BVS('message_bytes',width*8)
    s.memory.store(0x71000000,data,endness='Iend_BE')
    def access(t,event):
        address,n = getattr(t.inspect,event+'_address'),getattr(t.inspect,event+'_length')
        source,target,size = (msg,0x71000000,width) if event=='mem_read' else (out,0x72000000,67*4)
        off = c.simplify(address-source)
        require(off.concrete and off.concrete_value+n<=size,'SHA-2 WOTS digit access outside arguments')
        setattr(t.inspect,event+'_address',c.BVV(target+off.concrete_value,64))
    for event in ('mem_read','mem_write'):
        s.inspect.b(event,when=angr.BP_BEFORE,action=lambda t,e=event:access(t,e))
    for _ in range(256):
        if s.addr==0x73000000:
            break
        succ = project.factory.successors(s,num_inst=1)
        require(len(succ.flat_successors)==1 and not succ.unconstrained_successors,
                'unresolved branch in stack WOTS digit computation')
        s, = succ.flat_successors
    require(s.addr==0x73000000,'stack WOTS digit writer failed to return')
    check_values(s,data,width,0x72000000)


def check_vector_checksum(s,data):
    # Lift the pairwise 16-bit lane sums into the scalar 32-bit ring.
    # Each lift is checked independently before polynomial normalization.
    import z3
    native = c.simplify(s.regs.w8)
    replacements = {}
    for term in native.children_asts():
        if term.op != 'Concat' or term.size() != 32 or len(term.args) != 2:
            continue
        high, low = term.args
        if not high.concrete or high.concrete_value != 0 or low.op != '__add__':
            continue
        widened = sum(c.ZeroExt(high.size(),arg) for arg in low.args)
        prove(s,term==widened,'WOTS checksum lane overflow')
        replacements[term.hash()] = widened
    lifted = c.replace_dict(native,replacements)
    expected = 30*32-sum(c.ZeroExt(28,data[i+3:i]) for i in range(0,256,4))
    difference = c.backends.z3.convert(lifted-expected)
    require(z3.is_bv_value(value := z3.simplify(difference,som=True)) and value.as_long()==0,
            'incorrect vector WOTS checksum polynomial')
    return expected


def check_values(s,data,width,table,entries=67,*,digit_sum=None):
    digits = [c.ZeroExt(28,data.get_bytes(i,1)[hi:hi-3]) for i in range(width) for hi in (7,3)]
    checksum = 30*width-(sum(digits) if digit_sum is None else digit_sum)
    expected = digits+[c.LShR(checksum,8)&15,c.LShR(checksum,4)&15,checksum&15]
    for i in range(entries):
        actual = s.memory.load(table+4*i,4,endness='Iend_LE',inspect=False)
        prove(s,actual==(expected[i] if i<len(expected) else 0),'incorrect WOTS message or checksum digit')
    return expected


def check_vector_digits(project,entry,code,names):
    from output_reserve import volatile_return
    width = 32
    sp = 0x70000000
    s = project.factory.blank_state(addr=entry,add_options={
        angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
    data = c.BVS('simd_message',width*8)
    msg,sk,seed,adrs,result,buf = [c.BVS(n,64) for n in ('message','sk','seed','adrs','result','allocated')]
    s.regs.sp,s.regs.x0,s.regs.x1,s.regs.x2,s.regs.x3,s.regs.x8 = sp,msg,sk,seed,adrs,result
    s.regs.x30 = 0x73000000
    s.memory.store(0x71000000,data,endness='Iend_BE')
    def access(t,event):
        addr,size = getattr(t.inspect,event+'_address'),getattr(t.inspect,event+'_length')
        if addr.concrete:
            require(sp-0x150<=addr.concrete_value and addr.concrete_value+size<=sp,
                    'WOTS vector digit writer escaped its frame')
        else:
            base,scratch,extent = (msg,0x71000000,32) if event=='mem_read' else (result,0x72000000,24)
            off = c.simplify(addr-base)
            require(off.concrete and off.concrete_value+size<=extent,'invalid WOTS vector argument access')
            setattr(t.inspect,event+'_address',c.BVV(scratch+off.concrete_value,64))
    for event in ('mem_read','mem_write'):
        s.inspect.b(event,when=angr.BP_BEFORE,action=lambda t,e=event:access(t,e))
    s.solver.add(buf!=0)
    signed = False
    for _ in range(160):
        if s.addr==0x73000000:
            break
        i = code[s.addr]
        if i.mnemonic=='ubfx' and i.op_str.endswith('#8, #4'):
            s.regs.w8 = check_vector_checksum(s,data)
        if i.mnemonic=='bl':
            name = names[i.operands[0].imm]
            if name.endswith(b'___rust_alloc_zeroed'):
                prove(s,c.And(s.regs.x0==67*32,s.regs.x1==1),'incorrect SHA-256 WOTS allocation')
                volatile_return(s,i.address+4)
                s.regs.x0 = buf
            elif b'___rust_no_alloc_shim_is_unstable' in name:
                volatile_return(s,i.address+4)
            else:
                require(b'15wots_sign_fusedKj20_' in name and not signed,'unexpected SHA-256 WOTS primitive')
                prove(s,c.And(s.regs.x0==seed+96,s.regs.x1==sk,s.regs.x2==adrs,s.regs.x4==67,
                              s.regs.x5==buf,s.regs.x6==67*32),'incorrect SHA-256 fused WOTS arguments')
                table = s.regs.x3
                require(table.concrete and sp-0x150<=table.concrete_value and table.concrete_value+67*4<=sp,
                        'vector WOTS digit table not within frame')
                check_values(s,data,width,table.concrete_value)
                signed = True
                volatile_return(s,i.address+4)
        else:
            children = project.factory.successors(s,num_inst=1)
            require(len(children.flat_successors)==1 and not children.unconstrained_successors,
                    'unresolved SHA-256 WOTS vector branch')
            s, = children.flat_successors
    require(signed and s.addr==0x73000000,'SHA-256 WOTS wrapper failed to return')
    words = [s.memory.load(0x72000000+8*j,8,endness='Iend_LE',inspect=False) for j in range(3)]
    prove(s,c.And(words[0]==67*32,words[1]==buf,words[2]==67*32),'incorrect returned SHA-256 WOTS vector')


def check_digest_functions(project,image,memcpy):
    from capstone import Cs,CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN
    from driver import Driver
    from wots_digits import verify_body
    from struct import pack
    names = {a:n for n,a in image.symbols}
    def address(test):
        pc, = [pc for pc,name in names.items() if test(name)]
        return pc
    hooks = {
        memcpy:'copy',
        address(lambda n:n.endswith(b'___rust_dealloc')):'free',
        address(lambda n:b'11RawVecInnerp' in n and b'do_reserve_and_handle' in n and n.endswith(b'6slhdsa')):'reserve',
        address(lambda n:b'6RawVecmE8grow_one' in n and n.endswith(b'6slhdsa')):'grow',
    }
    decoder = Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    for row in ((16,30,63,7,9,12,14),(24,39,63,7,9,14,17),(32,47,64,8,8,14,22)):
        n = row[0]
        # WOTS digits take only message and result pointers. The shared
        # replay harness also requires an FIPS geometry for its ABI storage.
        section,size,_ = image.sections[b'__const']
        at = image.read(b'__const',section,size).find(pack('<QQIIIII',*row))
        require(at>=0,'missing parameter geometry in cached signer image')
        verify_body(image,n,Driver(row,section+at,'slh_sign_internal','shake'),hooks)
        if n<32:
            pc,_ = image.function(f'17wots_digits_stackKj{n:x}_EB6_'.encode(),b'4wots3arm')
            check_stack_digits(project,pc,n)
        else:
            pc,words = image.function(b'4wots3arm4signKj20_EB6_',b'6slhdsa')
            code = {i.address:i for i in decoder.disasm(image.read(b'__text',pc,len(words)*4),pc)}
            check_vector_digits(project,pc,code,names)
    return code,names


def replay_digits(env,s,entry,message,heap,*,move_on_growth=True):
    """Run the public caller's WOTS digit writer and its actual Vec growth path."""
    from driver import load_blocks,store_blocks
    from wots_chains import agrees,integer,load,return_call,unsigned
    n,count = env.n,2*env.n+3
    stack,resume = integer(s,s.regs.sp),integer(s,s.regs.lr)
    stack_writer = entry!=env.fun(f'4wots11wots_digitsKj{n:x}_EB4_'.encode(),b'6slhdsa')[0]
    if stack_writer:
        require(n<32 and entry==env.fun(f'17wots_digits_stackKj{n:x}_EB6_'.encode(),b'4wots3arm')[0],
                'unexpected stack digit writer')
    source,output = [integer(s,v) for v in ((s.regs.x1,s.regs.x0) if stack_writer else (s.regs.x0,s.regs.x8))]
    agrees(s,load(s,source,n),message,'linked digit writer received a different message')
    allowed = []
    stops = set()
    for name,pc in env.image.symbols:
        if pc==entry or (not stack_writer and name.endswith(b'6slhdsa') and
            any(tag in name for tag in (b'11RawVecInnerpE7reserve21do_reserve_and_handle',
                                        b'6RawVecmE8grow_one',b'11RawVecInner11finish_grow'))):
            _,words = env.image.function(name,b'')
            allowed.append((pc,pc+4*len(words)))
            if not stack_writer and pc==entry:
                j, = [i for i,w in enumerate(words) if w==0x4b081128]
                stops.add(pc+4*j)
    if not stack_writer:
        allowed.append(env.fun(b'6slhdsa4util7base_2b',b'6slhdsa'))
    calls = {env.fun(suffix,b'___rustc')[0]:kind for kind,suffix in
             [('alloc',b'___rust_alloc'),('realloc',b'___rust_realloc'),('free',b'___rust_dealloc'),
              ('shim',b'___rust_no_alloc_shim_is_unstable_v2')]}
    calls.update(env.stubs)
    regs = [(name,getattr(s.regs,name)) for name in
            (*(f'x{i}' for i in range(18,31)),*(f'd{i}' for i in range(8,16)))]
    domain = tuple(s.solver.constraints)
    live = {}
    bound_sum = actual_sum = None
    def access(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        size = integer(st,size)
        regions = [(integer(st,st.regs.sp),stack),(output,output+(67*4 if stack_writer else 24))]
        regions.extend((p,p+length) for p,length in live.items())
        if event=='mem_read':
            const,extent = env.const
            regions.extend(((source,source+n),(const,const+extent)))
        require(any(lo<=at and at+size<=hi for lo,hi in regions),'WOTS digit writer escaped live storage')
    guards = [(ev,s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:access(st,e)))
              for ev in ('mem_read','mem_write')]
    require(s.addr==entry,'incorrect WOTS digit entry')
    for _ in range(1500):
        if s.addr==resume:
            break
        if s.addr in stops:
            from wots_digits import check_digit_sum
            digits = [message[i+3:i].zero_extend(28) for i in range(8*n-4,-1,-4)]
            check_digit_sum(s.regs.w8,digits)
            require(bound_sum is None,'duplicate WOTS checksum sum')
            actual_sum = sum(digits)
            bound_sum = c.BVS('checked_WOTS_sum',32)
            s.regs.w8 = bound_sum
        kind = calls.get(s.addr)
        if kind is None:
            require(any(lo<=s.addr<hi for lo,hi in allowed),'unexpected callee in WOTS digit writer')
            nx = env.project.factory.successors(s,extra_stop_points=stops)
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'ambiguous WOTS digit control')
            s, = nx.flat_successors
            continue
        result = None
        if kind=='alloc':
            length = integer(s,s.regs.x0)
            agrees(s,s.regs.x1,4,'WOTS digits allocation alignment')
            require(0<length<=1024 and len(live)<2,'unexpected WOTS digit allocation')
            result = next(at for at in (heap,heap+1024,heap+2048) if at not in live)
            live[result] = length
        elif kind=='realloc':
            result = integer(s,s.regs.x0)
            require(result in live,'WOTS digits resized an unknown allocation')
            agrees(s,s.regs.x1,live[result],'WOTS digit realloc size')
            agrees(s,s.regs.x2,4,'WOTS digit realloc alignment')
            length = integer(s,s.regs.x3)
            require(live[result]<length<=1024,'invalid WOTS digit growth')
            if move_on_growth:
                old = result
                result = next(at for at in (heap,heap+1024,heap+2048) if at not in live)
                saved = load_blocks(s,old,live[old])
                live[result] = length
                store_blocks(s,result,saved)
                del live[old]
            else:
                live[result] = length
        elif kind=='memcpy':
            result,src,length = [integer(s,getattr(s.regs,f'x{i}')) for i in range(3)]
            require(length==12 and src in live and any(p<=result and result+length<=p+sz and p!=src
                    for p,sz in live.items()),'invalid WOTS checksum append')
            store_blocks(s,result,load_blocks(s,src,length))
        elif kind=='free':
            at = integer(s,s.regs.x0)
            require(at in live,'WOTS digit release of unowned buffer')
            agrees(s,s.regs.x1,live.pop(at),'WOTS digit release size')
            agrees(s,s.regs.x2,4,'WOTS digit release alignment')
        else:
            require(kind=='shim','unexpected WOTS digit import')
        return_call(s,result)
    require(s.addr==resume,'WOTS digit writer failed to return')
    for ev,bp in guards:
        s.inspect.remove_breakpoint(ev,bp=bp)
    if stack_writer:
        ptr,capacity,entries = output,67,67
        require(not live,'stack WOTS digits allocated')
    else:
        ptr,capacity = integer(s,unsigned(s,output+8)),integer(s,unsigned(s,output))
        require(live=={ptr:capacity*4} and capacity>=count,'wrong WOTS digits allocation on return')
        agrees(s,unsigned(s,output+16),count,'wrong WOTS digit length')
        entries = count
    expected = check_values(s,message,n,ptr,entries,digit_sum=bound_sum)
    if not stack_writer:
        require(bound_sum is not None and all(not (q.variables & bound_sum.variables) for q in s.solver.constraints),
                'WOTS digit writer restricted the checked sum')
        # The native words equal these projections for every sum. Specialize
        # that equality to the register value checked before checksum encoding.
        for i in range(2*n,count):
            digit = c.replace(expected[i],bound_sum,actual_sum)
            s.memory.store(ptr+4*i,digit,endness='Iend_LE')
    for name,val in regs:
        agrees(s,getattr(s.regs,name),val,'digit writer changed '+name)
    agrees(s,s.regs.sp,stack,'WOTS digit return frame')
    require(not c.Solver().satisfiable(extra_constraints=[*domain,~c.And(*s.solver.constraints)]),
            'restricted WOTS digit inputs')
    return s,ptr,capacity
