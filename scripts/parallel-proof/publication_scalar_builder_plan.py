"""Replay scalar SHAKE chunk planning, slot initialization, and closure capture."""

from pathlib import Path
import runpy


require = runpy.run_path(str(Path(__file__).with_name('publication_scalar_xmss.py')))['require']


def allocate(state,obj,section,pc,end,op,args,refs,count,calls,slots):
    ((at,ref),) = refs
    sp = state.regs[state.sp]
    pointer = type(sp)
    if state.power:
        require(op == 'bl' and args == [hex(pc)] and end == pc+4 and at == pc
                and ref.kind == 'R_PPC64_REL24' and obj.word(section,pc,4) == 0x48000001
                and state.regs['2'] == state.saved['2'] and sp == state.base,
                'chunk plan changes its PowerPC64 allocation call')
    else:
        require(op == 'calll' and args == [hex(pc+1)] and end == pc+5 and at == pc+1
                and ref.kind == 'R_386_PLT32' and obj.word(section,pc,1) == 0xe8
                and obj.word(section,at,4,signed=True) == -4 and state.regs['bx'] == pointer('GOT')
                and sp in (state.base,state.base+(-16)) and (sp.offset+12)%16 == 0,
                'chunk plan changes its i686 allocation call')
    require(ref.addend == 0, 'chunk plan changes the allocation addend')
    returned = None
    if ref.symbol.endswith('35___rust_no_alloc_shim_is_unstable_v2'):
        require(not calls and sp == state.base, 'chunk plan changes the allocation shim')
        calls.append('shim')
    else:
        require(ref.symbol.endswith('12___rust_alloc') and calls == ['shim'],
                'chunk plan calls a different slot allocator')
        stride,alignment,flag = (32,8,24) if state.power else (16,4,0)
        if state.power:
            request = state.regs['3'],state.regs['4']
        else:
            require(sp == state.base+(-16), 'chunk plan misplaces the i686 allocation arguments')
            request = state.read(sp,4),state.read(sp+4,4)
        require(request == (count*stride,alignment), 'chunk plan allocates a different slot extent')
        state.slot_flags = {i*stride+flag for i in range(count)}
        calls.append('alloc')
        returned = slots
    if state.power:
        state.return_from_call(end,returned)
    else:
        state.clear_volatile()
        state.flags = None,None
        state.sign = state.overflow = None
        if returned is not None:
            state.regs['ax'] = returned


def power_step(state,op,args):
    if op == 'divdu':
        dst,lhs,rhs = args
        require(state.regs[rhs] > 0, 'chunk plan divides by zero')
        state.regs[dst] = state.regs[lhs]//state.regs[rhs]
    elif op == 'cmpldi' and state.regs[args[0]] == type(state.base)('chunk slots'):
        require(args[1] == '0', 'chunk plan compares its allocation with a non-null value')
        state.compare[0] = (1,0)
    elif op == 'stwu':
        src,dest = args
        address = state.paddr(dest)
        require(address.region == 'chunk slots', 'chunk plan updates a different slot cursor')
        state.store(address,4,state.regs[src])
        state.regs[dest.split('(')[1][:-1]] = address
    else:
        state.pstep(op,args)


def intel_step(state,op,args):
    if op == 'leal' and args[0] in ('(,%esi,4)','(,%ebp,4)'):
        src = args[0].split(',')[1][2:]
        state.regs[args[1][2:]] = 4*state.regs[src] % 2**32
    elif op == 'divl':
        divisor = state.xread(args[0],4)
        require(isinstance(divisor,int) and divisor > 0, 'chunk plan divides by zero')
        number = (state.regs['dx'] << 32)+state.regs['ax']
        quotient,remainder = divmod(number,divisor)
        require(quotient < 2**32, 'chunk plan triggers division overflow')
        state.regs['ax'],state.regs['dx'] = quotient,remainder
        state.flags = None,None
    elif op == 'testl' and args[0] == args[1] and state.xread(args[0],4) == type(state.base)('chunk slots'):
        state.flags = False,False
    else:
        state.xstep(op,args)


def verify_capture(state,chunk,count,slots):
    # The closure references the ticket, Vec, chunk size, leaf count and address.
    if state.power:
        closure = 448
        ticket,vec,step,leaves,address = 360,336,328,320,288
    elif state.width == 16:
        closure = 0xc0
        ticket,vec,step,leaves,address = 0xac,0x70,0x30,0x6c,0x40
    else:
        closure = 0xd0
        ticket,vec,step,leaves,address = 0xbc,0x94,0x5c,0x90,0x20
    word = state.word
    base = state.base
    pointer = type(base)
    sk,pk = pointer('secret seed'),pointer('public seed')

    def fields(at,n):
        return tuple(state.read(base+at+i*word,word) for i in range(n))

    require(fields(vec,3) == (count,slots,count) and fields(ticket,1) == (0,)
            and fields(step,1) == (chunk,) and fields(leaves,1) == (1 << state.height,),
            'chunk plan captures a different slot Vec, ticket or geometry')
    require(fields(closure,7) == (base+ticket,base+vec,base+step,base+leaves,sk,pk,base+address),
            'chunk plan changes a captured reference or seed')
    # The first 12 bytes are the scalar layout of the tree and layer words.
    tree = tuple(('tree address',i) for i in range(8))
    layer = tuple(('layer',i) for i in range(4))
    prefix = tree+layer if state.power else tree[::-1]+layer[::-1]
    require(state.bytes_at(base+address,28) == prefix+(0,)*16,
            'chunk plan changes the captured base address')


def pool_boundary(state,obj,section,pc,code,ends,refs):
    (name,) = [name for name in obj.symbols if name.startswith('_R') and name.endswith('4pool4POOL')]
    at,pool = obj.symbols[name]
    ((site,ref),) = refs[pc]
    number,offset = obj.symbols[ref.symbol]
    if state.power:
        ((low_site,low),) = refs[ends[pc]]
        require(code[pc] == ('addis',['3','2','0']) and ref.kind == 'R_PPC64_TOC16_HA'
                and site == pc+2 and low_site == pc+6
                and code[ends[pc]] == ('lwz',['3','0(3)'])
                and (low.symbol,low.addend,low.kind) == (ref.symbol,ref.addend,'R_PPC64_TOC16_LO')
                and number == at and offset+ref.addend == pool+0x58,
                'chunk plan does not lead to the PowerPC64 pool state load')
    else:
        op,args = code[pc]
        addend = obj.word(section,site,4,signed=True)
        require(op == 'movl' and ref.kind == 'R_386_GOTOFF' and site == pc+2 and not ref.addend
                and number == at and offset+addend == pool+0x38
                and state.xaddr(args[0]) == type(state.base)('GOT')+addend and args[1] == '%eax',
                'chunk plan does not lead to the i686 pool state load')


def replay(state,start,obj,section,code,ends,refs,*,handoff=None,claim=None):
    leaves = 1 << state.height
    workers = min(state.threads,leaves//4)
    chunk = max(4,leaves//(4*workers))
    count = (leaves+chunk-1)//chunk
    slots = type(state.base)('chunk slots')
    calls = []
    pc = start
    for _ in range(180+6*count):
        op,args = code[pc]
        nxt = ends[pc]
        try:
            if refs[pc] and op in ('bl','calll'):
                allocate(state,obj,section,pc,nxt,op,args,refs[pc],count,calls,slots)
            elif refs[pc]:
                require(calls == ['shim','alloc'] and state.slot_flags == set(),
                        'chunk plan reaches global pool state before initializing every slot')
                pool_boundary(state,obj,section,pc,code,ends,refs)
                verify_capture(state,chunk,count,slots)
                if claim is not None:
                    claim(state)
                if handoff is not None:
                    handoff(state,pc,obj,section,code,ends,refs)
                return count
            elif op in ('b','jmp'):
                nxt = int(args[0],16)
            elif op.startswith(('bt','bf')):
                bit = int(args[0])
                flag = state.cr_bits.pop(bit) if bit in state.cr_bits else state.comparison_bit(bit)
                if flag == op.startswith('bt'):
                    nxt = int(args[1],16)
            elif op == 'jbe':
                zero,carry = state.flags
                require(zero is not None and carry is not None, 'chunk plan branches on unknown flags')
                if zero or carry:
                    nxt = int(args[0],16)
            elif op.startswith('j'):
                if state.branch_taken(op):
                    nxt = int(args[0],16)
            else:
                (power_step if state.power else intel_step)(state,op,args)
        except (ValueError, KeyError, TypeError) as error:
            raise ValueError(f'chunk plan width {state.width}, hp {state.height}, threads {state.threads} '
                             f'at {pc:#x} {op} {args}: {error}') from error
        pc = nxt
    raise ValueError('chunk plan did not reach the global pool after filling slots')
