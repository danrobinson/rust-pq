"""Replay scalar SHAKE builder copy-out and its defensive failures."""

from pathlib import Path
import runpy


HERE = Path(__file__).parent
require = runpy.run_path(str(HERE/'publication_scalar_xmss.py'))['require']
PARENT_ENTRY = {False: {16: 0x1ba, 24: 0x269, 32: 0x27a},
                True: {16: 0x1cc, 24: 0x28c, 32: 0x280}}
MISSING = b'all leaf chunks completed'
BOUNDS = '5slice5index16slice_index_fail'
PANIC_FMT = '9panicking9panic_fmt'


def replay(dispatch,obj,section,code,ends,refs,entry,chunk,count,normal_return,iterator_drop,*,fault=None):
    state = dispatch.state
    power,width,word = state.power,state.width,state.word
    leaves = 1<<state.height
    tree = dispatch.pointer('builder tree')
    slots = dispatch.pointer('chunk slots')
    stride = 4*word
    slot_end = slots+count*stride
    iterator = state.base+(368 if power else 0x10 if width == 16 else 0x60)
    parent = PARENT_ENTRY[power][width]
    drop,checked_capacities = iterator_drop
    require(count in checked_capacities, 'copy-out lacks a checked iterator destructor for this capacity')
    prefix = []
    freed = 0
    destroyed = False
    fields = set()
    original_read,original_store = state.read,state.store
    fault_index,fault_flag,cleanup = fault if fault is not None else (None,0,None)
    # A complete fault fixture owns a Vec whose length exceeds the leaf
    # slice. Its capacity differs from its length so cleanup must use capacity.
    def oversized():
        return freed == fault_index and fault_flag == 0

    def length():
        if oversized():
            return leaves-freed*chunk+1
        return min(chunk,leaves-freed*chunk)

    def capacity():
        return length()+2 if oversized() else length()

    def buffer():
        return dispatch.pointer(f'joined chunk buffer {freed}')

    def read(address,size):
        if address.region != slots.region:
            if not power and address.region == 'stack' and size == 4:
                data = state.stack.get(address.offset)
                if data is None or data[0] != 4:
                    octets = tuple(state.byte_stack.get(address.offset+i) for i in range(4))
                    first = octets[0]
                    if isinstance(first,tuple) and isinstance(first[0],dispatch.pointer):
                        require(octets == tuple((first[0],i) for i in range(4)),
                                'copy-out reads a malformed saved Vec pointer')
                        return first[0]
            return original_read(address,size)
        index,offset = divmod(address.offset,stride)
        require(index == freed < count and size == 8 and offset < stride and offset%8 == 0,
                'copy-out reads outside the next completed slot')
        require(offset not in fields, 'copy-out repeats a read of the current slot')
        fields.add(offset)
        flag = fault_flag if index == fault_index else 0
        if power:
            # Only the high word contains the POWER Once state. Vary the padding.
            return (capacity(),buffer(),length(),(flag<<32)|0xa55a0000|index)[offset//8]
        first_word = tuple((buffer(),i) for i in range(4)) if offset else tuple(flag.to_bytes(4,'little'))
        return first_word+tuple((length() if offset else capacity()).to_bytes(4,'little'))

    def store(address,size,value):
        require(address.region == 'stack', 'copy-out writes outside the frame without memcpy')
        original_store(address,size,value)

    def call(pc,nxt,op,args):
        nonlocal freed,destroyed
        ((at,ref),) = refs[pc]
        stack = state.regs[state.sp]
        bounds = ref.symbol.endswith(BOUNDS)
        missing = ref.symbol.endswith('6option13expect_failed')
        running = ref.symbol.endswith(PANIC_FMT)
        arg_count = 4 if bounds else 3
        is_drop = ref.symbol in obj.symbols and obj.symbols[drop] == (
            obj.symbols[ref.symbol][0],obj.symbols[ref.symbol][1]+ref.addend)
        if power:
            require(op == 'bl' and at == pc and nxt == pc+4 and args == [hex(pc)]
                    and ref.kind == 'R_PPC64_REL24' and obj.word(section,pc,4) == 0x48000001
                    and state.regs['2'] == state.saved['2'] and stack == state.base
                    and (is_drop or code[nxt] == ('nop',[])),
                    'copy-out changes the ELFv1 call frame')
            values = tuple(state.regs.get(str(reg)) for reg in range(3,3+arg_count))
        else:
            require(op == 'calll' and at == pc+1 and nxt == pc+5 and args == [hex(pc+1)]
                    and ref.kind == ('R_386_PC32' if is_drop else 'R_386_PLT32') and not ref.addend
                    and obj.word(section,pc,1) == 0xe8 and obj.word(section,at,4,signed=True) == -4
                    and state.regs['bx'] == dispatch.pointer('GOT')
                    and stack == state.base+(0 if is_drop else -16) and (stack.offset+12)%16 == 0,
                    'copy-out changes the i686 call frame')
            values = ((state.regs.get('cx'),) if is_drop else
                      tuple(read(stack+i*word,word) for i in range(arg_count)))
        result = None
        if missing or bounds or running:
            require(cleanup is not None and freed == fault_index and not destroyed and bounds == oversized()
                    and running == (fault_flag == 1) and fields == set(range(0,stride,8))
                    and not ref.addend and len(prefix) == freed*chunk*width,
                    'copy-out raises the chunk error with a different live prefix')
            if bounds:
                location = (dispatch.pointer('panic metadata')+2952 if power else
                            dispatch.pointer('chunk bounds location'))
                require(values == (freed*chunk,leaves+1,leaves,location),
                        'copy-out raises a different chunk bounds error')
            elif running:
                metadata = dispatch.pointer('panic metadata')
                expected = ((metadata+8662,121,metadata+6120) if power else
                            (dispatch.pointer('running-cell message'),121,dispatch.pointer('running-cell location')))
                require(values == expected,'copy-out passes a different running-cell panic')
            elif power:
                (storage,) = {r.symbol for entries in refs.values() for _,r in entries
                              if r.kind == 'R_PPC64_TOC16_LO' and not r.addend
                              and r.symbol.startswith('.data.rel.ro..L_MergedGlobals')}
                number,origin = obj.symbols[storage]
                require(obj.word(number,origin+7104,len(MISSING)).to_bytes(len(MISSING),'big') == MISSING,
                        'copy-out uses a different missing-slot message')
                metadata = dispatch.pointer('panic metadata')
                require(values == (metadata+7104,len(MISSING),metadata+2928),
                        'copy-out passes a different PowerPC64 missing-slot message')
            else:
                require(values == (dispatch.pointer('missing-slot message'),len(MISSING),
                                   dispatch.pointer('missing-slot location')),
                        'copy-out passes a different i686 missing-slot message')
            require(tuple(read(iterator+i*word,word) for i in range(5))
                    == (slots,slots+(freed+1)*stride,count,slot_end,freed+1),
                    'copy-out does not advance past the extracted slot')
            suffix = tuple((0,min(chunk,leaves-i*chunk)) for i in range(freed+1,count))
            cleanup(state,pc,count,suffix,owned_batch=(buffer(),capacity()) if bounds else None,
                    running_cell=running)
            return True
        if is_drop:
            require(not destroyed and freed == count and not fields and values[0] == iterator
                    and tuple(read(iterator+i*word,word) for i in range(5))
                    == (slots,slot_end,count,slot_end,count),
                    'copy-out drops a different iterator or leaves unconsumed slots')
            destroyed = True
        else:
            require(not destroyed and not ref.addend and freed < count and freed != fault_index,
                    'copy-out calls an external routine after consuming the slots')
            start = freed*chunk
            size = length()*width
            require(size > 0 and fields == set(range(0,stride,8)), 'copy-out loses fields of the live chunk Vec')
            if ref.symbol == 'memcpy':
                require(values == (tree+start*width,buffer(),size) and len(prefix) == start*width,
                        'copy-out passes a different source, destination or byte count to memcpy')
                prefix.extend(('chunk WOTS leaf',leaf,i) for leaf in range(start,start+length()) for i in range(width))
                result = values[0]
            else:
                require(ref.symbol.endswith('7___rustc14___rust_dealloc') and values == (buffer(),size,1)
                        and len(prefix) == start*width+size,
                        'copy-out passes a different layout to deallocation or frees before memcpy')
                freed += 1
                fields.clear()
        normal_return(nxt,stack)
        if result is not None:
            state.regs['3' if power else 'ax'] = result

    state.read,state.store = read,store
    pc = entry
    try:
        for _ in range(80*(count+1)):
            if pc == parent:
                require(destroyed and len(prefix) == leaves*width and state.regs[state.sp] == state.base,
                        'copy-out enters the parent loop with an incomplete leaf prefix')
                return pc,prefix
            op,args = code[pc]
            nxt = ends[pc]
            try:
                if refs[pc]:
                    if not power and fault is not None and op == 'leal':
                        ((at,ref),) = refs[pc]
                        require(at == pc+2 and ref.kind == 'R_386_GOTOFF' and not ref.addend
                                and state.xaddr(args[0]) == dispatch.pointer('GOT'),
                                'copy-out changes the i686 missing-slot metadata relocation')
                        number,offset = obj.symbols[ref.symbol]
                        offset += obj.word(section,at,4,signed=True)
                        if oversized():
                            require(ref.symbol == '.data.rel.ro..Lalloc_7ec08a0e5743f7020eac0703b666a556'
                                    and 0 <= offset <= obj.sections[number].size-word,
                                    'copy-out loads different chunk bounds metadata')
                            role = 'chunk bounds location'
                        elif fault_flag == 1:
                            roles = {'.rodata..Lalloc_a931397211c33a1c8fe0d17838460834':'running-cell message',
                                     '.data.rel.ro..Lalloc_975d1dd55364fee981dac82e6320877f':'running-cell location'}
                            require(ref.symbol in roles and 0 <= offset <= obj.sections[number].size-word,
                                    'copy-out loads different running-cell panic metadata')
                            role = roles[ref.symbol]
                        elif ref.symbol.startswith('.rodata.') and obj.word(number,offset,len(MISSING)).to_bytes(len(MISSING),'little') == MISSING:
                            role = 'missing-slot message'
                        else:
                            require(ref.symbol.startswith('.data.rel.ro.') and 0 <= offset <= obj.sections[number].size-word,
                                    'copy-out loads unrelated i686 missing-slot metadata')
                            role = 'missing-slot location'
                        state.regs[args[1][2:]] = dispatch.pointer(role)
                    elif call(pc,nxt,op,args):
                        return None
                elif op in ('b','jmp'):
                    nxt = int(args[0],16)
                elif op in ('bt','bt-','bf'):
                    bit = int(args[0])
                    value = state.cr_bits[bit] if bit in state.cr_bits else state.comparison_bit(bit)
                    if value == op.startswith('bt'):
                        nxt = int(args[1],16)
                elif op in ('je','jne','jb','ja'):
                    if state.branch_taken(op):
                        nxt = int(args[0],16)
                elif op == 'cmplwi':
                    field,left,right = args if len(args) == 3 else ('0',*args)
                    state.compare[int(field)] = state.regs[left] & 0xffffffff,int(right)
                else:
                    (state.pstep if power else state.xstep)(op,args)
            except (ValueError,KeyError,TypeError,AttributeError) as error:
                raise ValueError(f'builder copy-out at {pc:#x} {op} {args}: {error}') from error
            pc = nxt
    finally:
        state.read,state.store = original_read,original_store
    raise ValueError('builder copy-out does not reach the parent loop')
