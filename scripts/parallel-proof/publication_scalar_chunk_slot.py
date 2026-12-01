"""Bind a filled scalar chunk to its incomplete slot and Vec initializer."""

from pathlib import Path
import runpy


HERE = Path(__file__).parent
require = runpy.run_path(str(HERE/'publication_scalar_xmss.py'))['require']
SLOT_SHIFT = {False:{16:0x175,24:0x1f4,32:0x201}, True:{16:0x178,24:0x214,32:0x200}}


def replay(stage,obj,section,code,ends,refs,entry_pc,initializer,recurrent):
    state = stage.state
    slot = stage.pointer('chunk slot allocation',(state.ticket-1)*(32 if state.power else 16))
    flag = slot+(24 if state.power else 0)
    observed = acquired = called = False
    input_read = state.read
    copied = {}

    def read(address,size):
        nonlocal observed
        if address.region != slot.region:
            return input_read(address,size)
        require(address == flag and size == 4 and not observed, 'chunk publication reads a different slot flag')
        observed = True
        return 3

    state.read = read
    pc = entry_pc
    for _ in range(36):
        if pc == recurrent:
            require(called and state.regs[state.sp] == stage.frame,
                    'chunk publication reaches the recurrent claim without consuming its Vec')
            state.read = input_read
            state.store = stage.stack_store
            return
        op,args = code[pc]
        nxt = ends[pc]
        try:
            if refs[pc]:
                ((at,ref),) = refs[pc]
                idx,origin = obj.symbols[ref.symbol]
                require((idx,origin+ref.addend) == initializer.entry and observed and not called,
                        'chunk publication calls a different slot initializer')
                stack = state.regs[state.sp]
                if state.power:
                    cell,option = state.regs['3'],state.regs['4']
                    require(op == 'bl' and at == pc and nxt == pc+4 and args == [hex(pc)]
                            and ref.kind == 'R_PPC64_REL24' and obj.word(section,pc,4) == 0x48000001
                            and state.regs['2'] == state.saved['2'] and stack.offset%16 == 0 and acquired,
                            'chunk publication changes the ELFv1 initializer call or acquire')
                else:
                    cell,option = state.regs['cx'],state.regs['dx']
                    require(op == 'calll' and at == pc+1 and nxt == pc+5 and args == [hex(pc+1)]
                            and ref.kind == 'R_386_PC32' and not ref.addend and obj.word(section,pc,1) == 0xe8
                            and obj.word(section,at,4,signed=True) == -4 and (stack.offset+12)%16 == 0
                            and state.regs['bx'] == stage.pointer('GOT'),
                            'chunk publication changes the i686 initializer call')
                require(stack == stage.frame and cell == slot and option.region == 'stack'
                        and option.offset%state.word == 0
                        and stack.offset+(112 if state.power else 0) <= option.offset <= -3*state.word
                        and tuple(state.read(option+i*state.word,state.word) for i in range(3))
                        == (stage.length,stage.buffer,stage.length),
                        'chunk publication passes a different slot, capacity, allocation or length')
                # Compose the checked native wrapper and transfer with the
                # uncontended Once backend of the same release object.
                state.clear_volatile()
                copied.clear()
                if state.power:
                    low,high = stack.offset+8,stack.offset+112
                    state.stack = {at:item for at,item in state.stack.items() if at+item[0] <= low or high <= at}
                    state.byte_stack = {at:byte for at,byte in state.byte_stack.items() if not low <= at < high}
                    state.link = stage.pointer('local return',nxt)
                stage.stack_store(option,state.word,initializer.consumed(stage.length))
                stage.zero = stage.carry = stage.sign = stage.overflow = None
                stage.condition.clear()
                called = True
            elif op == 'isync':
                require(state.power and observed and not acquired and code[pc-4] == ('bf-',['30',hex(pc)])
                        and code[pc-8] == ('cmpd',['7','4','4']) and state.regs['4'] == 3,
                        'chunk publication changes the dependent acquire sequence')
                acquired = True
            elif op in ('jmp','b'):
                nxt = int(args[0],16)
            elif op in ('bt','bf','bf-'):
                if stage.bit(int(args[0])) == op.startswith('bt'):
                    nxt = int(args[1],16)
            elif op in ('je','jne'):
                require(stage.zero is not None, 'chunk publication branches on an unresolved flag')
                if stage.zero == (op == 'je'):
                    nxt = int(args[0],16)
            elif op == 'movsd' and not state.power:
                # Preserve the pointer lane when LLVM copies the first two
                # Vec words together as a single 64-bit bitwise move.
                src,dest = args
                if dest.startswith('%xmm'):
                    source = state.xaddr(src)
                    copied[dest] = tuple(state.read(source+i,4) for i in (0,4))
                else:
                    address = state.xaddr(dest)
                    for i,value in enumerate(copied[src]):
                        stage.stack_store(address+4*i,4,value)
            else:
                (stage.power if state.power else stage.intel)(op,args)
        except (ValueError,KeyError,TypeError,AttributeError) as error:
            raise ValueError(f'chunk slot at {pc:#x} {op} {args}: {error}') from error
        pc = nxt
    raise ValueError('chunk publication does not return to the recurrent claim')


def mutation(state,code):
    pc = SLOT_SHIFT[state.power][state.width]
    op,args = code[pc]
    if state.power:
        require(op == 'sldi' and args[-1] == '5', 'chunk publication lacks its native slot stride')
        return pc,(op,[*args[:-1],'4'])
    require(op == 'shll' and args == ['$0x4','%edx'], 'chunk publication lacks its native slot stride')
    return pc,(op,['$0x3','%edx'])
