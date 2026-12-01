"""Replay PoolGuard's healthy native return and the builder's join call edge."""

from pathlib import Path
import runpy


HERE = Path(__file__).parent
INTEL = runpy.run_path(str(HERE/'publication_x86.py'))
POWER = runpy.run_path(str(HERE/'publication_powerpc.py'))
require = runpy.run_path(str(HERE/'publication_scalar_xmss.py'))['require']
check_descriptor = runpy.run_path(str(HERE/'publication_scalar_digest.py'))['check_descriptor']

copy_out = runpy.run_path(str(HERE/'publication_scalar_builder_copy.py'))['replay']

GUARD, POOL = 0x26000,0x27000
MERGE = {False:{16:0x7dc,24:0x8ae,32:0x8c6}, True:{16:0x868,24:0x938,32:0x948}}


def name_of(obj):
    (name,) = [name for name in obj.symbols if name.startswith('_R')
               and '9PoolGuard' in name and name.endswith('4Drop4drop')]
    return name


class HealthyJoin:
    def configure(self,power,observations):
        self.power_join = power
        self.pending = list(observations)
        self.observed = None
        self.published = []
        self.waits = 0
        self.released = False
        self.recorded_cr = False
        self.acquired = False
        self.saved_cr = {bit: bool(bit%2) for bit in range(8,20)}
        if power:
            self.cr.update(self.saved_cr)

    def observe(self):
        require(self.pending and not self.published and (not self.power_join or self.observed is None or self.acquired),
                'healthy join reads the outstanding count after release or without its acquire')
        self.observed = self.pending.pop(0)
        self.acquired = not self.power_join  # i686 acquire load under TSO
        return self.observed

    def field(self,address,size):
        if (address,size) == (GUARD,8 if self.power_join else 4):
            return POOL
        require((address,size) == (POOL+(56 if self.power_join else 36),8 if self.power_join else 4),
                'healthy join reads an unrelated guard field')
        return self.observe()

    def publish(self,address,size,value):
        scrub,busy = (40,80) if self.power_join else (20,52)
        expected = [(POOL+scrub,2),(POOL+busy,0)]
        index = len(self.published)
        require(self.observed == 0 and not self.pending and self.acquired and size == 1
                and index < len(expected) and expected[index] == (address,value)
                and (index == 0 or not self.power_join or self.released),
                'healthy join changes the scrub clear, busy release or ordering')
        self.published.append((address,value))

    def returned(self):
        require(self.observed == 0 and self.acquired and len(self.published) == 2
                and (not self.power_join or self.recorded_cr and self.released
                     and all(self.cr.get(k) == v for k,v in self.saved_cr.items())),
                'healthy join returns without releasing the retired pool')


class IntelJoin(HealthyJoin,INTEL['Machine']):
    def load(self,address,size):
        return self.field(address,size) if address >= GUARD else super().load(address,size)

    def store(self,address,size,value):
        if address >= GUARD:
            self.publish(address,size,value)
        else:
            super().store(address,size,value)


class PowerJoin(HealthyJoin,POWER['Machine']):
    def read(self,address,size):
        return self.field(address,size) if address >= GUARD else super().read(address,size)

    def write(self,address,size,value):
        if address >= GUARD:
            self.publish(address,size,value)
        else:
            super().write(address,size,value)


def check(objdump,path,obj,target):
    symbol = name_of(obj)
    power = obj.order == 'big'
    arch = POWER if power else INTEL
    if power:
        check_descriptor(obj,symbol)
    else:
        require(obj.symbols[symbol] == obj.symbols['.text.'+symbol] and obj.symbols[symbol][1] == 0,
                'healthy join changes the i686 ABI entry')
    native = arch['decode'](objdump,path,symbol,*(['.text.'] if power else []))
    code,refs = native
    section,_ = obj.symbols['.text.'+symbol]
    cases = ((0,),(2,0),(254,0),(254,252,0))

    def run(instructions,observations):
        if power:
            machine = PowerJoin(0)
            machine.regs[3] = GUARD
        else:
            machine = IntelJoin(target)
            machine.stack.update((INTEL['STACK']+i,b) for i,b in enumerate(GUARD.to_bytes(4,'little')))
        machine.configure(power,observations)
        saved_condition = sum(int(value)<<(31-bit) for bit,value in machine.saved_cr.items())
        high_toc = None

        def step(pc,nxt,op,args):
            nonlocal high_toc
            if not power:
                if op == 'pause':
                    require(not args and machine.observed >= 2 and not machine.published,
                            'healthy join spins after observing retirement')
                    machine.waits += 1
                    return True
                if op == 'xorl' and args[0] == args[1]:
                    machine.write(args[0],4,0)
                    machine.flags = True,False
                    return True
                return False
            relocations = obj.code_relocations(section,pc,nxt)
            if relocations:
                ((at,ref),) = relocations
                require(at == pc+2 and ref.symbol == '.toc', 'healthy join uses a different spin TOC input')
                number,offset = obj.symbols[ref.symbol]
                offset += ref.addend
                (data,) = obj.relocations[number][offset]
                require(data.kind == 'R_PPC64_ADDR64' and not data.addend
                        and data.symbol.endswith('9panicking11panic_count18GLOBAL_PANIC_COUNT'),
                        'healthy join accesses a different lazily used panic count')
                if op == 'addis':
                    require(ref.kind == 'R_PPC64_TOC16_HA' and args[1:] == ['2','0'],
                            'healthy join changes the high TOC operand')
                    high_toc = args[0],offset
                    machine.put(args[0],'panic-count TOC base')
                else:
                    require(op == 'ld' and ref.kind == 'R_PPC64_TOC16_LO_DS' and high_toc is not None
                            and args[1] == f'0({high_toc[0]})' and offset == high_toc[1]
                            and machine.get(high_toc[0]) == 'panic-count TOC base',
                            'healthy join changes the low TOC operand')
                    machine.put(args[0],0x28000)
            elif op == 'mfcr':
                machine.put(args[0],saved_condition)
            elif op == 'mtocrf':
                require(args[0] == '32' and machine.get(args[1]) == saved_condition,
                        'healthy join changes the saved nonvolatile condition field')
                machine.recorded_cr = True
            elif op == 'ld' and machine.address(args[1]) == POOL+56:
                machine.put(args[0],machine.observe())
                machine.flag_load = args[0]
            elif op == 'isync':
                require(machine.flag_load is not None and not machine.acquired and machine.load_branch == pc-4,
                        'healthy join loses the dependent acquire')
                machine.acquired = True
            elif op == 'lwsync':
                require(machine.published == [(POOL+40,2)] and not machine.released,
                        'healthy join uses a different release barrier')
                machine.released = True
            else:
                return False
            return True

        machine.run((instructions,refs),step)
        machine.returned()
        registers = machine.regs if power else machine.registers
        require(all(registers[reg] == value for reg,value in machine.saved.items())
                and (machine.link == 'return' if power else machine.waits == len(observations)-1),
                'healthy join changes its caller frame or spin count')
    for observations in cases:
        run(code,observations)

    expected = ('stb',['4','80(28)']) if power else ('movb',['$0x0','0x34(%edi)'])
    (release,) = [pc for pc,step in code.items() if step == expected]
    changed = dict(code)
    changed[release] = ('stb',['4','81(28)']) if power else ('movb',['$0x0','0x35(%edi)'])
    try:
        run(changed,(0,))
    except ValueError as error:
        require('busy release' in str(error), 'healthy join rejects a changed release for an unrelated reason')
    else:
        raise ValueError('healthy join accepts a release to the wrong byte')
    print(f'{target}: checked {len(cases)} healthy native pool joins and rejected a changed release byte',flush=True)
    return symbol


def caller(dispatch,obj,section,code,ends,refs,entry):
    state = dispatch.state
    word = state.word
    guard_name = name_of(obj)
    guard_called = False

    def normal_return(next_pc,stack):
        state.clear_volatile()
        if state.power:
            low,high = stack.offset+8,stack.offset+112
            state.stack = {at:item for at,item in state.stack.items() if at+item[0] <= low or high <= at}
            state.byte_stack = {at:byte for at,byte in state.byte_stack.items() if not low <= at < high}
            state.link = dispatch.pointer('local return',next_pc)
            state.cr_bits.clear()
            state.carry = None
        else:
            state.flags = None,None

    # The caller closure has completed its own normal work before Drop.
    normal_return(entry,state.base)
    pc = entry
    for _ in range(16):
        if pc == MERGE[state.power][state.width]:
            require(guard_called == dispatch.claimed and state.regs[state.sp] == state.base,
                    'chunk caller reaches copy-out without its required join or frame')
            vec = state.base+(336 if state.power else 0x70 if state.width == 16 else 0x94)
            leaves = 1<<state.height
            chunk = max(4,leaves//(4*dispatch.effective))
            count = (leaves+chunk-1)//chunk
            if state.power:
                expected = [('ld',['6','352(1)']),('ld',['3','344(1)']),('sldi',['4','6','5']),
                            ('cmpldi',['6','0']),('ld',['5','336(1)'])]
                registers = ('5','3','6')
            else:
                expected = [('movl',[f'{vec.offset-state.base.offset+d:#x}(%esp)',reg])
                            for d,reg in ((8,'%ecx'),(4,'%esi'),(0,'%eax'))]
                registers = ('ax','si','cx')
            for instruction in expected:
                require(not refs[pc] and code[pc] == instruction,
                        'chunk caller changes the slot-iterator loads')
                op,args = code[pc]
                (state.pstep if state.power else state.xstep)(op,args)
                pc = ends[pc]
            require(tuple(state.regs[reg] for reg in registers)
                    == (count,dispatch.pointer('chunk slots'),count),
                    'chunk caller changes the prepared slot Vec at copy-out')
            if dispatch.copy_fault is not None:
                position,flag,cleanup = dispatch.copy_fault
                fault = (0,count//2,count-1)[position],flag,cleanup
                require(copy_out(dispatch,obj,section,code,ends,refs,pc,chunk,count,normal_return,
                                 dispatch.iterator_drop,fault=fault) is None,
                        'injected chunk fault reaches the parent loop')
            elif dispatch.after_copy is not None:
                parent,prefix = copy_out(dispatch,obj,section,code,ends,refs,pc,chunk,count,normal_return,
                                         dispatch.iterator_drop)
                dispatch.after_copy(state,parent,prefix)
            return
        op,args = code[pc]
        nxt = ends[pc]
        try:
            if refs[pc]:
                ((at,ref),) = refs[pc]
                stack = state.regs[state.sp]
                require(dispatch.claimed and not guard_called and ref.symbol == guard_name and not ref.addend,
                        'chunk caller invokes a different join or repeats Drop')
                if state.power:
                    guard = state.regs['3']
                    require(op == 'bl' and at == pc and nxt == pc+4 and args == [hex(pc)]
                            and ref.kind == 'R_PPC64_REL24' and obj.word(section,pc,4) == 0x48000001
                            and code[nxt] == ('nop',[]) and stack == state.base
                            and state.regs['2'] == state.saved['2'] and guard == state.base+368,
                            'chunk caller changes the ELFv1 join frame or guard argument')
                else:
                    guard = state.read(stack,4)
                    require(op == 'calll' and at == pc+1 and nxt == pc+5 and args == [hex(pc+1)]
                            and ref.kind == 'R_386_PLT32' and obj.word(section,pc,1) == 0xe8
                            and obj.word(section,at,4,signed=True) == -4 and stack == state.base+(-16)
                            and state.regs['bx'] == dispatch.pointer('GOT')
                            and guard == state.base+(0x10 if state.width == 16 else 0x60),
                            'chunk caller changes the i686 join frame or guard argument')
                require(state.read(guard,word) == dispatch.pool,
                        'chunk caller joins a different claimed pool')
                # The normal Drop contract grants the ordered completed slot view.
                normal_return(nxt,stack)
                guard_called = True
            elif op in ('jmp','b'):
                nxt = int(args[0],16)
            else:
                (state.pstep if state.power else state.xstep)(op,args)
        except (ValueError,KeyError,TypeError,AttributeError) as error:
            raise ValueError(f'builder join at {pc:#x} {op} {args}: {error}') from error
        pc = nxt
    raise ValueError('chunk caller does not reach the copy-out boundary')
