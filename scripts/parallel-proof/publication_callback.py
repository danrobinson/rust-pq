"""Check native Once callback copies with distinct symbolic bytes in every input position."""

import runpy
from pathlib import Path


HERE = Path(__file__).resolve().parent
ARM = runpy.run_path(str(HERE / 'publication_aarch64.py'))
INTEL = runpy.run_path(str(HERE / 'publication_x86.py'))
POWER = runpy.run_path(str(HERE / 'publication_powerpc.py'))

ARG, CAPTURE, OPTION, CELL, COMPLETION = range(0x21000,0x26000,0x1000)


class Payload:
    def setup(self,target,width):
        self.count = width
        self.pointer = 4 if target.startswith('i686-') else 8
        self.order = 'big' if target.startswith('powerpc64-') else 'little'
        apple = target.endswith('apple-darwin')
        state = 8 if apple else 4
        self.dst = CELL + (8 if apple and width==24 else 0)
        flag = CELL if self.dst != CELL else CELL+width
        self.input = tuple(f'byte-{i}' for i in range(width))
        self.data = {flag+i:b for i,b in enumerate((1).to_bytes(state,self.order))}
        self.data[OPTION] = 1
        self.data.update((OPTION+1+i,b) for i,b in enumerate(self.input))
        for address,value in ((ARG,CAPTURE),(CAPTURE,OPTION),(CAPTURE+self.pointer,self.dst)):
            self.data.update((address+i,b) for i,b in enumerate(value.to_bytes(self.pointer,self.order)))
        self.original = dict(self.data)
        self.written = set()
        self.payload_stores = []
        self.instructions = []
        self.store_sites = []

    def instruction(self, pc, following, op, args):
        self.current = (op, args)
        self.pc = pc
        # Unrecognized intervening instructions invalidate every symbolic
        # register. A PowerPC immediate write kills only its destination.
        self.instructions.append([('kill', args[0])] if op == 'li' else [('clear',)])

    def transfer(self, direction, start, size):
        op, args = self.current
        group = self.instructions[-1]
        if group == [('clear',)]:
            group.clear()
        if op in ('movq', 'movsd', 'movups'):
            reg = args[1] if direction == 'load' else args[0]
            expected = {'movq': 8, 'movsd': 8, 'movups': 16}[op]
            if not reg.startswith('%') or size != expected:
                raise ValueError('invalid x86 payload register or transfer width')
        elif (direction, op) in (('load', 'ldur'), ('store', 'str'), ('store', 'stp')):
            reg = args[len(group)] if op == 'stp' else args[0]
            if reg[0] not in ('q','x') or size != (16 if reg.startswith('q') else 8):
                raise ValueError('invalid AArch64 payload register or transfer width')
        elif (direction, op) in (('load', 'ldx'), ('store', 'std')) and size == 8:
            reg = args[0]
        else:
            raise ValueError(f'unsupported payload transfer {op} {args}')
        if direction == 'store':
            self.store_sites.append((self.pc, len(group)))
        group.append((direction, reg, range(start, start+size)))

    def read_field(self,address,size):
        if address < ARG:
            return self.stack_read(address,size)
        if address >= COMPLETION:
            raise ValueError('callback read the supplied completion state')
        if OPTION < address <= OPTION+1+self.count-size:
            self.transfer('load', address-OPTION-1, size)
        data = tuple(self.data[address+i] for i in range(size))
        return int.from_bytes(bytes(data),self.order) if all(isinstance(b,int) for b in data) else data

    def write_field(self,address,size,value):
        if address < ARG:
            self.stack_write(address,size,value)
            return
        if isinstance(value,int):
            value = tuple(value.to_bytes(size,self.order))
        allowed = ((address,size,value) in ((CAPTURE,self.pointer,(0,)*self.pointer),(OPTION,1,(0,)))
                   or self.dst <= address <= self.dst+self.count-size)
        locations = set(range(address,address+size))
        if not allowed or len(value)!=size or locations & self.written:
            raise ValueError('callback wrote outside its capture, option tag or payload')
        if self.dst <= address <= self.dst+self.count-size:
            start = address-self.dst
            self.transfer('store', start, size)
            if tuple(value) != self.input[start:start+size]:
                raise ValueError('native payload store changed the source byte at its destination offset')
            self.payload_stores.append([(start+i, self.input.index(byte)) for i, byte in enumerate(value)])
        self.written.update(locations)
        self.data.update(zip(range(address,address+size),value))

    def check_payload(self):
        expected = dict(self.original)
        expected.update((CAPTURE+i,0) for i in range(self.pointer))
        expected[OPTION] = 0
        expected.update((self.dst+i,b) for i,b in enumerate(self.input))
        if self.data != expected or self.events:
            raise ValueError('native callback did not copy the original payload and preserve the flag')


class ArmCallback(Payload, ARM['Machine']):
    stack_read = ARM['Machine'].load
    stack_write = ARM['Machine'].store
    load = Payload.read_field
    store = Payload.write_field


class IntelCallback(Payload, INTEL['Machine']):
    stack_read = INTEL['Machine'].load
    stack_write = INTEL['Machine'].store
    load = Payload.read_field
    store = Payload.write_field


class PowerCallback(Payload, POWER['Machine']):
    stack_read = POWER['Machine'].read
    stack_write = POWER['Machine'].write
    read = Payload.read_field
    write = Payload.write_field


def check(objdump,target,symbol,obj,width):
    apple = target.endswith('apple-darwin')
    if target.startswith('aarch64-'):
        native = ARM['decode'](objdump,obj,('_' if apple else '')+symbol)
        machine = ArmCallback(apple,1,0)
        machine.registers.update(x0=ARG,x1=COMPLETION,x2='incoming-x2',x3='incoming-x3')
        machine.setup(target,width)
        machine.run(native,{},intercept=machine.instruction)
        if any(machine.read(reg)!=value for reg,value in machine.saved.items()):
            raise ValueError('Arm callback did not preserve its caller state')
    elif target.startswith(('x86_64-','i686-')):
        native = INTEL['decode'](objdump,obj,('_' if apple else '')+symbol)
        machine = IntelCallback(target)
        if machine.word==4:
            for i in range(8,16):
                del machine.stack[INTEL['STACK']+i]
            for i,val in enumerate((ARG,COMPLETION)):
                machine.stack.update((INTEL['STACK']+4*i+j,b) for j,b in enumerate(val.to_bytes(4,'little')))
        else:
            first,second = ('cx','dx') if machine.windows else ('di','si')
            for reg in (('r8','r9') if machine.windows else ('dx','cx')):
                machine.registers[reg] = tuple(f'incoming-{reg}.{i}' for i in range(8))
            machine.put(first,8,ARG)
            machine.put(second,8,COMPLETION)
        machine.setup(target,width)
        machine.run(native,intercept=machine.instruction)
        if any(machine.registers[reg]!=value for reg,value in machine.saved.items()):
            raise ValueError('Intel callback did not preserve its caller state')
    else:
        native = POWER['decode'](objdump,obj,symbol,'.text.')
        machine = PowerCallback(0)
        machine.regs.update({3:ARG,4:COMPLETION,5:'incoming-r5',6:'incoming-r6'})
        machine.setup(target,width)
        machine.run(native,intercept=machine.instruction)
        if machine.link!='return' or any(machine.regs[reg]!=value for reg,value in machine.saved.items()):
            raise ValueError('PowerPC64 callback did not preserve its caller state')
    machine.check_payload()
    return machine.payload_stores, [event for group in machine.instructions for event in group], machine.store_sites


def coverage(width, replay, linked_word=None):
    stores, instructions, sites = replay
    def encode_rows(rows):
        # Explicit bounds make an out-of-range operand fail elaboration.
        def pair(dest, src):
            return f'(⟨{dest},by decide⟩,⟨{src},by decide⟩)'
        return '[' + ','.join('[' + ','.join(pair(*p) for p in row) + ']' for row in rows) + ']'

    def check_program(rows, result):
        return f'example : checkOperands (width:={width}) {encode_rows(rows)} = {result} := by decide'

    wrong = [list(row) for row in stores]
    dest, src = wrong[0][0]
    wrong[0][0] = (dest, (src+1) % width)
    register_ids = {}
    code = []
    for op, *args in instructions:
        item = '.' + op
        if args:
            item += ' ' + str(register_ids.setdefault(args[0], len(register_ids)))
        if len(args) == 2:
            item += ' [' + ','.join(f'⟨{lane},by decide⟩' for lane in args[1]) + ']'
        code.append(item)
    program = '[' + ','.join(code) + ']'
    expected = encode_rows(stores)
    first_store = next(i for i, item in enumerate(code) if item.startswith('.store '))
    killed = '[' + ','.join(code[:first_store] + ['.clear'] + code[first_store:]) + ']'
    run = f'transfers (width:={width}) id '
    checks = [check_program(stores, 'true'), check_program(stores[:-1], 'false'), check_program(wrong, 'false'),
            f'example : accepts (width:={width}) {program} = true := by decide',
            f'example : {run}{program} (fun _ => none) = some {expected} := by decide',
            f'example : {run}{killed} (fun _ => none) = none := by decide']
    if linked_word is not None:
        rows = [(site, linked_word(site[0])) for site in sites]
        # Retain the real store registers and alter the displacement.
        # STR X/Q scale an imm12 at bit 10; STP Q scales an imm7 at bit 15.
        site, word = rows[0]
        delta = 1 << (15 if word >> 22 == 0xad000000 >> 22 else 10)
        displaced = [(site, word ^ delta), *rows[1:]]
        checks.extend([
            f'example : armSites (width:={width}) {program} {rows} = true := by decide',
            f'example : armSites (width:={width}) {program} {displaced} = false := by decide',
            f'example : checkSites {sites} (decodedOperands (width:={width}) {program}) = true := by decide',
            f'example : checkSites {sites[:-1]} (decodedOperands (width:={width}) {program}) = false := by decide',
        ])
    return checks
