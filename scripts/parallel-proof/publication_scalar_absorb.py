"""Replay native scalar Sponge absorption and finalization."""

from dataclasses import dataclass
from pathlib import Path
import re
import runpy


RUNTIME = runpy.run_path(str(Path(__file__).with_name('publication_scalar_xmss.py')))
Machine, Pointer, require = (RUNTIME[k] for k in ('Machine', 'Pointer', 'require'))
RETURN = Pointer('return address')
RATE = 136


def state_symbols(block):
    return tuple(frozenset((('state', block, i),)) for i in range(200))


class SpongeReplay(Machine):
    power_frame = 192
    buffer_region = 'input'

    def __init__(self, obj, position, length):
        super().__init__(obj, 0, {('1' if obj.order == 'big' else 'sp'): 0})
        self.word = obj.pointer
        self.initial = state_symbols(0)
        self.state = list(self.initial)
        self.cursor, self.length = position, length
        self.blocks = 0
        self.saved = {r: Pointer('preserved register '+r)
                      for r in (('2', *(str(i) for i in range(13, 32))) if self.power else
                                ('bp', 'bx', 'di', 'si'))}
        self.regs.update(self.saved)
        self.link = RETURN
        self.cr_bits = {}
        self.byte_registers = {}
        if self.power:
            self.saved_cr = {field: (Pointer(f'condition register field {field}'), 0) for field in (2, 3, 4)}
            self.compare.update(self.saved_cr)
            self.regs.update({'3': Pointer('Sponge'), '4': Pointer(self.buffer_region), '5': length})
        else:
            self.saved_cr = {}
            self.stack.update({0: (4, RETURN), 4: (4, Pointer('Sponge')),
                               8: (4, Pointer(self.buffer_region)), 12: (4, length)})

    def read(self, address, size):
        if isinstance(address, Pointer) and address.region == 'stack':
            require(address.offset >= self.regs[self.sp].offset,
                    'reads below the live Sponge frame')
        return super().read(address, size)

    def read_input(self, address, size, word):
        at = address.offset
        if address.region == 'Sponge':
            if (at, size) == (200, word):
                return self.cursor
            if 0 <= at <= at+size <= 200:
                return tuple(self.state[at:at+size])
        raise ValueError('native Sponge reads outside its state or checked buffer')

    def store(self, address, size, value):
        require(isinstance(address, Pointer), 'uses an unresolved Sponge store')
        at = address.offset
        if address.region == 'Sponge':
            if (at, size) == (200, self.word):
                require(isinstance(value, int) and 0 <= value <= RATE, 'leaves the Sponge rate')
                self.cursor = value
            else:
                require(0 <= at <= at+size <= 200 and isinstance(value, tuple) and len(value) == size,
                        'writes outside the Sponge lanes')
                self.state[at:at+size] = value
        elif self.power and address == Pointer('stack', 16) and size == 8:
            self.stack[16] = (8, value)
        else:
            require(at >= (-self.power_frame if self.power else -32), 'writes below the checked Sponge frame')
            super().store(address, size, value)

    def xor_word(self, value, mask, width):
        left, right = (self.octets(word, width) for word in (value, mask))

        def bits(byte):
            if isinstance(byte, frozenset):
                return byte
            require(isinstance(byte, int) and 0 <= byte < 256, 'xors a different Sponge byte')
            return frozenset(i for i in range(8) if byte & (1 << i))

        return tuple(bits(x) ^ bits(y) for x, y in zip(left, right))

    def octets(self, value, width):
        if isinstance(value, int):
            return tuple((value % (1 << (8*width))).to_bytes(width, 'big' if self.power else 'little'))
        require(isinstance(value, tuple) and len(value) <= width, 'uses a different Sponge word')
        extension = (0,)*(width-len(value))
        return extension + value if self.power else value + extension

    def xstep(self, op, args):
        if op == 'popl':
            sp = self.regs['sp']
            self.regs[args[0][2:]] = self.read(sp, 4)
            self.regs['sp'] = sp+4
        elif op == 'andl':
            value = self.xread(args[1], 4) & self.xread(args[0], 4)
            self.regs[args[1][2:]] = value
            self.compare[0] = value, 0
        elif op == 'sete':
            require(args[0] in ('%bh', '%bl'), 'writes a different absorb boolean register')
            self.byte_registers[args[0]] = int(self.compare[0][0] == self.compare[0][1])
            self.regs.pop('bx', None)
        elif op == 'orb':
            require(args == ['%bh', '%bl'], 'combines different absorb boolean registers')
            value = self.byte_registers['%bh'] | self.byte_registers['%bl']
            self.compare[0] = value, 0
        elif op == 'subl' and args[1] != '%esp':
            right, left = (self.xread(arg, 4) % 2**32 for arg in args)
            self.regs[args[1][2:]] = (left-right) % 2**32
            self.compare[0] = left, right
        elif op in ('shll', 'shldl') and isinstance(self.xread(args[1], 4), tuple):
            count = self.xread(args[0], 1) & 31
            require(count % 8 == 0, 'shifts a different Sponge input byte')
            amount = count//8
            data = self.octets(self.xread(args[1], 4), 4)
            if op == 'shldl':
                high = self.octets(self.xread(args[-1], 4), 4)
                data += high
                self.regs[args[-1][2:]] = ((0,)*amount+data)[4:8]
            else:
                self.regs[args[-1][2:]] = ((0,)*amount+data)[:4]
            if count:
                self.compare.clear()
        elif op == 'incl' and isinstance(self.xread(args[0], 4), Pointer):
            self.regs[args[0][2:]] = self.xread(args[0], 4)+1
            self.compare.clear()
        else:
            super().xstep(op, args)

    def pstep(self, op, args):
        if op == 'mflr':
            self.regs[args[0]] = self.link
        elif op == 'mtlr':
            self.link = self.regs[args[0]]
        elif op == 'stdu':
            require(args[0] == '1' and re.fullmatch(r'-\d+\(1\)', args[1]), 'uses a different absorb frame')
            sp = self.regs['1']
            address = self.paddr(args[1])
            require(address.offset % 16 == 0, 'misaligns the absorb frame')
            self.regs['1'] = address
            self.store(address, 8, sp)
        elif op in ('cror', 'crandc'):
            dest, a, b = map(int, args)
            require((dest, a, b) == ((20, 2, 6) if op == 'cror' else (20, 4, 2)),
                    'combines different PowerPC absorb conditions')
            left, right = self.condition(a), self.condition(b)
            self.cr_bits[dest] = left or right if op == 'cror' else left and not right
        elif op == 'slwi':
            self.regs[args[0]] = (self.regs[args[1]] << int(args[2])) % 2**32
        elif op == 'sld' and isinstance(self.regs[args[1]], tuple):
            shift = self.regs[args[2]] & 127
            require(shift % 8 == 0, 'shifts a different PowerPC Sponge byte')
            width = shift//8
            self.regs[args[0]] = (self.octets(self.regs[args[1]], 8)+(0,)*width)[width:width+8]
        elif op == 'not':
            self.regs[args[0]] = ~self.regs[args[1]]
        elif op == 'lwbrx':
            dest, base, index = args
            address = self.regs[index] if base == '0' else self.regs[base]+self.regs[index]
            value = self.read(address, 4)
            require(isinstance(value, tuple), 'byte-reverses an unresolved input word')
            self.regs[dest] = value[::-1]
        elif op == 'rldimi':
            dest, source, shift, mask = args
            require((shift, mask) == ('32', '0'), 'uses a different PowerPC word packing')
            src, dst = self.regs[source], self.regs[dest]
            require(isinstance(src, tuple) and isinstance(dst, tuple) and len(src) == len(dst) == 4,
                    'combines different PowerPC input words')
            self.regs[dest] = src + dst
        else:
            super().pstep(op, args)

    def condition(self, bit):
        if bit in self.cr_bits:
            return self.cr_bits[bit]
        a, b = self.compare[bit//4]
        return (a < b, a > b, a == b)[bit%4]

    def branch(self, op, args):
        if self.power:
            require(op in ('bt', 'bf', 'bt-', 'bf-', 'bt+', 'bf+'), 'uses a different PowerPC branch')
            return self.condition(int(args[0])) == op.startswith('bt')
        a, b = (value % 2**32 for value in self.compare[0])
        return {'ja': a > b, 'jae': a >= b, 'jb': a < b, 'jbe': a <= b,
                'je': a == b, 'jne': a != b}[op]

    def call_keccak(self, return_pc):
        pointer = self.regs.get('3' if self.power else 'cx')
        sp = self.regs[self.sp]
        require(pointer == Pointer('Sponge') and sp == Pointer('stack', -self.power_frame if self.power else -28)
                and (sp.offset+(0 if self.power else 12)) % 16 == 0,
                'passes a different Sponge or frame to portable Keccak')
        require(self.regs.get('2' if self.power else 'bx') ==
                (self.saved['2'] if self.power else Pointer('GOT')),
                'calls portable Keccak with a different TOC or GOT')
        self.check_permutation_input()
        # The checked callee maps equal inputs to equal output states. Model
        # that output by fresh arbitrary bytes and continue with the next chunk.
        self.blocks += 1
        self.initial = state_symbols(self.blocks)
        self.state = list(self.initial)
        self.stack = {at: value for at, value in self.stack.items() if at >= sp.offset}
        self.byte_stack = {at: byte for at, byte in self.byte_stack.items() if at >= sp.offset}
        if self.power:
            for reg in ('0', *(str(i) for i in range(3, 13))):
                self.regs.pop(reg, None)
            self.link = Pointer('local return', return_pc)
            self.compare = {field: value for field, value in self.compare.items() if field in self.saved_cr}
            self.cr_bits.clear()
        else:
            for reg in ('ax', 'cx', 'dx'):
                self.regs.pop(reg, None)
            self.compare.clear()

    def check_frame(self):
        require(self.regs[self.sp] == Pointer('stack')
                and self.link == RETURN and (self.power or self.read(self.regs[self.sp], 4) == RETURN)
                and all(self.regs.get(r) == value for r, value in self.saved.items())
                and all(self.compare.get(field) == value for field, value in self.saved_cr.items()),
                'changes the Sponge return frame or preserved registers')


class AbsorbReplay(SpongeReplay):
    def __init__(self, obj, position, length):
        super().__init__(obj, position, length)
        self.chunk_cursor = position
        self.consumed = 0
        self.data = tuple(frozenset((('input', i),)) for i in range(length))

    def read_input(self, address, size, word):
        at = address.offset
        if address.region == 'input' and 0 <= at <= at+size <= self.length:
            return self.data[at:at+size]
        return super().read_input(address, size, word)

    def check_chunk(self, end, cursor):
        expected = list(self.initial)
        for i, byte in enumerate(self.data[self.consumed:end], self.chunk_cursor):
            physical = i ^ 7 if self.power else i
            expected[physical] ^= byte
        require(self.cursor == cursor and self.state == expected,
                'returns different Sponge bytes or cursor')

    def check_permutation_input(self):
        end = self.consumed+RATE-self.chunk_cursor
        require(end <= self.length, 'permutes before the input has filled a rate block')
        self.check_chunk(end, RATE)
        self.chunk_cursor, self.consumed = 0, end

    def check_return(self):
        cursor = self.chunk_cursor+self.length-self.consumed
        require(cursor < RATE, 'skips a required Sponge permutation')
        self.check_chunk(self.length, cursor)
        self.check_frame()


@dataclass(frozen=True)
class PositiveCount:
    minimum: int

    def decrement(self):
        require(self.minimum > 1, 'decrements an unresolved final squeeze byte')
        return PositiveCount(self.minimum-1)


class FinishReplay(SpongeReplay):
    power_frame = 144
    buffer_region = 'output'

    def __init__(self, obj, position, length):
        super().__init__(obj, position, length)
        self.position = position
        self.written = 0
        self.in_squeeze_loop = False

    def read_input(self, address, size, word):
        require(not (self.in_squeeze_loop and address == Pointer('Sponge', 200)),
                'depends on the consumed Sponge cursor while squeezing')
        return super().read_input(address, size, word)

    def xstep(self, op, args):
        if op == 'decl':
            register = args[0][2:]
            counter = self.regs.get(register)
            if isinstance(counter, PositiveCount):
                self.regs[register] = counter.decrement()
                self.compare[0] = self.regs[register], 0
                return
        if op == 'testl' and args[0] == args[1]:
            counter = self.xread(args[0], 4)
            if isinstance(counter, PositiveCount):
                self.compare[0] = counter, 0
                return
        super().xstep(op, args)

    def pstep(self, op, args):
        if op == 'addi' and isinstance(self.regs.get(args[1]), PositiveCount):
            require(args[2] == '-1', 'changes the squeeze countdown decrement')
            self.regs[args[0]] = self.regs[args[1]].decrement()
        else:
            super().pstep(op, args)

    def branch(self, op, args):
        bit = int(args[0]) if self.power else 0
        left, right = self.compare[bit//4]
        if not isinstance(left, PositiveCount):
            return super().branch(op, args)
        require(right == 0, 'compares the squeeze countdown against a nonzero bound')
        if self.power:
            require(op in ('bt', 'bf') and bit%4 in (0, 1, 2),
                    'tests a different squeeze countdown condition')
            return (bit%4 == 1) == (op == 'bt')
        require(op in ('je', 'jne'), 'uses an unsupported flags test on the squeeze countdown')
        return op == 'jne'

    def loop_registers(self, position, count):
        if self.power:
            return {**self.saved, '4': position, '28': Pointer('output', self.written-1),
                    '29': Pointer('Sponge'), '30': count, '2': self.saved['2'],
                    '1': Pointer('stack', -self.power_frame)}
        return {'di': position, 'si': Pointer('output', self.written),
                'cx': Pointer('Sponge'), 'bp': count, 'bx': Pointer('GOT'),
                'sp': Pointer('stack', -28)}

    def check_loop_entry(self, position, count):
        require(all(self.regs.get(reg) == value for reg, value in self.loop_registers(position, count).items())
                and self.state == list(self.initial) and self.cursor == self.position
                and all(self.compare.get(field) == value for field, value in self.saved_cr.items()),
                'fails to establish the squeeze loop invariant')

    def check_permutation_input(self):
        require(self.cursor == self.position, 'changes the finishing Sponge cursor')
        expected = list(self.initial)
        if self.blocks == 0:
            for index, mask in ((self.position, 0x1f), (RATE-1, 0x80)):
                physical = index ^ 7 if self.power else index
                expected[physical] ^= frozenset(bit for bit in range(8) if mask & (1 << bit))
        else:
            require(self.written == self.blocks*RATE and self.written < self.length,
                    'permutes outside the squeeze block boundary')
        require(self.state == expected, 'passes different padded or squeezed lanes to Keccak')

    def store(self, address, size, value):
        require(not (self.in_squeeze_loop and address == Pointer('Sponge', 200)),
                'writes the consumed Sponge cursor while squeezing')
        if not isinstance(address, Pointer) or address.region != 'output':
            return super().store(address, size, value)
        require(size == 1 and address.offset == self.written < self.length,
                'writes outside the next squeeze output byte')
        block, index = divmod(self.written, RATE)
        physical = index ^ 7 if self.power else index
        require(self.blocks == block+1 and value == self.initial[physical:physical+1],
                'outputs a different squeeze byte or block')
        self.written += 1

    def check_return(self):
        require(self.written == self.length and self.blocks == max(1, (self.length+RATE-1)//RATE),
                'returns an incomplete squeeze')
        require(self.cursor == self.position and self.state == list(self.initial),
                'changes the finishing Sponge after the final permutation')
        self.check_frame()


def keccak_call(obj, section, pc, op, args, nxt, refs, keccak):
    [(at, ref)] = refs
    number, base = obj.symbols.get(ref.symbol, (None, None))
    if obj.order == 'big':
        require(op == 'bl' and args == [hex(pc)] and at == pc and nxt == pc+4
                and obj.word(section, pc, 4) == 0x48000001 and ref.kind == 'R_PPC64_REL24'
                and number == keccak[0] and base+ref.addend == keccak[1],
                'changes the PowerPC call to the checked Keccak descriptor')
    else:
        require(op == 'calll' and args == [hex(pc+1)] and at == pc+1 and nxt == pc+5
                and obj.word(section, pc, 1) == 0xe8 and obj.word(section, at, 4, signed=True) == -4
                and ref.kind == 'R_386_PC32' and not ref.addend and (number, base) == keccak,
                'changes the i686 call to the checked Keccak entry')


def sponge_body(objdump, path, obj, instruction_ends, name):
    (symbol,) = [symbol for symbol in obj.symbols if symbol.startswith('_R') and name in symbol]
    here = Path(__file__).parent
    power = obj.order == 'big'
    decoder = runpy.run_path(str(here / ('publication_powerpc.py' if power else 'publication_x86.py')))['decode']
    section, start = obj.symbols['.text.'+symbol]
    code, _ = decoder(objdump, path, symbol, '.text.') if power else decoder(objdump, path, symbol)
    require(start == 0 and min(code) == 0 and (power or obj.symbols[symbol] == (section, start)),
            'uses a different native Sponge entry')
    ends = instruction_ends(objdump, path, obj.sections[section], obj)
    require(set(ends) == set(code), 'has unmodeled native Sponge instruction bytes')
    relocations = {pc: obj.code_relocations(section, pc, ends[pc]) for pc in code}
    (keccak,) = [obj.symbols[name if power else '.text.'+name] for name in obj.symbols
                 if name.startswith('_R') and '7prehash21keccak_f1600_portable' in name]
    return section, code, ends, relocations, keccak


def step_body(replay, obj, body, pc):
    section, code, ends, relocations, keccak = body
    power = replay.power
    require(pc in code, 'leaves the native Sponge body')
    op, args = code[pc]
    nxt = ends[pc]
    refs = relocations[pc]
    if op == ('blr' if power else 'retl'):
        require(not args and not refs, 'changes the native Sponge return instruction')
        replay.check_return()
        return None
    if not power and op == 'calll' and args == [hex(nxt)]:
        require(not refs and nxt == pc+5 and obj.word(section, pc, 1) == 0xe8
                and obj.word(section, pc+1, 4) == 0, 'changes the Sponge PIC thunk')
        replay.regs['sp'] += -4
        replay.store(replay.regs['sp'], 4, Pointer('local return', nxt))
    elif not power and op == 'addl' and refs:
        ((at, ref),) = refs
        saved = replay.regs.get(args[1][2:])
        require(ref.kind == 'R_386_GOTPC' and ref.symbol == '_GLOBAL_OFFSET_TABLE_'
                and at == pc+2 and nxt == pc+6 and isinstance(saved, Pointer)
                and saved.region == 'local return'
                and int(args[0][1:], 0) == obj.word(section, at, 4, signed=True) == at-saved.offset,
                'changes the Sponge GOT relocation')
        replay.regs[args[1][2:]] = Pointer('GOT')
        replay.compare.clear()
    elif op == ('bl' if power else 'calll') and refs:
        keccak_call(obj, section, pc, op, args, nxt, refs, keccak)
        replay.call_keccak(nxt)
    else:
        require(not refs and op not in ('bl', 'calll'), 'leaves the checked Sponge call path')
        if op in ('b', 'jmp'):
            nxt = int(args[-1], 16)
        elif (power and op.startswith(('bt', 'bf'))) or (not power and op.startswith('j')):
            if replay.branch(op, args):
                nxt = int(args[-1], 16)
        else:
            (replay.pstep if power else replay.xstep)(op, args)
    return nxt


def run_body(replay, obj, body, steps):
    pc = 0
    for _ in range(steps):
        pc = step_body(replay, obj, body, pc)
        if pc is None:
            return
    raise ValueError('native Sponge body did not return')


def check(objdump, path, obj, instruction_ends):
    body = sponge_body(objdump, path, obj, instruction_ends, '6Sponge6absorb')
    for position in range(RATE):
        first = RATE-position
        # Every tail before and after the first permutation, plus exact ends
        # at the second and third permutations for each initial cursor.
        for extent in (*range(first+RATE+1), first+2*RATE):
            run_body(AbsorbReplay(obj, position, extent), obj, body, 2048)


def check_finish(objdump, path, obj, instruction_ends):
    body = sponge_body(objdump, path, obj, instruction_ends, '6Sponge6finish')
    power = obj.order == 'big'
    entry = 0xbc if power else 0x90
    frame = None
    for position in range(RATE):
        run_body(FinishReplay(obj, position, 0), obj, body, 128)
        replay = FinishReplay(obj, position, 1)
        if power:
            replay.regs['5'] = PositiveCount(1)
        else:
            replay.stack[12] = (4, PositiveCount(1))
        require(finish_fragment(replay, obj, body, 0, entry) == entry
                and replay.blocks == 1 and replay.written == 0,
                'does not enter squeeze after padding a nonempty request')
        replay.check_loop_entry(0, PositiveCount(1))
        # Retain only the saved frame and return address. An inductive step
        # must work without reading the original output pointer or extent.
        active_frame = {at: item for at, item in replay.stack.items() if power or at <= 0}
        if frame is None:
            frame = active_frame
        require(active_frame == frame, 'carries initial-cursor-dependent locals into squeeze')

    for position in range(RATE+1):
        for remaining in (1, PositiveCount(2)):
            replay = FinishReplay(obj, 0, position+(1 if remaining == 1 else 2))
            replay.written, replay.blocks = position, 1
            replay.stack = frame.copy()
            replay.regs.update(replay.loop_registers(position, remaining))
            replay.in_squeeze_loop = True
            if power:
                replay.link = Pointer('loop link')
            stop = finish_fragment(replay, obj, body, entry, entry)
            require(replay.written == position+1 and replay.blocks == (2 if position == RATE else 1),
                    'does not consume precisely one squeeze byte')
            if remaining == 1:
                require(stop is None, 'continues after the final squeeze byte')
            else:
                require(stop == entry and replay.stack == frame,
                        'fails to preserve the squeeze continuation or frame')
                replay.check_loop_entry(position%RATE+1, PositiveCount(1))


def finish_fragment(replay, obj, body, start, entry):
    pc = start
    for _ in range(128):
        pc = step_body(replay, obj, body, pc)
        if pc is None or pc == entry:
            return pc
    raise ValueError('native Sponge finish did not reach a return or squeeze loop entry')
