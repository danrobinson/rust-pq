"""Replay the native i686 and PowerPC64 SHAKE message digest helpers."""

from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
SCALAR = runpy.run_path(str(HERE / 'publication_scalar_xmss.py'))
Machine, Pointer, require = (SCALAR[name] for name in ('Machine', 'Pointer', 'require'))
RESULT, HEAP, RETURN = map(Pointer, ('digest tuple', 'digest allocation', 'return address'))
KEY, RANDOM, SEED, ROOT, CONTEXT, MESSAGE = map(
    Pointer, ('PRF key', 'randomness', 'public seed', 'public root', 'context', 'message'))
CONTEXT_LENGTH = object()
MESSAGE_LENGTH = object()
CONTEXT_BYTE = object()


class Digest(Machine):
    def __init__(self, obj, width, length, pure):
        super().__init__(obj, width, {('1' if obj.order == 'big' else 'sp'): 0})
        self.word = obj.pointer
        self.extent = 200 + self.word
        self.length = length
        self.randomizer = tuple(('randomizer', i) for i in range(width))
        self.squeeze = tuple(('digest', i) for i in range(length))
        self.heap = None
        self.out = [None] * width
        self.vec = {}
        self.link = RETURN
        self.condition = object()
        self.condition_restored = not self.power
        self.saved = {reg: Pointer('saved ' + reg) for reg in (
            ('2', *(str(i) for i in range(13, 32))) if self.power else ('bp', 'bx', 'di', 'si'))}
        self.regs.update(self.saved)
        msg = (MESSAGE, MESSAGE_LENGTH)
        frame = [('domain', 2), (CONTEXT, CONTEXT_LENGTH), msg] if pure else [msg]
        self.expected = [
            ('absorb', KEY, width), ('absorb', RANDOM, width),
            *(('absorb', ptr, size) for ptr, size in frame),
            ('finish', 'randomizer', width),
            ('absorb', 'randomizer', width), ('absorb', SEED, width), ('absorb', ROOT, width),
            *(('absorb', ptr, size) for ptr, size in frame),
            ('finish', HEAP, length),
        ]
        self.progress = 0
        self.state = (0,) * self.extent
        self.phase_state = None
        self.randomizer_ptr = None
        self.stack_base = None
        self.copied_state = None
        args = [RESULT, length, KEY, SEED, ROOT, RANDOM]
        if pure:
            args.extend((CONTEXT, CONTEXT_LENGTH))
        args.extend(msg)
        # The pinned fastcc helper uses two registers on i686 and eight on PowerPC64.
        if self.power:
            self.regs.update(zip(map(str, range(3, 11)), args[:8]))
            self.stack.update({48+8*i: (8, value) for i, value in enumerate(args[8:])})
        else:
            self.regs.update(zip(('cx', 'dx'), args[:2]))
            self.stack.update({4*i: (4, value) for i, value in enumerate([RETURN, *args[2:]])})

    def stack_bytes(self, pointer, size):
        require(isinstance(pointer, Pointer) and pointer.region == 'stack'
                and self.regs[self.sp].offset <= pointer.offset <= -size,
                'digest accesses bytes outside its frame')
        result = tuple(self.byte_stack.get(pointer.offset+i) for i in range(size))
        require(None not in result, 'digest uses uninitialized stack bytes')
        return result

    def call_local(self, pointer, size):
        frame = self.regs[self.sp].offset
        return (isinstance(pointer, Pointer) and pointer.region == 'stack'
                and frame + (112 if self.power else 12) <= pointer.offset <= -size)

    def store(self, address, size, value):
        if address.region == RESULT.region:
            offset = address.offset
            if 0 <= offset < self.width and offset + size <= self.width:
                octets = value if isinstance(value, tuple) else tuple(
                    value.to_bytes(size, 'big' if self.power else 'little'))
                require(len(octets) == size, 'digest writes a malformed randomizer word')
                self.out[offset:offset+size] = octets
            else:
                require(size == self.word and offset in range(self.width, self.width+3*self.word, self.word),
                        'digest writes outside the result tuple')
                self.vec[offset] = value
        elif self.power and address in (Pointer('stack', 8), Pointer('stack', 16)):
            expected = (4, self.condition) if address.offset == 8 else (8, RETURN)
            require((size, value) == expected, 'digest changes the PowerPC64 linkage save')
            self.stack[address.offset] = size, value
        else:
            if value is CONTEXT_LENGTH and size == 1:
                value = (CONTEXT_BYTE,)
            super().store(address, size, value)

    def xread(self, operand, size):
        if operand == '%al' and self.regs.get('ax') is CONTEXT_LENGTH:
            require(size == 1, 'digest uses a non-byte context truncation')
            return (CONTEXT_BYTE,)
        return super().xread(operand, size)

    def call_args(self, count):
        displacement = self.regs[self.sp].offset
        require((displacement + (0 if self.power else 12)) % 16 == 0,
                'digest calls with an unaligned stack')
        if self.power:
            return tuple(self.regs[str(i)] for i in range(3, 3+count))
        return tuple(self.read(Pointer('stack', displacement+4*i), 4) for i in range(count))

    def call_sponge(self, op):
        require(self.progress < len(self.expected), 'digest makes an extra sponge call')
        kind, source, size = self.expected[self.progress]
        state, data, extent = self.call_args(3)
        require((op, extent) == (kind, size), 'digest changes a sponge operation or extent')
        require(self.call_local(state, self.extent) and state.offset % self.word == 0,
                'digest passes a misaligned or out-of-frame sponge state')
        require(self.stack_bytes(state, self.extent) == self.state, 'digest uses the wrong sponge state bytes')
        if op == 'absorb':
            if self.phase_state is None:
                self.phase_state = state
            require(state == self.phase_state, 'digest switches sponge during absorption')
            if source == 'domain':
                require(self.stack_bytes(data, 2) == (0, CONTEXT_BYTE),
                        'digest absorbs a different domain/context byte')
            elif source == 'randomizer':
                require(data == self.randomizer_ptr and self.stack_bytes(data, self.width) == self.randomizer,
                        'digest does not absorb the generated randomizer')
            else:
                require(data == source, 'digest absorbs the wrong input pointer')
            if isinstance(data, Pointer) and data.region == 'stack':
                require(data.offset+size <= state.offset or state.offset+self.extent <= data.offset,
                        'digest input overlaps the mutable sponge')
            self.state = tuple(('state', self.progress, i) for i in range(self.extent))
            self.store(state, self.extent, self.state)
        elif source == 'randomizer':
            require(state == self.phase_state and self.call_local(data, self.width)
                    and (data.offset+self.width <= state.offset or state.offset+self.extent <= data.offset),
                    'digest randomizer output overlaps the sponge or leaves the frame')
            self.store(data, self.width, self.randomizer)
            self.randomizer_ptr = data
            self.store(state, self.extent, None)
            self.state = (0,) * self.extent
            self.phase_state = None
        else:
            require(data == HEAP and self.heap == (0,) * self.length and state == self.copied_state,
                    'digest does not squeeze through the copied state into the allocation')
            self.heap = self.squeeze
            self.store(state, self.extent, None)
        self.progress += 1

    def external(self, symbol, sponge):
        returned = None
        if symbol in sponge:
            self.call_sponge('absorb' if symbol == sponge[0] else 'finish')
        elif symbol == 'memset':
            dst, value, count = self.call_args(3)
            require(value == 0 and count in (200, self.extent) and self.call_local(dst, count),
                    'digest changes sponge initialization')
            self.store(dst, count, (0,) * count)
            returned = dst
        elif symbol == 'memcpy':
            dst, src, count = self.call_args(3)
            require(count == self.extent and src == self.phase_state and dst != src
                    and self.copied_state is None and self.call_local(dst, count)
                    and abs(dst.offset-src.offset) >= count, 'digest changes the H_msg state copy')
            self.store(dst, count, self.stack_bytes(src, count))
            self.copied_state = dst
            returned = dst
        elif symbol.endswith('19___rust_alloc_zeroed'):
            require(self.call_args(2) == (self.length, 1) and self.heap is None,
                    'digest changes the zeroed allocation size or alignment')
            self.heap = (0,) * self.length
            returned = HEAP
        else:
            require(symbol.endswith('35___rust_no_alloc_shim_is_unstable_v2'),
                    f'digest calls an unmodeled routine {symbol}')
        self.clear_volatile()
        if returned is not None:
            self.regs['3' if self.power else 'ax'] = returned

    def step(self, op, args):
        if self.power:
            if op == 'mfcr':
                self.regs[args[0]] = self.condition
            elif op == 'mtocrf':
                require(args[0] == '32' and self.regs[args[1]] is self.condition,
                        'digest changes the preserved condition field')
                self.condition_restored = True
            elif op == 'mflr':
                self.regs[args[0]] = self.link
            elif op == 'mtlr':
                self.link = self.regs[args[0]]
            elif op == 'stdu':
                require(args[0] == '1' and self.stack_base is None, 'digest changes the stack frame update')
                old, new = self.regs['1'], self.paddr(args[1])
                require(new.offset < 0 and new.offset % 16 == 0, 'digest has an invalid PowerPC64 frame')
                self.regs['1'] = new
                self.store(new, 8, old)
                self.stack_base = new
            elif op == 'vxor':
                require(len(set(args)) == 1, 'digest uses a nonzero vector initializer')
                self.regs['v'+args[0]] = (0,) * 16
            elif op.startswith('cmp'):
                require(op in ('cmpdi', 'cmpldi'), 'digest changes the compared word width')
                self.pstep(op, args)
            else:
                self.pstep(op, args)
        elif op == 'popl':
            self.regs[args[0][2:]] = self.read(self.regs['sp'], 4)
            self.regs['sp'] += 4
        elif op == 'testl':
            require(args[0] == args[1], 'digest changes the i686 zero or sign test')
            value = self.xread(args[0], 4)
            require(type(value) is int or value == HEAP, 'digest tests an unmodeled value')
            self.compare[0] = value, 0
        else:
            self.xstep(op, args)

    def taken(self, op, args):
        if not self.power:
            require(op in ('je', 'jns'), 'digest uses an unmodeled i686 branch')
            value, zero = self.compare[0]
            require(zero == 0, 'digest branch has stale condition flags')
            if op == 'je':
                return value == 0
            require(type(value) is int, 'digest tests the sign of a pointer')
            return not (value & 0x80000000)
        bit = int(args[0])
        a, b = self.compare[bit//4]
        if op == 'bt-' and bit == 2 and a == HEAP and b == 0:
            return False
        require(op in ('bt', 'bf') and type(a) is int and type(b) is int and bit % 4 < 3,
                'digest uses an unmodeled PowerPC64 branch')
        truth = (a < b, a > b, a == b)[bit % 4]
        return truth if op == 'bt' else not truth

    def returned(self):
        require(self.regs[self.sp] == Pointer('stack') and
                (self.link if self.power else self.read(self.regs['sp'], 4)) == RETURN and
                self.condition_restored and
                all(self.regs[reg] == value for reg, value in self.saved.items()),
                'digest changes its native return frame')
        require(self.progress == len(self.expected) and tuple(self.out) == self.randomizer
                and self.heap == self.squeeze
                and self.vec == dict(zip(range(self.width, self.width+3*self.word, self.word),
                                         (self.length, HEAP, self.length))),
                'digest returns the wrong randomizer or vector')


def replay(obj, section, code, ends, machine, sponge, *, local_symbols=None, runtime_symbols=(),
           scan_budget=0, scan_entry=None, i686_pop=None):
    pc = 0
    for _ in range(len(code)+scan_budget):
        if scan_entry is not None and pc == scan_entry.pc:
            scan_entry.observe(machine)
        op, args = code[pc]
        nxt = ends[pc]
        refs = obj.code_relocations(section, pc, nxt)
        if op == ('blr' if machine.power else 'retl'):
            pop = (4 if local_symbols is not None else 0) if i686_pop is None else i686_pop
            expected = [f'${pop:#x}'] if pop and not machine.power else []
            require(not refs and args == expected, 'digest changes its return instruction')
            machine.returned()
            return
        if op == ('bl' if machine.power else 'calll') and refs:
            (at, ref), = refs
            runtime = ref.symbol in runtime_symbols
            if machine.power:
                require(at == pc and nxt == pc+4 and args == [hex(pc)]
                        and obj.word(section, pc, 4) == 0x48000001 and ref.kind == 'R_PPC64_REL24'
                        and (local_symbols is not None and not runtime or not ref.addend),
                        'digest changes the PowerPC64 call relocation')
                machine.link = Pointer('local return', nxt)
            else:
                kind = 'R_386_PC32' if local_symbols is not None and not runtime else 'R_386_PLT32'
                require(at == pc+1 and nxt == pc+5 and args == [hex(pc+1)] and ref.kind == kind
                        and not ref.addend and obj.word(section, pc, 1) == 0xe8
                        and obj.word(section, at, 4, signed=True) == -4,
                        'digest changes the i686 call relocation')
                if kind == 'R_386_PLT32':
                    require(machine.regs.get('bx') == Pointer('GOT'), 'digest call loses its GOT base')
            symbol = ref.symbol
            if local_symbols is not None and not runtime:
                number, offset = obj.symbols[symbol]
                require(ref.kind != 'R_PPC64_REL24' or obj.sections[number].name == '.opd',
                        'caller does not branch through the corresponding PowerPC64 descriptor')
                symbol = local_symbols[number, offset+ref.addend]
            if machine.external(symbol, sponge):
                return
        elif not machine.power and op == 'calll':
            require(not refs and args == [hex(nxt)] and nxt == pc+5 and obj.word(section, pc, 1) == 0xe8
                    and obj.word(section, pc+1, 4) == 0, 'digest changes the i686 PIC thunk')
            machine.regs['sp'] += -4
            machine.store(machine.regs['sp'], 4, Pointer('local return', nxt))
        elif not machine.power and op == 'addl' and refs:
            (at, ref), = refs
            link = machine.regs.get('bx')
            require(args[1] == '%ebx' and isinstance(link, Pointer) and link.region == 'local return'
                    and ref.kind == 'R_386_GOTPC' and ref.symbol == '_GLOBAL_OFFSET_TABLE_'
                    and not ref.addend and at == pc+2 and nxt == pc+6
                    and int(args[0][1:], 0) == obj.word(section, at, 4, signed=True) == at-link.offset,
                    'digest changes the i686 GOT relocation')
            machine.regs['bx'] = Pointer('GOT')
            machine.compare.clear()
        else:
            require(not refs and op != 'bl', 'digest executes a call without the checked relocation')
            if op in ('b', 'jmp'):
                nxt = int(args[0], 16)
            elif op == 'bdnz' or op.startswith(('bt', 'bf', 'j')):
                if machine.taken(op, args):
                    nxt = int(args[-1], 16)
            else:
                machine.step(op, args)
        pc = nxt
    raise ValueError('native scalar SHAKE replay did not reach its endpoint')


def check_descriptor(obj, symbol, text_prefix='.text.'):
    section, offset = obj.symbols[symbol]
    refs = obj.code_relocations(section, offset, offset+24)
    require(obj.sections[section].name == '.opd' and offset % 8 == 0
            and obj.word(section, offset, 24) == 0
            and [(at-offset, ref.kind, ref.symbol, ref.addend) for at, ref in refs] == [
                (0, 'R_PPC64_ADDR64', text_prefix+symbol, 0), (8, 'R_PPC64_TOC', '-', 0)],
            'digest uses a different PowerPC64 descriptor entry, TOC, or environment')


def check(objdump, path, obj, instruction_ends, sponge_body, digests, sponge, geometry):
    # Resolve the very same native Sponge entries as the independent body replay.
    for expected, fragment in zip(sponge, ('6Sponge6absorb', '6Sponge6finish')):
        (native,) = [name for name in obj.symbols if name.startswith('_R') and fragment in name]
        require(native == expected, 'digest LLVM and object use different sponge symbols')
        sponge_body(objdump, path, obj, instruction_ends, fragment)
        if obj.order == 'big':
            check_descriptor(obj, native)
    decoder = runpy.run_path(str(HERE / ('publication_powerpc.py' if obj.order == 'big'
                                         else 'publication_x86.py')))['decode']
    for symbol, width, pure in digests:
        section, start = obj.symbols['.text.'+symbol]
        if obj.order == 'big':
            code, _ = decoder(objdump, path, symbol, '.text.')
            check_descriptor(obj, symbol)
        else:
            code, _ = decoder(objdump, path, symbol)
            require(obj.symbols[symbol] == (section, 0), 'digest uses a different i686 entry')
        ends = instruction_ends(objdump, path, obj.sections[section], obj)
        # These PowerPC64 functions have a 12-byte zero traceback suffix.
        tail = 12 if obj.order == 'big' else 0
        extent = obj.sections[section].size
        require(start == 0 and min(code) == 0 and set(ends) == set(code)
                and max(ends.values()) == extent-tail
                and (not tail or obj.word(section, extent-tail, tail) == 0),
                'digest has incomplete native coverage')
        lengths = {length for n, length in geometry if n == width}
        require(len(lengths) == 2 and all(0 < length < 136 for length in lengths),
                'digest check needs both supported positive squeeze lengths')
        for length in sorted(lengths):
            try:
                replay(obj, section, code, ends, Digest(obj, width, length, pure), sponge)
            except (ValueError, KeyError, TypeError) as error:
                raise ValueError(f'{symbol}: {error}') from error
