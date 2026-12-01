"""Replay emitted packed SHAKE headers from native AArch64 and x86-64 objects."""

from pathlib import Path
import re
import runpy


CORE = runpy.run_path(str(Path(__file__).with_name('publication_native_nodes.py')))
SHAKE = CORE['SHAKE']
Address, offset, bits, immediate = (CORE[key] for key in ('Address', 'offset', 'bits', 'immediate'))
register = CORE['x86_register']


def groups(data, extent):
    return [data[pos:pos + extent] for pos in range(0, len(data), extent)]


def flatten(parts):
    return tuple(bit for part in parts for bit in part)


class HeaderReplay(CORE['NodeReplay']):
    def __init__(self, obj, n, extent, literals):
        lanes = 3 if obj.arm and not obj.apple else 8
        super().__init__(obj.arm, obj.windows, lanes, n, 0)
        self.output_extent = 25 * lanes * 8
        self.literals = literals
        self.addresses = CORE['symbolic_bits']('header-address-', lanes * 32 * 8)
        self.regs[self.abi[1]] = Address('input1')
        self.regs[self.abi[2]] = Address('input2')
        self.regs[self.abi[3]] = extent
        self.extent = extent
        self.copied = False

    def read(self, address, size):
        if isinstance(address, Address):
            inputs = {'input1': self.public, 'input2': self.addresses, 'literal': self.literals}
            if address.region in inputs:
                data = inputs[address.region]
                start = address.offset * 8
                end = start + size * 8
                if not 0 <= start <= end <= len(data):
                    raise ValueError('native SHAKE header reads outside the input or literal')
                return data[start:end]
        return super().read(address, size)

    def intel_address(self, operand):
        indexed = re.fullmatch(r'(-?(?:0x[0-9a-f]+|\d+))?\((%\w+),(%\w+)\)', operand)
        if indexed:
            operand = operand[:-1] + ',1)'
        return super().intel_address(operand)

    def intel_read(self, operand, size):
        byte_reg = re.fullmatch(r'%([abcd])([lh])', operand)
        if size == 1 and byte_reg:
            data = bits(self.regs.get(f'%r{byte_reg[1]}x'), 16)
            if data is not None:
                return data[8:] if byte_reg[2] == 'h' else data[:8]
        return super().intel_read(operand, size)

    def intel_write(self, operand, size, value):
        if size == 4 and operand.startswith('%') and isinstance(value, tuple):
            self.regs[register(operand)] = value[:32] + (0,) * 32
        else:
            super().intel_write(operand, size, value)

    def word(self, operand, width):
        word = bits(self.intel_read(operand, width // 8), width)
        if word is None:
            raise ValueError(f'native SHAKE header operand has no bit provenance: {operand}')
        return word

    def scalar_bitop(self, op, args):
        width = 32 if op.endswith('l') else 64
        size = width // 8
        dest = args[-1]
        if op.startswith(('shl', 'shr')):
            word = self.word(dest, width)
            count = immediate(args[0]) & (width - 1)
            result = ((0,) * count + word[:width - count] if op.startswith('shl')
                      else word[count:] + (0,) * count)
        elif op.startswith('bswap'):
            result = flatten(reversed(groups(self.word(dest, width), 8)))
        elif op == 'xorl' and args[0] == dest:
            result = 0
        else:
            left, right = (self.intel_read(arg, size) for arg in args)
            if isinstance(left, int) and isinstance(right, int):
                result = left & right if op.startswith('and') else left | right
                result %= 1 << width
            else:
                result = self.combine(self.word(args[0], width), self.word(dest, width), op.startswith('and'))
        self.intel_write(dest, size, result)
        self.flags = None

    @staticmethod
    def combine(left, right, is_and=False):
        identity, absorbing = (1, 0) if is_and else (0, 1)
        result = []
        for x, y in zip(left, right):
            if absorbing in (x, y):
                result.append(absorbing)
            elif x == identity:
                result.append(y)
            elif y == identity or x == y:
                result.append(x)
            else:
                raise ValueError('native SHAKE header combines independent bits')
        return tuple(result)

    def vector_op(self, op, args):
        if op == 'pshufd':
            control, source, dest = args
            words = groups(self.word(source, 128), 32)
            result = flatten(words[(immediate(control) >> (2 * lane)) & 3] for lane in range(4))
        elif op == 'pshufb':
            control, dest = args
            mask = [SHAKE['number'](word) for word in groups(self.word(control, 128), 8)]
            source = groups(self.word(dest, 128), 8)
            result = flatten((0,) * 8 if value & 128 else source[value & 15] for value in mask)
        elif op == 'pinsrd':
            control, source, dest = args
            start = (immediate(control) & 3) * 32
            word = self.word(dest, 128)
            result = word[:start] + self.word(source, 32) + word[start + 32:]
        elif op == 'pblendw':
            control, source, dest = args
            left, right = (groups(self.word(reg, 128), 16) for reg in (source, dest))
            result = flatten(left[lane] if immediate(control) & (1 << lane) else right[lane] for lane in range(8))
        elif op == 'pmovzxdq':
            source, dest = args
            result = flatten(word + (0,) * 32 for word in groups(self.word(source, 64), 32))
        elif op == 'punpcklqdq':
            source, dest = args
            result = self.word(dest, 64) + self.word(source, 64)
        elif op == 'psllq':
            control, dest = args
            shift = min(64, immediate(control))
            result = flatten((0,) * shift + word[:64 - shift] for word in groups(self.word(dest, 128), 64))
        else:
            source, dest = args
            result = self.combine(self.word(source, 128), self.word(dest, 128))
        self.intel_write(dest, 16, result)

    def intel_step(self, op, args, literal):
        if op in ('bswapl', 'bswapq', 'shlq', 'shrl', 'andq', 'andl', 'orq', 'xorl'):
            self.scalar_bitop(op, args)
        elif op in ('pshufd', 'pshufb', 'pinsrd', 'pblendw', 'pmovzxdq', 'punpcklqdq', 'psllq', 'orps', 'por'):
            self.vector_op(op, args)
        elif op == 'movzbl':
            self.intel_write(args[1], 4, self.word(args[0], 8) + (0,) * 24)
        elif op in ('movq', 'movd') and args[1].startswith('%xmm'):
            width = 64 if op == 'movq' else 32
            self.intel_write(args[1], 16, self.word(args[0], width) + (0,) * (128 - width))
        elif op == 'movabsq':
            self.intel_write(args[1], 8, immediate(args[0]))
        elif op == 'cmpq':
            left, right = (self.intel_read(reg, 8) for reg in args)
            if not isinstance(left, int) or not isinstance(right, int):
                raise ValueError('native SHAKE header has an unresolved loop bound')
            self.flags = left == right
        else:
            super().intel_step(op, args, literal)

    def memory_call(self, role):
        if (self.regs[self.sp].offset + (0 if self.arm else 8)) % 16:
            raise ValueError('native SHAKE header calls a memory helper on a misaligned stack')
        dest, data, count = (self.abi_operand(i) for i in range(3))
        if role in ('__bzero', 'bzero'):
            count, data = data, 0
        if not isinstance(count, int) or not 0 < count <= self.output_extent:
            raise ValueError('native SHAKE header memory call extent is outside the state')
        if role == 'memcpy':
            if dest != Address('output') or count != self.output_extent or self.copied:
                raise ValueError('native SHAKE header copy does not cover its result')
            self.disjoint(dest, count, data, count)
            image = self.read(data, count)
            if image is None:
                raise ValueError('native SHAKE header copies uninitialized bytes')
            self.copied = True
        elif role == 'memset_pattern16':
            image = self.read(data, 16)
            if image is None or count % 16:
                raise ValueError('native SHAKE header pattern extent is invalid')
            image *= count // 16
        else:
            if not isinstance(data, int):
                raise ValueError('native SHAKE header fill byte is unresolved')
            image = bits(data, 8) * count
        if self.windows:
            self.disjoint(dest, count, self.regs[self.sp], 32)
        self.return_from_call(dest, count, image)
        if role in ('memcpy', 'memset'):
            self.regs['x0' if self.arm else '%rax'] = dest

    def check_return(self):
        if self.regs[self.sp] != Address('stack') or any(self.regs.get(reg) != v for reg, v in self.saved.items()):
            raise ValueError('native SHAKE header does not restore its frame and saved registers')
        expected = [self.public + SHAKE['address_bytes'](record) for record in groups(self.addresses, 256)]
        actual = self.read(Address('output'), self.output_extent)
        if not self.copied or actual is None:
            raise ValueError('native SHAKE header does not initialize the whole result')
        SHAKE['check_state'](actual, SHAKE['padded_state'](expected, self.extent),
                             self.n, self.extent, self.lanes, 'native header')


class ArmHeaderReplay(HeaderReplay):
    def qread(self, reg, width):
        name = CORE['arm_register'](reg.split('.')[0])
        word = bits(self.regs.get(name), width)
        if word is None:
            raise ValueError(f'native SHAKE header vector has no bit provenance: {reg}')
        return word

    def qwrite(self, reg, word):
        name = CORE['arm_register'](reg.split('.')[0])
        self.regs[name] = word + (0,) * (128 - len(word))

    @staticmethod
    def arrangement(op, reg):
        suffix = op.split('.', 1)[1] if '.' in op else reg.split('.', 1)[1]
        count, kind = re.fullmatch(r'(\d+)([bhsd])', suffix).groups()
        return int(count), {'b': 8, 'h': 16, 's': 32, 'd': 64}[kind]

    def vector_arm(self, op, args):
        basic = op.split('.')[0]
        dest = args[0]
        if basic == 'movi' and dest.startswith('d'):
            self.qwrite(dest, bits(immediate(args[1]), 64))
            return
        count, width = self.arrangement(op, dest)
        if basic == 'movi':
            result = bits(immediate(args[1]), width) * count
        elif basic == 'dup':
            scalar = re.fullmatch(r'v\d+\[(\d+)\]', args[1])
            if scalar:
                index = int(scalar[1])
                source = self.qread(args[1].split('[')[0], 128)
                word = source[index * width:(index + 1) * width]
            else:
                word = bits(self.arm_read(args[1]), width)
            if word is None or len(word) != width:
                raise ValueError('native SHAKE header duplicates an undefined vector element')
            result = word * count
        elif basic in ('and', 'orr'):
            lhs, rhs = (self.qread(reg, count * width) for reg in args[1:])
            result = self.combine(lhs, rhs, is_and=basic == 'and')
        elif basic.startswith('rev'):
            group_width = int(basic.removeprefix('rev'))
            result = flatten(flatten(reversed(groups(word, 8)))
                             for word in groups(self.qread(args[1], count * width), group_width))
        elif basic in ('zip1', 'zip2'):
            left, right = [groups(self.qread(reg, count * width), width) for reg in args[1:]]
            start = 0 if basic == 'zip1' else count // 2
            result = flatten(word for lane in range(start, start + count // 2) for word in (left[lane], right[lane]))
        elif basic == 'fneg':
            result = flatten(word[:-1] + (word[-1] ^ 1,)
                             for word in groups(self.qread(args[1], count * width), width))
        elif basic in ('shll', 'ushll'):
            words = groups(self.qread(args[1], count * (width // 2)), width // 2)
            shift = immediate(args[2])
            result = flatten((0,) * shift + word + (0,) * (width // 2 - shift) for word in words)
        else:
            shift = immediate(args[2])
            words = groups(self.qread(args[1], count * width), width)
            if basic == 'shl':
                result = flatten((0,) * shift + word[:width - shift] for word in words)
            else:
                result = flatten(word[shift:] + (0,) * shift for word in words)
        if len(result) != count * width:
            raise ValueError('native SHAKE header produced a different vector extent')
        self.qwrite(dest, result)

    def arm_step(self, op, args):
        basic = op.split('.')[0]
        if basic in ('movi', 'dup', 'fneg', 'rev32', 'rev64', 'zip1', 'zip2', 'shl', 'shll', 'ushll', 'ushr') or (
                basic in ('and', 'orr') and args[0].startswith('v')):
            self.vector_arm(op, args)
        elif op in ('ld1.d', 'ld1.s'):
            reg, lane = re.fullmatch(r'\{ (v\d+) \}\[(\d+)\]', args[0]).groups()
            base = re.fullmatch(r'\[(x\d+)\]', args[1])[1]
            width = 64 if op.endswith('d') else 32
            start = int(lane) * width
            word = self.qread(reg, 128)
            value = bits(self.read(self.arm_read(base), width // 8), width)
            if value is None or start + width > 128:
                raise ValueError('native SHAKE header lane load is unresolved')
            self.qwrite(reg, word[:start] + value + word[start + width:])
        elif op == 'rev':
            dest, source = args
            width = 32 if dest.startswith('w') else 64
            value = flatten(reversed(groups(bits(self.arm_read(source), width), 8)))
            self.regs[CORE['arm_register'](dest)] = value + (0,) * (64 - width)
        elif op == 'lsr':
            dest, source, shift = args
            value = self.arm_read(source)
            if not isinstance(value, int):
                raise ValueError('native SHAKE header size shift is unresolved')
            self.regs[dest] = value >> immediate(shift)
        elif op == 'orr':
            dest, source, other = args
            value = bits(self.arm_read(source), 64)
            self.regs[dest] = self.combine(value, bits(immediate(other), 64))
        elif op == 'madd' or (op == 'add' and len(args) == 4):
            dest, left, right, base = args
            if op == 'madd':
                delta = self.arm_read(left) * self.arm_read(right)
                value = self.arm_read(base)
            else:
                shift = re.fullmatch(r'lsl (#\d+)', base)[1]
                delta = self.arm_read(right) << immediate(shift)
                value = self.arm_read(left)
            self.regs[dest] = offset(value, delta)
        else:
            super().arm_step(op, args)
            if op in ('ldr', 'ldur', 'ldp'):
                for reg in args[:2 if op == 'ldp' else 1]:
                    if reg.startswith(('s', 'd')):
                        width = 32 if reg.startswith('s') else 64
                        value = bits(self.regs.get(CORE['arm_register'](reg)), width)
                        if value is None:
                            raise ValueError('native SHAKE header scalar vector load is unresolved')
                        self.qwrite(reg, value)

    def page_relocation(self, obj, sec, pc, op, args, reference):
        at, ref = reference
        reg = args[0]
        word = obj.word(sec, at, 4)
        if not obj.apple or ref.symbol not in obj.symbols or ref.addend or 'memset_pattern' not in ref.symbol:
            raise ValueError('native SHAKE header has an unexpected Arm literal target')
        if at != pc - obj.sections[sec].address:
            raise ValueError('native SHAKE header literal relocation is displaced')
        if op == 'adrp' and ref.kind == 'ARM64_RELOC_PAGE21' and ref.mach_attributes == (1, 2, 1, 0):
            if word & ~31 != 0x90000000:
                raise ValueError('native SHAKE header ADRP has an unexpected page addend')
            self.regs[reg] = Address(f'page {ref.symbol}')
        elif op == 'add' and ref.kind == 'ARM64_RELOC_PAGEOFF12' and ref.mach_attributes == (0, 2, 1, 0):
            if (word & 0xfffffc00 != 0x91000000 or self.regs.get(args[1]) != Address(f'page {ref.symbol}')
                    or args[2] != '#0x0'):
                raise ValueError('native SHAKE header uses a different page relocation pair')
            number, off = obj.symbols[ref.symbol]
            literal = bits(obj.word(number, off, 16), 128)
            self.regs[reg] = Address('literal', len(self.literals) // 8)
            self.literals += literal
        else:
            raise ValueError('native SHAKE header literal relocation form changed')


def rip_literal(obj, sec, pc, nxt, op, args):
    refs = obj.code_relocations(sec, pc, nxt)
    [(at, ref)] = refs
    loc = pc - obj.sections[sec].address
    if op not in ('movaps', 'movdqa', 'leaq') or not args[0].endswith('(%rip)') or at != loc + nxt - pc - 4:
        raise ValueError('native SHAKE header has an unexpected literal instruction')
    disp = obj.word(sec, at, 4, signed=True)
    if obj.apple:
        if (ref.kind != 'X86_64_RELOC_SIGNED' or ref.symbol != '__literal16'
                or ref.addend or ref.mach_attributes != (1, 2, 0, 0)
                or disp != immediate(args[0].removesuffix('(%rip)') or '0')):
            raise ValueError('native SHAKE header has an unexpected Mach-O literal relocation')
        (section,) = [number for number, ident in obj.sections.items() if ident.name == ref.symbol]
        relative = nxt + disp - obj.sections[section].address
    else:
        kind = 'IMAGE_REL_AMD64_REL32' if obj.windows else 'R_X86_64_PC32'
        if disp or ref.kind != kind or ref.addend != (0 if obj.windows else -4):
            raise ValueError('native SHAKE header has an unexpected vector literal relocation')
        if ref.symbol not in obj.symbols:
            raise ValueError('native SHAKE header vector literal is unresolved')
        section, relative = obj.symbols[ref.symbol]
    if (relative + obj.sections[section].address) % 16:
        raise ValueError('native SHAKE header vector literal is misaligned')
    return bits(obj.word(section, relative, 16), 128)


def memory_symbol(obj, sec, pc, nxt, args):
    [(at, ref)] = obj.code_relocations(sec, pc, nxt)
    loc = pc - obj.sections[sec].address
    if obj.arm:
        kind = 'ARM64_RELOC_BRANCH26' if obj.apple else 'R_AARCH64_CALL26'
        valid = (nxt == pc + 4 and at == loc and obj.word(sec, loc, 4) == 0x94000000
                 and args == [hex(pc)] and ref.kind == kind and ref.addend == 0)
        if obj.apple:
            valid = valid and ref.mach_attributes == (1, 2, 1, 0)
    elif obj.apple or obj.windows:
        kind = 'X86_64_RELOC_BRANCH' if obj.apple else 'IMAGE_REL_AMD64_REL32'
        valid = (nxt == pc + 5 and at == loc + 1 and obj.word(sec, loc, 1) == 0xe8
                 and args == [hex(nxt)] and ref.kind == kind and ref.addend == 0)
        if obj.apple:
            valid = valid and ref.mach_attributes == (1, 2, 1, 0)
    else:
        valid = (nxt == pc + 6 and at == loc + 2 and obj.word(sec, loc, 2) == 0x15ff
                 and args == ['*(%rip)'] and ref.kind == 'R_X86_64_GOTPCREL' and ref.addend == -4)
    role = ref.symbol.removeprefix('_') if obj.apple else ref.symbol
    if (not valid or not obj.arm and obj.word(sec, at, 4)
            or role not in ('__bzero', 'bzero', 'memset', 'memset_pattern16', 'memcpy')):
        raise ValueError('native SHAKE header calls a different memory helper')
    return role


def run(obj, section, code, first, replay):
    next_pc = dict(zip(code, list(code)[1:]))
    pc = first
    for _ in range(4096):
        op, args = code[pc]
        if op in ('retq', 'ret'):
            width, encoding = (4, 0xd65f03c0) if obj.arm else (1, 0xc3)
            if args or obj.word(section, pc - obj.sections[section].address, width) != encoding:
                raise ValueError('native SHAKE header uses a different return')
            replay.check_return()
            return
        nxt = next_pc[pc]
        if op in ('callq', 'bl'):
            replay.memory_call(memory_symbol(obj, section, pc, nxt, args))
        elif op == 'jne':
            if type(replay.flags) is not bool or obj.code_relocations(section, pc, nxt):
                raise ValueError('native SHAKE header uses an unchecked loop branch')
            if not replay.flags:
                nxt = int(args[0], 16)
        elif obj.arm:
            references = obj.code_relocations(section, pc, nxt)
            if references:
                (reference,) = references
                replay.page_relocation(obj, section, pc, op, args, reference)
            else:
                replay.arm_step(op, args)
        elif any('%rip' in arg for arg in args):
            literal = rip_literal(obj, section, pc, nxt, op, args)
            if op == 'leaq':
                address = Address('literal', len(replay.literals) // 8)
                replay.literals += literal
                literal = address
            replay.intel_step(op, args, literal)
        else:
            if obj.code_relocations(section, pc, nxt):
                raise ValueError('native SHAKE header has an unchecked relocation')
            replay.intel_step(op, args, None)
        pc = nxt
    raise ValueError('native SHAKE header did not return within its instruction budget')


def check(objdump, path, target, functions):
    if not target.startswith(('aarch64-', 'x86_64-')):
        return
    obj = CORE['OBJECT'](objdump.with_name('llvm-readobj'), path, target)
    decoder = CORE['DECODERS']['aarch64' if obj.arm else 'x86']
    replay = ArmHeaderReplay if obj.arm else HeaderReplay
    for n in (16, 24, 32):
        name = CORE['entry'](obj, functions, f'9shake_ops4simd6headerKj{n:x}_')
        sec, first = CORE['address_of'](obj, name)
        code, _ = decoder(objdump, path, name)
        for extent in (n + 32, 2 * n + 32, 3 * n + 32):
            run(obj, sec, code, first, replay(obj, n, extent, ()))
