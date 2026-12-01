"""Replay the packed FORS group's native slice reads and node-call arguments."""

from pathlib import Path
import re
import runpy


HERE = Path(__file__).resolve().parent
HEADER = runpy.run_path(str(HERE / 'publication_native_header.py'))
CORE = HEADER['CORE']
Address, bits, immediate, offset = (CORE[key] for key in ('Address', 'bits', 'immediate', 'offset'))
number = HEADER['SHAKE']['number']
flatten, groups = HEADER['flatten'], HEADER['groups']


def shifted(word, count):
    width = len(word)
    if count < 0:
        count = min(-count, width)
        return word[count:] + (0,) * count
    count = min(count, width)
    return (0,) * count + word[:width - count]


def add_word(left, right, width):
    if isinstance(left, int) and isinstance(right, int):
        return (left + right) % (1 << width)
    # The shifted tree and range-limited digit can be added without any carry.
    a, b = bits(left, width), bits(right, width)
    if a is None or b is None or any(x != 0 and y != 0 for x, y in zip(a, b)):
        raise ValueError('native FORS group addition has unresolved carries')
    return tuple(x or y for x, y in zip(a, b))


def xor_word(left, right):
    result = []
    for x, y in zip(left, right):
        if y == 0:
            result.append(x)
        elif x == 0:
            result.append(y)
        elif x == y:
            result.append(0)
        elif x == 1 or y == 1:
            result.append(('not', y if x == 1 else x))
        else:
            raise ValueError('native FORS group XOR combines independent bits')
    return tuple(result)


ARM_INDEX_VECTOR = ('fmov', 'mov.s', 'neg.4s', 'ushl.4s', 'eor.16b', 'add.4s')


def arm_index_vector(replay, op, args):
    dest = args[0]
    if op == 'fmov':
        if not re.fullmatch(r's\d+', dest) or not re.fullmatch(r'w\d+', args[1]):
            raise ValueError('native FORS index vector uses a different scalar register width')
        replay.qwrite(dest, bits(replay.arm_read(args[1]), 32))
    elif op == 'mov.s':
        vector, lane = re.fullmatch(r'(v\d+)\[(\d)\]', dest).groups()
        at = int(lane) * 32
        word = replay.qread(vector, 128)
        replay.qwrite(vector, word[:at] + bits(replay.arm_read(args[1]), 32) + word[at + 32:])
    elif op == 'neg.4s':
        replay.qwrite(dest, flatten(bits(-number(word), 32) for word in groups(replay.qread(args[1], 128), 32)))
    elif op == 'ushl.4s':
        words, counts = [groups(replay.qread(arg, 128), 32) for arg in args[1:]]
        shifts = [int.from_bytes(bytes([number(word[:8])]), 'little', signed=True) for word in counts]
        replay.qwrite(dest, flatten(shifted(word, shift) for word, shift in zip(words, shifts)))
    elif op == 'eor.16b':
        replay.qwrite(dest, xor_word(replay.qread(args[1], 128), replay.qread(args[2], 128)))
    elif op == 'add.4s':
        left, right = [groups(replay.qread(arg, 128), 32) for arg in args[1:]]
        replay.qwrite(dest, flatten(add_word(x, y, 32) for x, y in zip(left, right)))
    else:
        raise ValueError('native FORS worker uses an unsupported index-vector instruction')


def checked_parameter_fields():
    rust = HERE.parents[1] / 'rust' / 'src'
    sets = (rust / 'sets.rs').read_text()
    names = re.findall(r'parameter_set!\(shake_\w+, \[shake\] (SHA2_\w+),', sets)
    if len(names) != 6 or len(set(names)) != 6:
        raise ValueError('native FORS group replay expects six named SHAKE parameter sets')
    source = (rust / 'params.rs').read_text()
    support = {}
    for name in names:
        fields = re.search(rf'pub const {name}: Params = Params \{{([^}}]+)\}};', source)[1]
        values = {key: int(value) for key, value in re.findall(r'(\w+): (\d+)', fields)}
        support.setdefault(values['n'], []).append(values)
    if set(support) != {16, 24, 32} or any(len(pairs) != 2 for pairs in support.values()):
        raise ValueError('native FORS group replay expects two parameter sets at each digest width')
    return support


def checked_parameters():
    return {n: [(fields['k'], fields['a']) for fields in sets]
            for n, sets in checked_parameter_fields().items()}


class GroupReplay(HEADER['ArmHeaderReplay']):
    def __init__(self, obj, n, count, depth, first, active, height):
        super().__init__(obj, n, height, ())
        self.output_extent = 8 * n
        self.height, self.depth = height, depth
        self.less = self.equal = None
        self.called = False
        words = [CORE['symbolic_bits'](f'digit {tree}-', depth) + (0,) * (32 - depth)
                 for tree in range(count)]
        self.digits = flatten(words)
        trees = [first + min(lane, active - 1) for lane in range(8)]
        self.expected = flatten((('not', words[tree][height]),) + words[tree][height + 1:depth]
                                + bits(tree, 32 - depth) + (0,) * height for tree in trees)
        self.seed_args = (Address('secret seed'), Address('public seed'), Address('FORS address'))
        args = (Address('output'), Address('params'), Address('digits'), count, first, active, height, *self.seed_args)
        registers = tuple(f'x{i}' for i in range(8)) if self.arm else self.abi
        self.regs.update(zip(registers, args))
        self.stack.clear()
        start = 0 if self.arm else 40 if self.windows else 8
        for i, val in enumerate(args[len(registers):]):
            slot = len(registers) + i
            self.stack[start + i * 8] = (4 if slot == 6 else 8, val)

    def read(self, address, size):
        if isinstance(address, Address):
            if address.region == 'params':
                if address.offset != 28 or size != 4:
                    raise ValueError('native FORS group reads a different parameter field')
                return self.depth
            if address.region == 'digits':
                if size != 4 or address.offset % 4:
                    raise ValueError('native FORS group reads a partial or misaligned digit')
                start = address.offset * 8
                if not 0 <= start < start + 32 <= len(self.digits):
                    raise ValueError('native FORS group digit load is outside the slice')
                return self.digits[start:start + 32]
        return super().read(address, size)

    def compare(self, lhs, rhs):
        if not isinstance(lhs, int) or not isinstance(rhs, int):
            raise ValueError('native FORS group compares unresolved tree values')
        self.less = lhs < rhs
        self.equal = lhs == rhs

    def condition(self, name):
        if self.less is None or self.equal is None:
            raise ValueError('native FORS group has an unchecked condition')
        if name == 'lo':
            return self.less
        if name == 'ne':
            return not self.equal
        raise ValueError('native FORS group uses a different condition')

    def intel_read(self, operand, size):
        if operand == '%cl' and size == 1:
            return self.regs['%rcx'] & 255
        return super().intel_read(operand, size)

    def intel_step(self, op, args, literal):
        dest = args[-1] if args else None
        if op == 'cmpq':
            self.compare(self.intel_read(dest, 8), self.intel_read(args[0], 8))
        elif op in ('decq', 'sbbq', 'addq') and dest != '%rsp':
            left = self.intel_read(dest, 8)
            if op == 'decq':
                right = -1
            else:
                source = self.intel_read(args[0], 8)
                right = source if op == 'addq' else -source - int(self.condition('lo'))
            self.intel_write(dest, 8, (left + right) % (1 << 64))
            self.equal = None
            if op != 'decq':
                self.less = None
        elif op == 'cmovbq':
            if self.condition('lo'):
                self.intel_write(dest, 8, self.intel_read(args[0], 8))
        elif op == 'addl':
            value = add_word(self.intel_read(dest, 4), self.intel_read(args[0], 4), 32)
            self.intel_write(dest, 4, value)
            self.less = self.equal = None
        elif op in ('shll', 'shrl'):
            amount = self.intel_read(args[0], 1) & 31
            word = shifted(self.word(dest, 32), -amount if op == 'shrl' else amount)
            self.intel_write(dest, 4, word)
            self.less = self.equal = None
        elif op == 'xorl':
            self.intel_write(dest, 4, xor_word(self.word(dest, 32), self.word(args[0], 32)))
            self.less = self.equal = None
        elif op == 'psrld':
            shift = number(self.word(args[0], 64))
            result = flatten(shifted(word, -shift) for word in groups(self.word(dest, 128), 32))
            self.intel_write(dest, 16, result)
        elif op == 'pxor':
            self.intel_write(dest, 16, xor_word(self.word(args[0], 128), self.word(dest, 128)))
        else:
            super().intel_step(op, args, literal)
            if op in ('subq', 'addq', 'andl'):
                self.less = self.equal = None

    def scalar_arm(self, operand):
        return immediate(operand) if operand.startswith('#') else self.arm_read(operand)

    def arm_step(self, op, args):
        dest = args[0] if args else None
        reg = CORE['arm_register'](dest) if dest else None
        if op == 'cmp':
            self.compare(*[self.scalar_arm(arg) for arg in args])
        elif op == 'subs':
            source, amount = [self.scalar_arm(arg) for arg in args[1:]]
            self.compare(source, amount)
            self.regs[reg] = (source - amount) % (1 << 64)
        elif op in ('cinc', 'csel'):
            choice = self.condition(args[-1])
            first = self.arm_read(args[1])
            self.regs[reg] = (first + int(choice) if op == 'cinc' else first if choice else self.arm_read(args[2]))
        elif op == 'add' and len(args) == 3 and not args[2].startswith('#'):
            left, right = [self.arm_read(arg) for arg in args[1:]]
            self.regs[reg] = add_word(left, right, 32 if dest.startswith('w') else 64)
        elif op == 'lsl':
            value = bits(self.arm_read(args[1]), 32)
            self.regs[reg] = shifted(value, self.scalar_arm(args[2]) & 31)
        elif op == 'and' and dest.startswith('w'):
            self.regs[reg] = self.scalar_arm(args[1]) & self.scalar_arm(args[2])
        elif op == 'ldr' and (indexed := re.fullmatch(r'\[(x\d+), (x\d+), lsl #2\]', args[1])):
            addr = offset(self.arm_read(indexed[1]), 4 * self.arm_read(indexed[2]))
            self.regs[reg] = self.read(addr, 4)
        elif op in ARM_INDEX_VECTOR:
            arm_index_vector(self, op, args)
        else:
            super().arm_step(op, args)

    def branch(self, op, args):
        if op != ('b.hs' if self.arm else 'jae'):
            raise ValueError('native FORS group bounds branch changed')
        return int(args[-1], 16) if not self.condition('lo') else None

    def relocated_operand(self, obj, sec, pc, next_pc, op, args):
        return number(HEADER['rip_literal'](obj, sec, pc, next_pc, op, args))

    def cut_call(self, role):
        if role != 'node' or self.called:
            raise ValueError('native FORS group calls the node body out of sequence')
        out, sk, seed, addr, indices = [self.abi_operand(i) for i in range(5)]
        height = self.read(offset(self.regs[self.sp], 40), 4) if self.windows else self.abi_operand(5)
        if (out, sk, seed, addr, height) != (Address('output'), *self.seed_args, self.height):
            raise ValueError('native FORS group passes the wrong node context or height')
        if (self.regs[self.sp].offset + (0 if self.arm else 8)) % 16:
            raise ValueError('native FORS group node call has a misaligned stack')
        if (not isinstance(indices, Address) or indices.region != 'stack'
                or indices.offset % 4 or not self.regs[self.sp].offset <= indices.offset <= -32
                or self.read(indices, 32) != self.expected):
            raise ValueError('native FORS group passes different sibling indices')
        self.called = True
        self.return_from_call(out, self.output_extent, self.digest)

    def check_return(self):
        if not self.called:
            raise ValueError('native FORS group returns without the node result')
        CORE['NodeReplay'].check_return(self)


def check(objdump, path, target, functions):
    if target == 'aarch64-unknown-linux-gnu' or not target.startswith(('aarch64-', 'x86_64-')):
        return
    obj = CORE['OBJECT'](objdump.with_name('llvm-readobj'), path, target)
    decoder = CORE['DECODERS']['aarch64' if obj.arm else 'x86']
    for n, parameters in sorted(checked_parameters().items()):
        name = CORE['entry'](obj, functions, f'9shake_ops4simd16fors_group_levelKj{n:x}_')
        node = CORE['entry'](obj, functions, f'9shake_ops4simd10fors_nodesKj{n:x}_')
        roles = {CORE['address_of'](obj, node): 'node'}
        sec, first_pc = CORE['address_of'](obj, name)
        code, _ = decoder(objdump, path, name)
        for count, depth in parameters:
            for first in range(0, count, 8):
                active = min(8, count - first)
                for height in range(depth):
                    replay = GroupReplay(obj, n, count, depth, first, active, height)
                    actual = CORE['branches'](obj, code, sec, first_pc, roles, replay)
                    if actual != {('node', 'return')}:
                        raise ValueError('native FORS group has a different node call trace')
