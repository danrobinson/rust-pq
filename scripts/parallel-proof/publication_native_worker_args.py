"""Follow a native SHAKE worker's first packed level ticket and its publications."""

from dataclasses import dataclass
from functools import partial
from pathlib import Path
import re
import runpy


HERE = Path(__file__).resolve().parent
GROUP = runpy.run_path(str(HERE / 'publication_native_group.py'))
HEADER = GROUP['HEADER']
CORE = HEADER['CORE']
Address, bits, immediate = (CORE[key] for key in ('Address', 'bits', 'immediate'))


@dataclass(frozen=True)
class Ticket:
    scale: int
    byte: int = 0

    def __add__(self, delta):
        if not isinstance(delta, int):
            return NotImplemented
        return Ticket(self.scale, self.byte + delta)


@dataclass(frozen=True)
class LoopFrame:
    pc: int
    registers: dict
    stack: dict
    stack_bits: dict

    @classmethod
    def capture(cls, pc, replay):
        def independent(value):
            if isinstance(value, Address):
                return independent(value.offset)
            return value is not None and not isinstance(value, Ticket)

        return cls(pc, {reg: value for reg, value in replay.regs.items() if independent(value)},
                   {at: (size, value) for at, (size, value) in replay.stack.items() if independent(value)},
                   dict(replay.stack_bits))

    def common(self, other):
        if other is None or self.pc != other.pc:
            raise ValueError('native packed worker does not rejoin the same ticket claim')

        def agree(left, right):
            return {key: value for key, value in left.items() if right.get(key) == value}

        return LoopFrame(self.pc, agree(self.registers, other.registers), agree(self.stack, other.stack),
                         agree(self.stack_bits, other.stack_bits))

    def restore(self, replay):
        replay.regs = dict(self.registers)
        replay.stack = dict(self.stack)
        replay.stack_bits = dict(self.stack_bits)
        # On x86 the cut is at XADD after the separately decoded LOCK prefix.
        replay.locked = not replay.arm
        replay.on_backedge = True


def add(left, right):
    if isinstance(left, Address):
        return Address(left.region, add(left.offset, right))
    if isinstance(right, Address):
        return add(right, left)
    if isinstance(left, Ticket) and isinstance(right, Ticket):
        return Ticket(left.scale + right.scale, left.byte + right.byte)
    if isinstance(left, Ticket) and isinstance(right, int):
        return Ticket(left.scale, left.byte + right)
    if isinstance(right, Ticket):
        return add(right, left)
    if isinstance(left, int) and isinstance(right, int):
        return left + right
    return None


def scale(value, factor):
    if isinstance(value, Address) and factor == 1:
        return value
    if isinstance(value, Ticket):
        return Ticket(value.scale * factor, value.byte * factor)
    if isinstance(value, int):
        return value * factor
    return None


CAPTURE = {
    i * 8: Address(name) for i, name in enumerate(
        ('next', 'job vector', 'layers', 'secret seed', 'public seed', 'xmss cells',
         'params', 'digit vector', 'FORS address', 'row stride', 'FORS cells'))
}
QUEUE_LENGTH = Address('job count')
DIGIT_LENGTH = Address('digit count')
FORS_CELL_LENGTH = Address('FORS cell count')
XMSS_CELL_LENGTH = Address('XMSS cell count')
LAYER_LENGTH = Address('layer count')
CONSUMED_OPTION_TAG = Address('consumed option tag')
ACQUIRED_CELL_STATE = Address('acquired cell state')
LINUX_FETCH_ADD = '__aarch64_ldadd8_relax'


def check_linux_claim_helper(code, relocations):
    feature = '__aarch64_have_lse_atomics'
    # Both paths return the old word in x0. A rejected exclusive store
    # reloads the word while retaining the original increment in x16.
    expected = {
        0x00: ('adrp', ['x16', '0x0']),
        0x04: ('ldrb', ['w16', '[x16]']),
        0x08: ('cbz', ['w16', '0x14']),
        0x0c: ('ldadd', ['x0', 'x0', '[x1]']),
        0x10: ('ret', []),
        0x14: ('mov', ['x16', 'x0']),
        0x18: ('ldxr', ['x0', '[x1]']),
        0x1c: ('add', ['x17', 'x0', 'x16']),
        0x20: ('stxr', ['w15', 'x17', '[x1]']),
        0x24: ('cbnz', ['w15', '0x18']),
        0x28: ('ret', []),
    }
    if code != expected or relocations != {
        0x00: ('R_AARCH64_ADR_PREL_PG_HI21', feature),
        0x04: ('R_AARCH64_LDST8_ABS_LO12_NC', feature),
    }:
        raise ValueError('Linux Arm native relaxed fetch-add does not match its LSE and exclusive paths')


class WorkerReplay(HEADER['ArmHeaderReplay']):
    feature_result = 1

    def __init__(self, obj, n, observed, inside):
        super().__init__(obj, n, 0, ())
        self.inside = inside
        self.observed = observed
        self.compare_kind, self.less, self.equal = None, None, None
        self.fetched = False
        self.bound = False
        self.exhausted = False
        self.locked = False
        self.tags = self.calls = self.feature_reads = 0
        self.regs[self.abi[0]] = Address('capture')
        self.stack.clear()
        self.stack_bits.clear()
        self.field = {0: 1, 4: CORE['symbolic_bits']('job height-', 32),
                      8: CORE['symbolic_bits']('first tree-', 64),
                      16: CORE['symbolic_bits']('active lanes-', 64)}

    def read(self, addr, size):
        if isinstance(addr, Address) and addr.region == 'secret seed':
            start = addr.offset * 8
            end = start + size * 8
            if not 0 <= start <= end <= len(self.secret):
                raise ValueError('native SHAKE worker reads beyond its seed buffer')
            return self.secret[start:end]
        if isinstance(addr, Address):
            at = addr.offset
            if addr.region == 'capture' and size == 8 and at in CAPTURE:
                return CAPTURE[at]
            if addr.region == 'job vector' and size == 8 and at in (8, 16):
                return Address('jobs') if at == 8 else QUEUE_LENGTH
            if addr.region == 'digit vector' and size == 8 and at in (8, 16):
                return Address('FORS digits') if at == 8 else DIGIT_LENGTH
            if addr.region == 'jobs':
                if not self.bound or not isinstance(at, Ticket) or at.scale != 24:
                    raise ValueError('native SHAKE worker reads a job other than its bounded ticket')
                if at.byte == 0 and size == 4:
                    self.tags += 1
                if size == (4 if at.byte in (0, 4) else 8) and at.byte in self.field:
                    return self.field[at.byte]
                raise ValueError('native SHAKE worker reads an unexpected job field')
            if addr.region == 'FORS address' and isinstance(at, int) and 0 <= at <= at + size <= 32:
                return self.input_address[at * 8:(at + size) * 8]
            if addr == Address('AVX-512 byte') and size == 1:
                self.feature_reads += 1
                return self.observed
        return super().read(addr, size)

    def claim(self, address, increment):
        if self.fetched or address != Address('next') or increment != 1:
            raise ValueError('native SHAKE worker does not claim one ticket from its captured counter')
        self.fetched = True
        return Ticket(1)

    def return_from_call(self, address=None, size=0, result=None):
        super().return_from_call(address, size, result)
        self.compare_kind, self.less, self.equal = None, None, None

    def compare(self, left, right):
        if (left, right) == (Ticket(1), QUEUE_LENGTH):
            if not self.fetched or self.bound:
                raise ValueError('native SHAKE worker checks the wrong ticket bound')
            self.compare_kind, self.less, self.equal = 'range', self.inside, False
        elif isinstance(left, int) and isinstance(right, int):
            self.compare_kind, self.less, self.equal = 'scalar', left < right, left == right
        else:
            raise ValueError('native SHAKE worker compares unresolved operands')

    def branch(self, op, args):
        if op in ('b.hs', 'jae'):
            if self.compare_kind != 'range' or self.less is None:
                raise ValueError('native SHAKE worker bounds branch ignores its ticket and queue length')
            self.bound = self.less
            self.exhausted = not self.less
            return not self.less
        if op in ('cbz', 'cbnz'):
            value = self.arm_read(args[0])
            if not isinstance(value, int):
                raise ValueError('native SHAKE worker tests an unresolved dispatch value')
            return (value == 0) == (op == 'cbz')
        if op in ('je', 'jne', 'b.eq', 'b.ne') and self.compare_kind == 'scalar' and self.equal is not None:
            return self.equal == (op in ('je', 'b.eq'))
        raise ValueError(f'native SHAKE worker uses an unchecked branch: {op}')

    def intel_address(self, operand):
        expr = re.fullmatch(r'(-?(?:0x[0-9a-f]+|\d+))?\((%\w+)?(?:,(%\w+)(?:,(\d+))?)?\)', operand)
        if not expr or not (expr[2] or expr[3]):
            return None
        base = self.regs.get(CORE['x86_register'](expr[2])) if expr[2] else 0
        delta = immediate(expr[1]) if expr[1] else 0
        if expr[3]:
            delta = add(delta, scale(self.regs.get(CORE['x86_register'](expr[3])), int(expr[4] or 1)))
        return add(base, delta)

    def intel_read(self, operand, size):
        if size == 1:
            if operand in ('%al', '%sil', '%dil', '%bpl', '%spl'):
                reg = '%rax' if operand == '%al' else '%r' + operand[1:3]
                return CORE['narrow'](self.regs.get(reg), 8)
            if re.fullmatch(r'%r(?:[89]|1[0-5])b', operand):
                return CORE['narrow'](self.regs.get(operand[:-1]), 8)
        value = super().intel_read(operand, size)
        if size <= 8 and isinstance(value, tuple) and all(bit in (0, 1) for bit in value):
            return sum(bit << i for i, bit in enumerate(value))
        return value

    def intel_fetch_args(self, args):
        if not self.locked:
            raise ValueError('native SHAKE ticket XADD is missing its lock prefix')
        return self.intel_address(args[1]), self.intel_read(args[0], 8)

    def intel_step(self, op, args, literal):
        if op == 'lock':
            if self.locked:
                raise ValueError('native SHAKE ticket fetch has a duplicate lock prefix')
            self.locked = True
            return
        if op == 'xaddq':
            ticket = self.claim(*self.intel_fetch_args(args))
            self.locked = False
            self.intel_write(args[0], 8, ticket)
        elif op == 'cmpq' or op == 'cmpl' or op == 'cmpb':
            size = {'cmpq': 8, 'cmpl': 4, 'cmpb': 1}[op]
            self.compare(self.intel_read(args[1], size), self.intel_read(args[0], size))
        elif op in ('testl', 'testb') and args[0] == args[1]:
            self.compare(self.intel_read(args[0], 4 if op == 'testl' else 1), 0)
        elif op == 'movzbl':
            value = self.intel_read(args[0], 1) if literal is None else literal
            if isinstance(value, int):
                self.intel_write(args[1], 4, value)
            elif isinstance(value, tuple) and len(value) == 8:
                self.intel_write(args[1], 4, value + (0,) * 24)
            else:
                raise ValueError('native SHAKE worker byte load is unresolved')
        elif op == 'xorps' and args[0] == args[1]:
            self.intel_write(args[1], 16, 0)
        else:
            if not op.startswith(('mov', 'lea', 'push', 'pop', 'nop')):
                self.compare_kind, self.less, self.equal = None, None, None
            super().intel_step(op, args, literal)

    def arm_fetch_args(self, args):
        if not all(re.fullmatch(r'x\d+', arg) for arg in args[:2]):
            raise ValueError('native Arm worker does not claim a 64-bit ticket')
        base = re.fullmatch(r'\[(x\d+)\]', args[2])[1]
        return self.arm_read(base), self.arm_read(args[0])

    def arm_step(self, op, args):
        if op == 'ldadd':
            self.regs[args[1]] = self.claim(*self.arm_fetch_args(args))
        elif op == 'cmp':
            left, right = [immediate(arg) if arg.startswith('#') else self.arm_read(arg) for arg in args]
            self.compare(left, right)
        elif op == 'madd':
            dest, first, multiplier, base = args
            self.regs[dest] = add(self.arm_read(base), scale(self.arm_read(first), self.arm_read(multiplier)))
        else:
            super().arm_step(op, args)

    def relocated(self, obj, sec, pc, nxt, op, args, cache):
        refs = obj.code_relocations(sec, pc, nxt)
        if not refs:
            return None
        [(at, ref)] = refs
        if obj.arm:
            raise ValueError('native SHAKE worker prefix has an unchecked Arm relocation')
        if ref.symbol != cache:
            if op in ('movdqa', 'movaps'):
                return HEADER['rip_literal'](obj, sec, pc, nxt, op, args)
            raise ValueError('native SHAKE worker prefix has an unchecked data relocation')
        loc = pc - obj.sections[sec].address
        if nxt - pc != 7 or at != loc + 3 or obj.word(sec, at, 4):
            raise ValueError('native SHAKE worker feature displacement changed')
        if obj.apple or obj.windows:
            kind = 'X86_64_RELOC_SIGNED' if obj.apple else 'IMAGE_REL_AMD64_REL32'
            if (op != 'movzbl' or ref.kind != kind or ref.addend
                    or obj.apple and ref.mach_attributes != (1, 2, 1, 0)):
                raise ValueError('native SHAKE worker feature load changed')
            return self.read(Address('AVX-512 byte'), 1)
        if op != 'movq' or ref.kind != 'R_X86_64_GOTPCREL' or ref.addend != -4:
            raise ValueError('native SHAKE worker feature GOT load changed')
        return Address('AVX-512 byte')

    def check_group(self):
        if not self.bound or self.tags != 1:
            raise ValueError('native SHAKE worker calls its group without a bounded level ticket')
        if self.arm:
            args = [self.regs.get(f'x{i}') for i in range(8)]
            args.extend(self.read(add(self.regs[self.sp], i), 8) for i in (0, 8))
        else:
            args = [self.regs.get(reg) for reg in self.abi]
            start = 32 if self.windows else 0
            for number in range(len(args), 10):
                args.append(self.read(add(self.regs[self.sp], start), 4 if number == 6 else 8))
                start += 8
        output, params, digits, length, first, active, height, sk, seed, address = args
        expected = (CAPTURE[48], Address('FORS digits'), DIGIT_LENGTH, self.field[8], self.field[16],
                    bits(self.field[4], 32), CAPTURE[24], CAPTURE[32])
        actual = (params, digits, length, first, active, bits(height, 32), sk, seed)
        bad = [name for name, found, want in zip(
            ('parameters', 'digits', 'length', 'first tree', 'active lanes', 'height', 'secret seed', 'public seed'),
            actual, expected) if found != want]
        if bad:
            raise ValueError(f'native SHAKE worker forwards different packed group arguments (N={self.n}): {bad}')
        if address != CAPTURE[64] and self.read(address, 32) != self.input_address:
            raise ValueError('native SHAKE worker forwards a different FORS address')
        outgoing = 16 if self.arm else 80 if self.windows else 32
        if (not isinstance(output, Address) or output.region != 'stack'
                or not self.regs[self.sp].offset + outgoing <= output.offset <= -8 * self.n):
            raise ValueError('native SHAKE worker group call uses a different output extent')
        self.disjoint(output, 8 * self.n, address, 32)
        return output

    def feature_init(self):
        if self.observed != 255 or self.feature_reads != 1 or self.calls:
            raise ValueError('native SHAKE worker probe is called without an uninitialized observation')
        self.calls += 1
        self.return_from_call()
        self.regs['%rax'] = self.feature_result


class PackedWorkerReplay(WorkerReplay):
    separate_option = True

    def __init__(self, obj, n, count, depth, first, active, height, inside, observed=None):
        super().__init__(obj, n, observed, inside)
        self.apple = obj.apple
        self.count, self.depth = count, depth
        self.field.update({4: height, 8: first, 16: active})
        self.group_width = 3 if obj.arm and not obj.apple else 8
        self.active_lanes = active
        self.cell_region = 'FORS cell data'
        self.cell_length = FORS_CELL_LENGTH
        self.cell_count = count * (depth + 1)
        self.cell_stride = n + (8 if self.apple else 4)
        self.state_offset = 0 if self.apple and n == 24 else n
        self.on_backedge = False
        self.node_output = None
        self.result = None
        self.published = 0
        self.cell_bound = self.cell_read = self.cell_tested = False
        self.pending_option = None

    def read(self, addr, size):
        if addr == CAPTURE[72] and size == 8:
            return self.depth + 1
        if addr == Address('FORS cells', 8) and size == 8:
            return Address('FORS cell data')
        if addr == Address('FORS cells', 16) and size == 8:
            return FORS_CELL_LENGTH
        return super().read(addr, size)

    def slot(self):
        return (self.field[8] + self.published) * (self.depth + 1) + self.field[4] + 1

    def cell(self):
        return Address(self.cell_region, self.slot() * self.cell_stride)

    def compare(self, left, right):
        if right == self.cell_length:
            if (self.node_output is None or left != self.slot() or self.published >= self.active_lanes
                    or not 0 <= left < self.cell_count):
                raise ValueError(f'native worker checks a different {self.cell_region.split()[0]} cell index')
            self.compare_kind, self.less, self.equal = 'cell', True, False
        else:
            super().compare(left, right)

    def acquire(self, address, size):
        if (not self.cell_bound or self.cell_read or size != (8 if self.apple else 4)
                or address != add(self.cell(), self.state_offset)):
            raise ValueError(f'native worker acquires a different {self.cell_region.split()[0]} cell state')
        self.cell_read = True
        return 3

    def node_return(self):
        self.node_output = self.check_group()
        origin = 'loop' if self.on_backedge else 'entry'
        name = f'{origin} result {self.published}-'
        self.result = CORE['symbolic_bits'](name, self.group_width * self.n * 8)
        self.return_from_call(self.node_output, self.group_width * self.n, self.result)

    def result_lane(self):
        return 0 if self.group_width == 1 else self.published

    def publish(self):
        dst, option = (self.regs.get(reg) for reg in self.abi[:2])
        floor = self.regs[self.sp].offset + (32 if self.windows else 0)
        if (not self.cell_bound or not self.cell_read or self.pending_option is not None or dst != self.cell()
                or not isinstance(option, Address) or option.region != 'stack'
                or not floor <= option.offset <= -(self.n + 1)
                or self.read(option, 1) != 1):
            raise ValueError('native packed worker initializes a different cell or option')
        if self.separate_option:
            self.disjoint(self.node_output, self.group_width * self.n, option, self.n + 1)
        start = self.result_lane() * self.n * 8
        if self.read(add(option, 1), self.n) != self.result[start:start + self.n * 8]:
            raise ValueError(f'native worker publishes different {self.cell_region.split()[0]} lane bytes')
        self.published += 1
        self.cell_bound = self.cell_read = self.cell_tested = False
        self.pending_option = option
        self.return_from_call(option, 1, 0)

    def check_reentry(self, address, increment):
        if (self.published != self.active_lanes or self.cell_bound or self.cell_read or self.pending_option is not None
                or (address, increment) != (CAPTURE[0], 1)):
            raise ValueError('native packed worker reclaims before publishing exactly its active lanes')


class ArmWorkerReplay(PackedWorkerReplay):
    def builtin_claim(self):
        claimed = self.claim(self.regs.get('x1'), self.regs.get('x0'))
        # Both checked helper paths use integer registers only.
        vectors = {reg: value for reg, value in self.regs.items() if reg.startswith('q')}
        self.return_from_call()
        self.regs.update(vectors)
        self.regs['x0'] = claimed

    def branch(self, op, args):
        if op == 'b.hs' and self.compare_kind == 'cell':
            self.cell_bound = True
            return False
        if op in ('tbz', 'tbnz'):
            if (self.pending_option is None or self.regs.get(CORE['arm_register'](args[0])) != CONSUMED_OPTION_TAG
                    or immediate(args[1]) != 0):
                raise ValueError('native Arm worker tests a different consumed option tag')
            self.pending_option = None
            return op == 'tbz'
        if op in ('cbz', 'cbnz') and self.regs.get(CORE['arm_register'](args[0])) == CONSUMED_OPTION_TAG:
            if self.pending_option is None:
                raise ValueError('native Arm worker reuses a consumed option tag')
            self.pending_option = None
            return op == 'cbz'
        if op == 'b.hs' and self.compare_kind == 'scalar':
            if not self.bound or self.tags != 1:
                raise ValueError('native Arm worker checks a scalar bound before selecting the ticket')
            return not self.less
        return super().branch(op, args)

    def arm_address(self, operand):
        source, imm = re.fullmatch(r'\[(\w+)(?:, (#-?\w+))?\]', operand).groups()
        return add(self.arm_read(source), immediate(imm) if imm else 0)

    def arm_step(self, op, args):
        if op in ('ldar', 'ldapr', 'ldapur'):
            expected_ops = ('ldapr', 'ldapur') if self.apple else ('ldar',)
            if op not in expected_ops or args[0][0] not in ('w', 'x'):
                raise ValueError('native Arm worker uses a different acquire instruction')
            width = 8 if args[0].startswith('x') else 4
            self.regs[CORE['arm_register'](args[0])] = self.acquire(self.arm_address(args[1]), width)
            return
        if op == 'orr':
            addr, mask = self.arm_read(args[1]), immediate(args[2])
            if not isinstance(addr, Address) or addr.region != 'stack' or not 0 <= mask < 16:
                raise ValueError('native Arm worker uses unprojected OR arithmetic')
            self.regs[CORE['arm_register'](args[0])] = Address(addr.region, addr.offset | mask)
            return
        if op in ('ldrb', 'ldurb', 'strb', 'sturb'):
            addr = self.arm_address(args[1])
            if op.startswith('ld'):
                value = self.read(addr, 1)
                if self.pending_option is not None and addr == self.pending_option and value == 0:
                    value = CONSUMED_OPTION_TAG
                self.regs[CORE['arm_register'](args[0])] = value
            else:
                self.write(addr, 1, self.arm_read(args[0]))
            return
        if op in ('lsl', 'lsr', 'eor'):
            reg = CORE['arm_register'](args[0])
            scalar = lambda arg: immediate(arg) if arg.startswith('#') else self.arm_read(arg)
            width = 32 if args[0].startswith('w') else 64
            value = self.arm_read(args[1])
            if op in ('lsl', 'lsr'):
                shift = scalar(args[2]) & (width - 1)
                if isinstance(value, int):
                    result = (value << shift if op == 'lsl' else value >> shift) % (1 << width)
                else:
                    result = GROUP['shifted'](bits(value, width), shift if op == 'lsl' else -shift)
                self.regs[reg] = result
                return
            if op == 'eor':
                self.regs[reg] = GROUP['xor_word'](bits(value, width), bits(scalar(args[2]), width))
                return
        if op in ('add', 'sub', 'mul') and len(args) >= 3 and not args[2].startswith('#'):
            first, second = map(self.arm_read, args[1:3])
            if len(args) == 4:
                shift, = re.fullmatch(r'lsl (#\w+)', args[3]).groups()
                second = scale(second, 1 << immediate(shift))
            width = 32 if args[0].startswith('w') else 64
            if op == 'add':
                value = add(first, second) if width == 64 and isinstance(first, Address) else GROUP['add_word'](
                    first, second, width)
            elif isinstance(first, int) and isinstance(second, int):
                value = (first - second if op == 'sub' else first * second) % (1 << width)
            else:
                raise ValueError('native Arm worker has unresolved index arithmetic')
            self.regs[CORE['arm_register'](args[0])] = value
            return
        if op == 'neg' and args[0].startswith('x'):
            value = self.arm_read(args[1])
            if not isinstance(value, int):
                raise ValueError('native Arm worker has an unresolved negated cutoff')
            self.regs[args[0]] = -value % (1 << 64)
            return
        super().arm_step(op, args)


class InlineForsReplay(PackedWorkerReplay):
    def __init__(self, obj, n, count, depth, first, active, height, inside, observed=None):
        super().__init__(obj, n, count, depth, first, active, height, inside, observed)
        self.digit_words = [CORE['symbolic_bits'](f'inline digit {tree}-', depth) + (0,) * (32 - depth)
                            for tree in range(count)]
        self.digits = HEADER['flatten'](self.digit_words)
        self.trees = [first + min(lane, active - 1) for lane in range(self.group_width)]

    def node_height(self):
        return self.field[4]

    def read(self, addr, size):
        if addr == Address('digit vector', 16) and size == 8:
            return self.count
        if addr == Address('params', 28) and size == 4:
            return self.depth
        if isinstance(addr, Address) and addr.region == 'FORS digits':
            start = addr.offset * 8
            end = start + size * 8
            if not 0 <= start <= end <= len(self.digits):
                raise ValueError('native worker reads beyond its FORS digit buffer')
            return self.digits[start:end]
        return super().read(addr, size)

    def siblings(self, level):
        return HEADER['flatten']((('not', self.digit_words[tree][level]),)
                                 + self.digit_words[tree][level + 1:self.depth]
                                 + bits(tree, 32 - self.depth) + (0,) * level for tree in self.trees)


class ArmInlineLevelReplay(InlineForsReplay, ArmWorkerReplay):
    def arm_step(self, op, args):
        if op in GROUP['ARM_INDEX_VECTOR']:
            GROUP['arm_index_vector'](self, op, args)
            return
        if op == 'ld1r.2d':
            vector, = re.fullmatch(r'\{ (v\d+) \}', args[0]).groups()
            base, = re.fullmatch(r'\[(x\d+)\]', args[1]).groups()
            ptr = self.arm_read(base)
            value = bits(self.read(ptr, 8), 64)
            if value is None:
                raise ValueError('native Arm worker broadcasts an unresolved 64-bit word')
            self.qwrite(vector, value * 2)
            if len(args) == 3:
                self.regs[base] = add(ptr, immediate(args[2]))
            return
        if op == 'and' and args[0].startswith('w'):
            value = self.arm_read(args[1])
            if not isinstance(value, int):
                raise ValueError('native Arm worker masks an unresolved shift count')
            self.regs[CORE['arm_register'](args[0])] = value & immediate(args[2])
            return
        if op in ('subs', 'cinc', 'csel', 'ldr'):
            reg = CORE['arm_register'](args[0])
            scalar = lambda arg: immediate(arg) if arg.startswith('#') else self.arm_read(arg)
            if op == 'subs':
                val, delta = (scalar(arg) for arg in args[1:])
                self.compare(val, delta)
                self.regs[reg] = (val - delta) % (1 << 64)
                return
            if op in ('cinc', 'csel'):
                if self.compare_kind != 'scalar' or self.equal is None or args[-1] not in ('lo', 'ne'):
                    raise ValueError('native Arm worker uses an unchecked lane clip')
                choice = self.less if args[-1] == 'lo' else not self.equal
                first = self.arm_read(args[1])
                self.regs[reg] = first + int(choice) if op == 'cinc' else first if choice else self.arm_read(args[2])
                return
            if op == 'ldr' and (indexed := re.fullmatch(r'\[(x\d+), (x\d+), lsl #2\]', args[1])):
                addr = add(self.arm_read(indexed[1]), scale(self.arm_read(indexed[2]), 4))
                self.regs[reg] = self.read(addr, 4)
                return
        super().arm_step(op, args)

    def check_group(self):
        if not self.bound or self.tags != 1:
            raise ValueError('native Arm worker calls its node without a bounded level ticket')
        split = self.n == 16 and not self.apple
        args = [self.regs.get(f'x{i}') for i in range(7 if split else 6)]
        output, *sk, seed, address, indices, height = args
        expected = [self.secret[:64], self.secret[64:]] if split else [CAPTURE[24]]
        level = self.node_height()
        if sk != expected or (seed, height) != (CAPTURE[32], level):
            raise ValueError('native Arm worker forwards different packed node context')
        if address != CAPTURE[64] and (
                not isinstance(address, Address) or address.region != 'stack'
                or not self.regs[self.sp].offset <= address.offset <= -32
                or self.read(address, 32) != self.input_address):
            raise ValueError('native Arm worker forwards a different packed node address')
        output_bytes, index_bytes = self.group_width * self.n, self.group_width * 4
        if (not isinstance(output, Address) or output.region != 'stack'
                or not self.regs[self.sp].offset <= output.offset <= -output_bytes
                or not isinstance(indices, Address) or indices.region != 'stack'
                or indices.offset % 4 or self.read(indices, index_bytes) != self.siblings(level)):
            raise ValueError('native Arm worker forwards a different output or sibling array')
        self.disjoint(output, output_bytes, indices, index_bytes)
        self.disjoint(output, output_bytes, address, 32)
        return output


class PackedSmallReplay(InlineForsReplay):
    separate_option = False

    def __init__(self, obj, n, count, depth, tree, active, observed):
        cutoff = min(depth, 7)
        super().__init__(obj, n, count, depth, tree, active, cutoff, True, observed)
        self.field[0] = 2
        self.active_lanes = active * (cutoff + 1)

    def result_lane(self):
        return self.published % self.field[16]

    def slot(self):
        column, lane = divmod(self.published, self.field[16])
        return (self.field[8] + lane) * (self.depth + 1) + column

    def node_height(self):
        column, lane = divmod(self.published, self.field[16])
        if not 1 <= column <= self.field[4] or lane != 0:
            raise ValueError('native worker calls a node outside its packed small-height order')
        return column - 1

    def prf_indices(self):
        return [self.digit_words[tree][:self.depth] + bits(tree, 32 - self.depth) for tree in self.trees]

    def prf_records(self):
        base = self.input_address[:96] + bits(6, 32) + self.input_address[128:160] + bits(0, 32)
        return [base + index for index in self.prf_indices()]

    def call_buffer(self, address, size, outgoing):
        return (isinstance(address, Address) and address.region == 'stack'
                and self.regs[self.sp].offset + outgoing <= address.offset <= -size)

    def short_prf(self):
        output, seed, records, message = (self.regs.get(reg) for reg in self.abi[:4])
        length = self.group_width * self.n
        outgoing = 32 if self.windows else 0
        if (not self.bound or self.tags != 1 or self.published or self.node_output is not None
                or seed != CAPTURE[32] or not self.call_buffer(output, length, outgoing)
                or not self.call_buffer(records, 32 * self.group_width, outgoing)
                or not self.call_buffer(message, length, outgoing)):
            raise ValueError('native worker calls the packed PRF with different pointers')
        if [self.read(add(records, i * 32), 28) for i in range(self.group_width)] != self.prf_records():
            raise ValueError('native worker passes different packed PRF address records')
        if self.read(message, length) != self.secret * self.group_width:
            raise ValueError('native worker passes different packed PRF secret bytes')
        self.disjoint(output, length, records, 32 * self.group_width)
        self.disjoint(output, length, message, length)
        origin = 'loop' if self.on_backedge else 'entry'
        self.result = CORE['symbolic_bits'](f'{origin} packed PRF result-', length * 8)
        self.node_output = output
        self.return_from_call(output, length, self.result)

    def publish(self):
        super().publish()
        if self.published < self.active_lanes and self.result_lane() == 0:
            self.node_output = None


class ArmPackedSmallReplay(PackedSmallReplay, ArmInlineLevelReplay):
    def __init__(self, obj, n, count, depth, tree, active, observed, header=None, permute=None, secret_helper=None, short=None):
        super().__init__(obj, n, count, depth, tree, active, observed)
        self.header_target, self.permute_target = header, permute
        self.secret_target = secret_helper
        self.short_target = short
        self.prf_buffer = None

    def secret_helper(self):
        output, sk, seed, address, indices = [self.regs.get(f'x{i}') for i in range(5)]
        output_bytes, index_bytes = self.group_width * self.n, self.group_width * 4
        if (not self.bound or self.tags != 1 or self.published or self.node_output is not None
                or (sk, seed, address) != (CAPTURE[24], CAPTURE[32], CAPTURE[64])
                or not isinstance(output, Address) or output.region != 'stack'
                or not isinstance(indices, Address) or indices.region != 'stack'
                or self.read(indices, index_bytes) != HEADER['flatten'](self.prf_indices())):
            raise ValueError('native Arm worker passes different inputs to the packed secret helper')
        self.disjoint(output, output_bytes, indices, index_bytes)
        origin = 'loop' if self.on_backedge else 'entry'
        self.result = CORE['symbolic_bits'](f'{origin} packed PRF result-', output_bytes * 8)
        self.node_output = output
        self.return_from_call(output, output_bytes, self.result)

    def prf_state(self, include_secret):
        sha = CORE['SHAKE']
        prefixes = [self.public + sha['address_bytes'](record) + (self.secret if include_secret else ())
                    for record in self.prf_records()]
        return sha['padded_state'](prefixes, 2 * self.n + 32)

    def make_header(self):
        output, seed, records, size = [self.regs.get(f'x{i}') for i in range(4)]
        if (not self.bound or self.tags != 1 or self.published or self.prf_buffer is not None
                or seed != CAPTURE[32] or size != 2 * self.n + 32
                or not isinstance(output, Address) or output.region != 'stack'
                or not isinstance(records, Address) or records.region != 'stack'):
            raise ValueError('native Arm worker builds a different packed PRF header')
        state_bytes = 200 * self.group_width
        self.disjoint(output, state_bytes, records, 32 * self.group_width)
        if [self.read(add(records, i * 32), 28) for i in range(self.group_width)] != self.prf_records():
            raise ValueError('native Arm worker passes different packed PRF address records')
        self.prf_buffer = output
        self.return_from_call(output, state_bytes, self.prf_state(False))

    def permute_prf(self):
        state = self.regs.get('x0')
        state_bytes = 200 * self.group_width
        if (self.prf_buffer is None or state != self.prf_buffer or self.node_output is not None or self.published
                or self.read(state, state_bytes) != self.prf_state(True)):
            raise ValueError('native Arm worker permutes a different packed PRF state')
        origin = 'loop' if self.on_backedge else 'entry'
        image = CORE['symbolic_bits'](f'{origin} packed PRF state-', state_bytes * 8)
        words = HEADER['groups'](image, 64)
        self.result = HEADER['flatten'](words[row * self.group_width + lane]
                                        for lane in range(self.group_width) for row in range(self.n // 8))
        self.node_output = state
        self.return_from_call(state, state_bytes, image)


class XmssWorkerReplay(PackedWorkerReplay):
    def __init__(self, obj, n, params, active_layers, layer, height):
        super().__init__(obj, n, params['k'], params['a'], layer, 1, height, True)
        self.group_width = 1
        self.cell_region = 'XMSS cell data'
        self.cell_length = XMSS_CELL_LENGTH
        self.cell_count = active_layers * params['hp']
        self.field.update({0: 0, 16: layer * params['hp'] + height})
        self.layer_count = params['d']
        self.layer_ok = False
        self.layer_address = CORE['symbolic_bits']('XMSS layer address-', 32 * 8)
        hp = params['hp']
        words = CORE['symbolic_bits']('XMSS leaf-', hp)
        self.layer_leaf = words + (0,) * (32 - hp)
        self.sibling = (('not', words[height]),) + words[height + 1:] + (0,) * (32 - hp + height)

    def read(self, addr, size):
        if addr == Address('layers', 8) and size == 8:
            return Address('layer data')
        if addr == Address('layers', 16) and size == 8:
            return LAYER_LENGTH
        if addr == Address('xmss cells', 8) and size == 8:
            return Address(self.cell_region)
        if addr == Address('xmss cells', 16) and size == 8:
            return self.cell_length
        if isinstance(addr, Address) and addr.region == 'layer data':
            if not isinstance(addr.offset, int):
                raise ValueError('native XMSS worker uses an unresolved layer offset')
            at = addr.offset - 40 * self.field[8]
            if self.layer_ok and 0 <= at < at + size <= 32:
                return self.layer_address[at * 8:(at + size) * 8]
            if self.layer_ok and at == 32 and size == 4:
                return self.layer_leaf
            raise ValueError('native XMSS worker reads outside its selected layer')
        return super().read(addr, size)

    def compare(self, left, right):
        if right == LAYER_LENGTH:
            if not self.bound or self.tags != 1 or left != self.field[8] or not 0 <= left < self.layer_count:
                raise ValueError('native XMSS worker bounds a different layer')
            self.compare_kind, self.less, self.equal = 'layer', True, False
        else:
            super().compare(left, right)

    def branch(self, op, args):
        if op in ('b.hs', 'jae') and self.compare_kind == 'layer':
            self.layer_ok = True
            return False
        return super().branch(op, args)

    def slot(self):
        return self.field[16]

    def check_group(self):
        if not self.layer_ok or not self.bound or self.tags != 1:
            raise ValueError('native worker calls XMSS without a bounded layer ticket')
        output, sk, sibling, height, seed, address = self.xmss_args()
        split_seed = self.arm and not self.apple and self.n == 16
        expected_sk = [self.secret[:64], self.secret[64:]] if split_seed else [CAPTURE[24]]
        if (sk != expected_sk or (bits(sibling, 32), height, seed) != (self.sibling, self.field[4], CAPTURE[32])
                or self.read(address, 32) != self.layer_address):
            raise ValueError('native worker forwards different XMSS node inputs')
        outgoing = 48 if self.windows else 0
        if (not isinstance(output, Address) or output.region != 'stack'
                or not self.regs[self.sp].offset + outgoing <= output.offset <= -self.n):
            raise ValueError('native XMSS worker uses a different output extent')
        self.disjoint(output, self.n, address, 32)
        return output


class ArmXmssReplay(XmssWorkerReplay, ArmWorkerReplay):
    def xmss_args(self):
        split_seed = self.n == 16 and not self.apple
        args = [self.regs.get(f'x{i}') for i in range(7 if split_seed else 6)]
        output, *sk, sibling, height, seed, address = args
        return output, sk, sibling, height, seed, address


class IntelWorkerReplay(PackedWorkerReplay):
    option_compare_values = (0,)

    def branch(self, op, args):
        if op == 'jae' and self.compare_kind == 'cell':
            self.cell_bound = True
            return False
        if op in ('je', 'jne') and self.compare_kind == 'cell state':
            self.cell_tested = True
            return op == 'jne'
        if op in ('je', 'jne') and self.compare_kind == 'option':
            if self.pending_option is None:
                raise ValueError('native Intel worker reuses a consumed option test')
            self.pending_option = None
            return self.equal == (op == 'je')
        return super().branch(op, args)

    def intel_step(self, op, args, literal):
        if op in ('movl', 'movq') and '(' in args[0]:
            addr = self.intel_address(args[0])
            if isinstance(addr, Address) and addr.region == self.cell_region:
                if not re.fullmatch(r'%[er][a-z0-9]+', args[1]):
                    raise ValueError('native Intel worker uses a different acquire instruction')
                width = 8 if op == 'movq' else 4
                self.acquire(addr, width)
                self.regs[CORE['x86_register'](args[1])] = ACQUIRED_CELL_STATE
                return
        if op == 'movb' and '(' in args[1]:
            self.intel_write(args[1], 1, self.intel_read(args[0], 1))
            return
        if op == 'cmpb' and self.pending_option is not None:
            addr = self.intel_address(args[1])
            compared = self.intel_read(args[0], 1)
            if addr != self.pending_option or compared not in self.option_compare_values or self.read(addr, 1) != 0:
                raise ValueError('native Intel worker tests a different consumed option tag')
            self.compare_kind, self.less, self.equal = 'option', 0 < compared, compared == 0
            return
        if op in ('testl', 'testq') and args[0] == args[1]:
            if self.regs.get(CORE['x86_register'](args[0])) == ACQUIRED_CELL_STATE:
                self.compare_kind, self.less, self.equal = 'cell state', False, False
            else:
                self.compare(self.intel_read(args[0], 8 if op == 'testq' else 4), 0)
            return
        if op in ('addq', 'incq', 'decq', 'imulq'):
            dst = self.intel_read(args[-1], 8)
            src = 1 if op == 'incq' else -1 if op == 'decq' else self.intel_read(args[0], 8)
            self.compare_kind, self.less, self.equal = None, None, None
            if op in ('addq', 'incq', 'decq'):
                value = add(dst, src)
            elif isinstance(dst, int) and isinstance(src, int):
                value = dst * src
            else:
                raise ValueError('native Intel worker has unresolved index arithmetic')
            if isinstance(value, int):
                value %= 1 << 64
                if op == 'decq':
                    self.compare(value, 0)
            self.intel_write(args[-1], 8, value)
            return
        if op in ('shrl', 'shll', 'shrq', 'shlq', 'xorl', 'xorq', 'xorb', 'addl', 'subl', 'andl'):
            self.intel_index_step(op, args)
            return
        if op == 'pxor' and args[0] == args[1]:
            self.intel_write(args[1], 16, 0)
            return
        super().intel_step(op, args, literal)

    def intel_index_step(self, op, args):
        size = {'l': 4, 'q': 8, 'b': 1}[op[-1]]
        width = size * 8
        self.compare_kind, self.less, self.equal = None, None, None
        if op.startswith('xor') and args[0] == args[1] and args[0].startswith('%'):
            self.intel_write(args[1], size, 0)
            return
        dst = self.intel_read(args[1], size)
        src = CORE['narrow'](self.regs.get('%rcx'), 8) if args[0] == '%cl' else self.intel_read(args[0], size)
        word = bits(dst, width)
        if word is None or src is None:
            raise ValueError('native Intel worker has unresolved sibling arithmetic')
        if op.startswith(('shl', 'shr')) and isinstance(src, int):
            shift = src & (width - 1)
            if isinstance(dst, int):
                result = (dst << shift if op.startswith('shl') else dst >> shift) % (1 << width)
            else:
                result = GROUP['shifted'](word, shift if op.startswith('shl') else -shift)
        elif op.startswith('xor'):
            result = GROUP['xor_word'](word, bits(src, width))
        elif op == 'addl':
            result = GROUP['add_word'](dst, src, 32)
        elif op == 'subl' and isinstance(dst, int) and isinstance(src, int):
            result = (dst - src) % (1 << 32)
        elif op == 'andl' and isinstance(dst, int) and isinstance(src, int):
            result = dst & src
        else:
            raise ValueError('native Intel worker uses different sibling arithmetic')
        self.intel_write(args[1], size, result)

    def node_args(self):
        args = [self.regs.get(reg) for reg in self.abi]
        if self.windows:
            args.extend(self.read(add(self.regs[self.sp], i), 8) for i in (32, 40))
        return args

    def publish(self):
        if not self.cell_tested:
            raise ValueError('native Intel worker enters its initializer without testing the acquired state')
        super().publish()


class IntelPackedSmallReplay(PackedSmallReplay, IntelWorkerReplay):
    option_compare_values = (0, 1)

    def __init__(self, obj, n, count, depth, tree, active, observed, short):
        super().__init__(obj, n, count, depth, tree, active, observed)
        self.short_target = short

    def branch(self, op, args):
        if op == 'jae' and self.compare_kind == 'scalar':
            return not self.less
        return super().branch(op, args)

    def intel_step(self, op, args, literal):
        if op in ('cmovaeq', 'cmovbq', 'sbbq'):
            if self.compare_kind != 'scalar' or self.less is None:
                raise ValueError('native Intel worker clips a lane without a carry flag')
            source, dest = args
            if op == 'sbbq':
                left = self.intel_read(dest, 8)
                right = self.intel_read(source, 8)
                if not isinstance(left, int) or not isinstance(right, int):
                    raise ValueError('native Intel worker has an unresolved borrow operation')
                subtrahend = right + int(self.less)
                result = (left - subtrahend) % (1 << 64)
                self.intel_write(dest, 8, result)
                self.less, self.equal = left < subtrahend, result == 0
            elif self.less == (op == 'cmovbq'):
                self.intel_write(dest, 8, self.intel_read(source, 8))
            return
        if op in ('punpckldq', 'paddd', 'pslld', 'psrld', 'pxor') and not (
                op == 'pxor' and args[0] == args[1]):
            source, dest = args
            words = HEADER['groups'](self.word(dest, 128), 32)
            if op in ('pslld', 'psrld'):
                amount = GROUP['number'](self.word(source, 64))
                shift = amount if op == 'pslld' else -amount
                result = HEADER['flatten'](GROUP['shifted'](word, shift) for word in words)
            elif op == 'pxor':
                result = GROUP['xor_word'](self.word(dest, 128), self.word(source, 128))
            else:
                other = HEADER['groups'](self.word(source, 128), 32)
                if op == 'punpckldq':
                    result = HEADER['flatten'](word for i in range(2) for word in (words[i], other[i]))
                else:
                    result = HEADER['flatten'](GROUP['add_word'](x, y, 32) for x, y in zip(words, other))
            self.intel_write(dest, 16, result)
            return
        super().intel_step(op, args, literal)

    def check_group(self):
        if not self.bound or self.tags != 1:
            raise ValueError('native Intel worker calls its node without a bounded small ticket')
        args = [self.regs.get(reg) for reg in self.abi]
        if self.windows:
            args.extend(self.read(add(self.regs[self.sp], i), width) for i, width in ((32, 8), (40, 4)))
        output, sk, seed, address, indices, height = args
        level = self.node_height()
        outgoing = 48 if self.windows else 0
        if (sk, seed, height) != (CAPTURE[24], CAPTURE[32], level):
            raise ValueError('native Intel worker forwards different packed node context')
        if address != CAPTURE[64] and (
                not self.call_buffer(address, 32, outgoing) or self.read(address, 32) != self.input_address):
            raise ValueError('native Intel worker forwards a different packed node address')
        length, index_bytes = self.group_width * self.n, self.group_width * 4
        if (not self.call_buffer(output, length, outgoing)
                or not self.call_buffer(indices, index_bytes, outgoing) or indices.offset % 4
                or self.read(indices, index_bytes) != self.siblings(level)):
            raise ValueError('native Intel worker forwards a different output or sibling array')
        self.disjoint(output, length, indices, index_bytes)
        self.disjoint(output, length, address, 32)
        return output


class IntelXmssReplay(XmssWorkerReplay, IntelWorkerReplay):
    def xmss_args(self):
        output, sk, sibling, height, seed, address = self.node_args()
        return output, [sk], sibling, height, seed, address


class IntelScalarLevelReplay(IntelWorkerReplay):
    feature_result = 0

    def __init__(self, obj, n, count, depth, first, active, height, inside, observed=None):
        super().__init__(obj, n, count, depth, first, active, height, inside, observed)
        self.group_width = 1
        self.digit_bound = False
        word = CORE['symbolic_bits']('scalar FORS digit-', depth)
        self.digit = word + (0,) * (32 - depth)
    def node_height(self):
        return self.field[4]

    def sibling(self, height):
        return ((('not', self.digit[height]),) + self.digit[height + 1:self.depth]
                + bits(self.field[8], 32 - self.depth) + (0,) * height)

    def compare(self, left, right):
        if right == DIGIT_LENGTH:
            if not self.bound or self.tags != 1 or left != self.field[8] or not 0 <= left < self.count:
                raise ValueError('native scalar FORS worker checks a different digit index')
            self.compare_kind, self.less, self.equal = 'digit', True, False
        else:
            super().compare(left, right)

    def branch(self, op, args):
        if op == 'jae' and self.compare_kind == 'digit':
            self.digit_bound = True
            return False
        return super().branch(op, args)

    def read(self, addr, size):
        if addr == Address('params', 28) and size == 4:
            return self.depth
        if isinstance(addr, Address) and addr.region == 'FORS digits':
            if not self.digit_bound or addr.offset != self.field[8] * 4 or size != 4:
                raise ValueError('native scalar FORS worker reads a different digit')
            return self.digit
        return super().read(addr, size)

    def check_group(self):
        if not self.bound or self.tags != 1 or not self.digit_bound:
            raise ValueError('native scalar FORS worker calls its node without a bounded level ticket')
        output, sk, sibling, height, seed, address = self.node_args()
        expected_height = self.node_height()
        if (sk, bits(sibling, 32), height, seed) != (
                CAPTURE[24], self.sibling(expected_height), expected_height, CAPTURE[32]):
            raise ValueError('native scalar FORS worker forwards different node inputs')
        if address != CAPTURE[64] and self.read(address, 32) != self.input_address:
            raise ValueError('native scalar FORS worker uses a different base address')
        outgoing = 48 if self.windows else 0
        if (not isinstance(output, Address) or output.region != 'stack'
                or not self.regs[self.sp].offset + outgoing <= output.offset <= -self.n):
            raise ValueError('native scalar FORS worker uses a different node output extent')
        self.disjoint(output, self.n, address, 32)
        return output


class IntelScalarSmallReplay(IntelScalarLevelReplay):
    # After extracting a single result, the compiler can reuse its stack slot
    # for the tagged option. Publication still checks the entire option payload.
    separate_option = False

    def __init__(self, obj, n, count, depth, tree, active, observed, absorb, permute):
        cutoff = min(depth, 7)
        super().__init__(obj, n, count, depth, tree, active, cutoff, True, observed)
        self.field[0] = 2
        self.active_lanes = cutoff + 1
        self.absorb_symbol, self.absorb_target = absorb
        self.permute_target = permute
        self.sponge = None
        self.absorbed = ()
        self.sponge_calls = 0

    def node_height(self):
        if not 1 <= self.published < self.active_lanes:
            raise ValueError('native scalar FORS worker calls a node out of its small-ticket order')
        return self.published - 1

    def slot(self):
        return self.field[8] * (self.depth + 1) + self.published

    def branch(self, op, args):
        if op in ('ja', 'jb', 'jae') and self.compare_kind == 'scalar':
            if op == 'ja':
                return not (self.less or self.equal)
            return self.less if op == 'jb' else not self.less
        return super().branch(op, args)

    def read(self, addr, size):
        if addr == Address('params', 28) and size == 1:
            return self.depth
        return super().read(addr, size)

    def relocated(self, obj, sec, pc, nxt, op, args, cache):
        refs = obj.code_relocations(sec, pc, nxt)
        if len(refs) == 1 and refs[0][1].symbol == self.absorb_symbol:
            at, ref = refs[0]
            if (obj.apple or obj.windows or op != 'movq' or args[0] != '(%rip)'
                    or ref.kind != 'R_X86_64_GOTPCREL' or ref.addend != -4
                    or at != pc - obj.sections[sec].address + 3 or nxt != pc + 7 or obj.word(sec, at, 4)):
                raise ValueError('native scalar FORS Sponge absorb GOT load changed')
            return Address('Sponge absorb function')
        return super().relocated(obj, sec, pc, nxt, op, args, cache)

    def indirect_absorb(self, obj, sec, pc, nxt, args):
        if (len(args) != 1 or not re.fullmatch(r'\*%r[a-z0-9]+', args[0])
                or obj.code_relocations(sec, pc, nxt)
                or self.regs.get(args[0][1:]) != Address('Sponge absorb function')):
            raise ValueError('native scalar FORS worker calls a different indirect target')
        return self.absorb_target

    def prf_address(self):
        def big(word):
            return HEADER['flatten'](reversed(HEADER['groups'](word, 8)))

        original = self.input_address
        index = self.digit[:self.depth] + bits(self.field[8], 32 - self.depth)
        return (big(original[64:96]) + (0,) * 32 + big(original[:64]) + big(bits(6, 32))
                + big(original[128:160]) + (0,) * 32 + big(index))

    def sponge_absorb(self):
        state, src, size = (self.regs.get(reg) for reg in self.abi[:3])
        floor = self.regs[self.sp].offset + (32 if self.windows else 0)
        if (self.sponge_calls >= 3 or self.published or self.node_output is not None or not self.digit_bound
                or not isinstance(state, Address) or state.region != 'stack'
                or not floor <= state.offset <= -208):
            raise ValueError('native scalar FORS worker absorbs outside its secret producer')
        data = (self.public, self.prf_address(), self.secret)[self.sponge_calls]
        if size != len(data) // 8:
            raise ValueError('native scalar FORS worker absorbs a different extent')
        if self.sponge_calls == 1:
            self.disjoint(state, 208, src, 32)
            if self.read(src, 32) != data:
                raise ValueError('native scalar FORS worker absorbs a different PRF address')
        elif src != CAPTURE[32 if self.sponge_calls == 0 else 24]:
            raise ValueError('native scalar FORS worker absorbs a different seed')
        if self.sponge_calls == 0:
            self.sponge = state
        expected = self.absorbed + (0,) * (1600 - len(self.absorbed))
        if (state != self.sponge or self.read(state, 200) != expected
                or bits(self.read(add(state, 200), 8), 64) != bits(len(self.absorbed) // 8, 64)):
            raise ValueError('native scalar FORS worker changes the Sponge before absorption')
        self.absorbed += data
        self.sponge_calls += 1
        image = self.absorbed + (0,) * (1600 - len(self.absorbed))
        self.return_from_call(state, 200, image)
        self.write(add(state, 200), 8, len(self.absorbed) // 8)

    def sponge_permute(self):
        state = self.regs.get(self.abi[0])
        padded = self.absorbed + bits(0x1f, 8)
        padded += (0,) * (135 * 8 - len(padded)) + bits(0x80, 8) + (0,) * ((200 - 136) * 8)
        if (self.sponge_calls != 3 or self.node_output is not None or self.published or state != self.sponge
                or self.read(state, 200) != padded):
            raise ValueError('native scalar FORS worker permutes a different padded PRF state')
        origin = 'loop' if self.on_backedge else 'entry'
        image = CORE['symbolic_bits'](f'{origin} scalar secret state-', 1600)
        self.node_output = state
        self.result = image[:self.n * 8]
        self.return_from_call(state, 200, image)

    def publish(self):
        super().publish()
        if self.published < self.active_lanes:
            self.node_output = None


def check_trace(obj, sec, code, first, target, cache, initializer, replay, setter=None):
    following = dict(zip(code, list(code)[1:]))
    pc = first
    limit = 4096 if isinstance(replay, PackedSmallReplay) else 2048 if isinstance(replay, IntelScalarSmallReplay) else 512
    for _ in range(limit):
        if pc not in code:
            raise ValueError('native SHAKE worker leaves its decoded body')
        op, args = code[pc]
        if op in ('ret', 'retq'):
            if replay.inside or replay.bound or replay.tags or not replay.fetched or not replay.exhausted:
                raise ValueError('native SHAKE worker returns without the expected ticket dispatch')
            if (replay.regs[replay.sp] != Address('stack') or args
                    or any(replay.regs.get(reg) != value for reg, value in replay.saved.items())
                    or obj.code_relocations(sec, pc, pc + (4 if obj.arm else 1))):
                raise ValueError('native SHAKE worker return changes the frame, saved registers or relocation')
            return
        nxt = following[pc]
        if replay.locked and op != 'xaddq':
            raise ValueError('native SHAKE ticket lock prefix does not guard XADD')
        if op in ('callq', 'bl'):
            if replay.regs[replay.sp].offset % 16 != (0 if obj.arm else 8):
                raise ValueError('native SHAKE worker does not align the outgoing call frame')
            refs = obj.code_relocations(sec, pc, nxt)
            if obj.arm and not obj.apple and any(ref.symbol == LINUX_FETCH_ADD for _, ref in refs):
                (at, ref), = refs
                if (op != 'bl' or nxt != pc + 4 or at != pc - obj.sections[sec].address
                        or ref.kind != 'R_AARCH64_CALL26' or ref.addend or obj.word(sec, at, 4) != 0x94000000):
                    raise ValueError('native SHAKE worker atomic helper relocation changed')
                if replay.node_output is not None:
                    replay.check_reentry(replay.arm_read('x1'), replay.arm_read('x0'))
                    return LoopFrame.capture(pc, replay)
                replay.builtin_claim()
                pc = nxt
                continue
            if isinstance(replay, IntelScalarSmallReplay) and args[0].startswith('*%') and args[0] != '*(%rip)':
                destination = replay.indirect_absorb(obj, sec, pc, nxt, args)
            else:
                destination = CORE['call_destination'](obj, sec, pc, nxt, args, ('8init_get10init_inner',))
            if isinstance(replay, IntelScalarSmallReplay):
                if destination == replay.absorb_target:
                    replay.sponge_absorb()
                    pc = nxt
                    continue
                if destination == replay.permute_target:
                    replay.sponge_permute()
                    pc = nxt
                    continue
            if isinstance(replay, ArmPackedSmallReplay):
                if destination == replay.secret_target:
                    replay.secret_helper()
                    pc = nxt
                    continue
                if destination == replay.header_target:
                    replay.make_header()
                    pc = nxt
                    continue
                if destination == replay.permute_target:
                    replay.permute_prf()
                    pc = nxt
                    continue
            if isinstance(replay, PackedSmallReplay) and destination == replay.short_target:
                replay.short_prf()
                pc = nxt
                continue
            if destination == target:
                if cache:
                    feature = (0, 0) if isinstance(replay, XmssWorkerReplay) else (1, int(replay.observed == 255))
                    if (replay.feature_reads, replay.calls) != feature:
                        raise ValueError('native SHAKE worker takes a different feature dispatch for its ticket')
                if setter is None:
                    replay.check_group()
                    return
                if replay.node_output is not None:
                    raise ValueError('native worker calls the packed producer twice for one ticket')
                replay.node_return()
                pc = nxt
                continue
            if setter is not None and destination == setter:
                replay.publish()
                pc = nxt
                continue
            if destination != initializer:
                raise ValueError('native SHAKE worker calls a different hash helper')
            replay.feature_init()
        elif op in ('b', 'jmp', 'ja', 'jb', 'jae', 'je', 'jne', 'cbz', 'cbnz', 'tbz', 'tbnz', 'b.hs', 'b.eq', 'b.ne'):
            if obj.code_relocations(sec, pc, nxt):
                raise ValueError('native SHAKE worker local branch has a relocation')
            if op in ('b', 'jmp') or replay.branch(op, args):
                nxt = int(args[-1], 16)
        else:
            literal = replay.relocated(obj, sec, pc, nxt, op, args, cache)
            if isinstance(replay, PackedWorkerReplay) and replay.node_output is not None:
                if op == 'ldadd' and obj.arm:
                    replay.check_reentry(*replay.arm_fetch_args(args))
                    return LoopFrame.capture(pc, replay)
                if op == 'xaddq' and not obj.arm:
                    replay.check_reentry(*replay.intel_fetch_args(args))
                    return LoopFrame.capture(pc, replay)
            replay.step(op, args, literal)
        pc = nxt
    raise ValueError('native SHAKE worker trace does not reach its expected boundary')


def check_worker_loop(replay_type, obj, n, params, width, observations, trace, entry, small_case=None):
    count, depth = params['k'], params['a']
    level_start = min(depth, 7) if width == 1 else 0

    def cases():
        for observed in observations:
            for tree in range(0, count, width):
                for height in range(level_start, depth):
                    yield replay_type(obj, n, count, depth, tree, min(width, count - tree), height, True, observed)
                if small_case is not None:
                    yield small_case(obj, n, count, depth, tree, min(width, count - tree), observed)
        xmss_replay = ArmXmssReplay if obj.arm else IntelXmssReplay
        for active_layers in (params['d'] - 1, params['d'] - 2):
            for layer in range(active_layers):
                for height in range(params['hp']):
                    yield xmss_replay(obj, n, params, active_layers, layer, height)

    invariant = None
    for replay in cases():
        reached = trace(entry, replay)
        if reached is None:
            raise ValueError('native worker ticket fails to reach the next claim')
        invariant = reached if invariant is None else invariant.common(reached)

    # Read the backedge with all values omitted by the projection left unknown.
    # Every iteration either establishes closure or drops at least one fact.
    while True:
        common = invariant
        for replay in cases():
            invariant.restore(replay)
            common = common.common(trace(invariant.pc, replay))
        if common == invariant:
            break
        invariant = common

    exhausted = replay_type(obj, n, count, depth, 0, width, 0, False)
    invariant.restore(exhausted)
    if trace(invariant.pc, exhausted) is not None:
        raise ValueError('native packed worker reclaims after an exhausted backedge ticket')


def check_sha2_entry(objdump, path, obj, functions, n):
    worker, = [name for name in functions if name.startswith('_RNC')
               and f'8sha2_ops13sign_parallelKj{n:x}_Es2_0' in name]
    symbol = obj.spelling(worker)
    section, entry = CORE['address_of'](obj, symbol)
    decoder = CORE['DECODERS']['aarch64' if obj.arm else 'x86']
    code, _ = decoder(objdump, path, symbol)
    worker_type = ArmWorkerReplay if obj.arm else IntelWorkerReplay
    replay = worker_type(obj, n, 1, 1, 0, 1, 0, False)
    if obj.arm:
        for i in range(8, 16):
            reg = f'q{i}'
            replay.qwrite(reg, CORE['symbolic_bits'](f'saved d{i} bit ', 64))
            replay.saved[reg] = replay.regs[reg]
    check_trace(obj, section, code, entry, None, None, None, replay)


def check(objdump, path, target, functions, setters, *, apple_runtime_sha3=False):
    if not target.startswith(('aarch64-', 'x86_64-')):
        return
    linux_arm = target == 'aarch64-unknown-linux-gnu'
    obj = CORE['OBJECT'](objdump.with_name('llvm-readobj'), path, target)
    decoder = CORE['DECODERS']['aarch64' if obj.arm else 'x86']
    cache = initializer = None
    scalar_small = None
    if not obj.arm:
        (cache,) = [name for name in obj.symbols if re.fullmatch(r'_+RN\w*6sha2563x8610has_avx5127STORAGE', name)]
        init = CORE['entry'](obj, functions, '6sha2563x8610has_avx5128init_get10init_inner')
        initializer = CORE['address_of'](obj, init)
        absorb = CORE['entry'](obj, functions, '6Sponge6absorb')
        permute = CORE['entry'](obj, functions, '8shake2567permute')
        scalar_small = partial(IntelScalarSmallReplay, absorb=(absorb, CORE['address_of'](obj, absorb)),
                               permute=CORE['address_of'](obj, permute))
    arm_permute = None
    if obj.arm and not apple_runtime_sha3:
        marker = '8parallel5mixed7permute' if linux_arm else '8parallel4sha37permute'
        arm_permute = CORE['address_of'](obj, CORE['entry'](obj, functions, marker))
    parameters = GROUP['checked_parameter_fields']()
    for n in (16, 24, 32):
        check_sha2_entry(objdump, path, obj, functions, n)
        (worker,) = [name for name in functions
                     if name.startswith('_RNC') and f'9shake_ops13sign_parallelKj{n:x}_Es2_0' in name]
        helper = '10fors_nodes' if linux_arm else '16fors_group_level'
        group = CORE['entry'](obj, functions, f'9shake_ops4simd{helper}Kj{n:x}_')
        symbol = obj.spelling(worker)
        sec, first = CORE['address_of'](obj, symbol)
        code, _ = decoder(objdump, path, symbol)
        destination = CORE['address_of'](obj, group)
        setter = CORE['address_of'](obj, obj.spelling(setters[n]))
        count, depth = parameters[n][0]['k'], parameters[n][0]['a']
        replay_type = ArmInlineLevelReplay if linux_arm else (ArmWorkerReplay if obj.arm else IntelWorkerReplay)
        width = 3 if linux_arm else 8
        invalid = replay_type(obj, n, count, depth, 0, width, 0, False)
        check_trace(obj, sec, code, first, destination, cache, initializer, invalid)
        observations = (None,) if obj.arm else (1, 255)
        for observed in observations:
            if not linux_arm:
                symbolic = WorkerReplay(obj, n, observed, True)
                check_trace(obj, sec, code, first, destination, cache, initializer, symbolic)

        xmss_marker = '4simd9xmss_node' if obj.arm else '9xmss_node'
        xmss = CORE['address_of'](obj, CORE['entry'](obj, functions, f'9shake_ops{xmss_marker}Kj{n:x}_'))
        scalar = None
        if not obj.arm:
            scalar = CORE['address_of'](obj, CORE['entry'](obj, functions, f'9shake_ops18fors_node_portableKj{n:x}_'))
        node_name = CORE['entry'](obj, functions, f'9shake_ops4simd10fors_nodesKj{n:x}_')
        small_node = CORE['address_of'](obj, node_name)
        if obj.arm:
            if apple_runtime_sha3:
                short = CORE['entry'](obj, functions, f'9shake_ops4simd5shortKj{n:x}_')
                packed_small = partial(ArmPackedSmallReplay, short=CORE['address_of'](obj, short))
            elif obj.apple and n == 16:
                secret = CORE['entry'](obj, functions, '9shake_ops4simd12fors_secretsKj10_')
                packed_small = partial(ArmPackedSmallReplay, header=None, permute=None,
                                       secret_helper=CORE['address_of'](obj, secret))
            else:
                header = CORE['entry'](obj, functions, f'9shake_ops4simd6headerKj{n:x}_')
                packed_small = partial(ArmPackedSmallReplay, header=CORE['address_of'](obj, header),
                                       permute=arm_permute)
        else:
            short = CORE['entry'](obj, functions, f'9shake_ops4simd5shortKj{n:x}_')
            packed_small = partial(IntelPackedSmallReplay, short=CORE['address_of'](obj, short))

        def trace(pc, replay):
            if isinstance(replay, XmssWorkerReplay):
                producer = xmss
            elif isinstance(replay, IntelScalarLevelReplay):
                producer = scalar
            elif isinstance(replay, PackedSmallReplay):
                producer = small_node
            else:
                producer = destination
            return check_trace(obj, sec, code, pc, producer, cache, initializer, replay, setter)

        for params in parameters[n]:
            check_worker_loop(replay_type, obj, n, params, width, observations, trace, first, packed_small)
            if not obj.arm:
                check_worker_loop(IntelScalarLevelReplay, obj, n, params, 1, (0, 255), trace, first, scalar_small)
