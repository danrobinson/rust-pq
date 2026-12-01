"""Replay scalar SHAKE worker instructions and XMSS publication."""

from dataclasses import dataclass
from pathlib import Path
import re
import runpy


GROUP = runpy.run_path(str(Path(__file__).with_name('publication_native_group.py')))


@dataclass(frozen=True)
class Pointer:
    region: str
    offset: int = 0

    def __add__(self, delta):
        return Pointer(self.region, self.offset + delta)


@dataclass(frozen=True)
class Leaf:
    shift: int = 0
    flip: int = 0
    base: int = 0
    bits: int = 32

    def shifted(self, count):
        require(self.base == 0, 'shifts an index after the tree offset')
        return Leaf(self.shift+count, self.flip >> count, bits=self.bits)

    def toggled(self, mask):
        require(self.base == 0, 'xors an index after the tree offset')
        return Leaf(self.shift, self.flip ^ mask, bits=self.bits)

    def __add__(self, offset):
        result = Leaf(self.shift, self.flip, self.base + offset, self.bits)
        require(0 <= result.base and result.exclusive_bound() <= 2**32, 'overflows the 32-bit tree index')
        return result

    def exclusive_bound(self):
        return self.base + (1 << max(self.bits - self.shift, self.flip.bit_length()))

    def octets(self, width, order):
        if self.base == self.flip == 0 and self.shift % 8 == 0:
            word = Leaf(bits=self.bits)
            first = self.shift//8
            values = tuple((word, i) if i < 4 else 0 for i in range(first, first+width))
        else:
            values = tuple((self, i) for i in range(min(width, 4))) + (0,)*max(0, width-4)
        return values if order == 'little' else values[::-1]


@dataclass(frozen=True)
class CellState:
    word: int = 3


@dataclass(frozen=True)
class VectorLength:
    region: str
    word: int


def require(condition, message):
    if not condition:
        raise ValueError(f'native scalar SHAKE {message}')


class Machine:
    publication_limit = 1

    def __init__(self, obj, width, state):
        self.power = obj.order == 'big'
        self.width = width
        self.sp = '1' if self.power else 'sp'
        self.regs = {}
        self.stack = {}
        self.byte_stack = {}
        for key, item in state.items():
            if isinstance(key, str) and isinstance(item, int):
                self.regs[key] = Pointer('stack', item)
            elif isinstance(key, int) and isinstance(item, int):
                self.stack[key] = (8, Pointer('stack', item))
            elif isinstance(key, tuple) and len(key) == 2:
                kind, reg = key
                if kind == 'queue-register':
                    self.regs[reg] = Pointer(item)
                elif kind == 'queue-spill':
                    self.stack[reg] = (obj.pointer, Pointer(item))
                elif kind == 'integer' and item[0] == item[1]:
                    self.regs.setdefault(reg, item[0])
                elif kind == 'immediate':
                    self.regs.setdefault(reg, item)
        self.digest = tuple(f'producer digest byte {i}' for i in range(width))
        self.output = None
        self.compare = {}
        self.checked_bounds = set()
        self.flag_read = self.acquire = self.published = self.locked = False
        self.publication_count = 0
        self.sponge_reads = 0
        self.completion_branch = False

    def read(self, address, size):
        require(isinstance(address, Pointer), 'reads through an unresolved pointer')
        region, at = address.region, address.offset
        word = 8 if self.power else 4
        if region == 'stack':
            item = self.stack.get(at)
            if item and item[0] == size:
                return item[1]
            octets = tuple(self.byte_stack.get(at+i) for i in range(size))
            require(None not in octets,
                    f'reads unproved stack bytes at frame displacement {at-self.regs[self.sp].offset:#x}')
            if all(isinstance(byte, int) for byte in octets):
                return int.from_bytes(bytes(octets), 'big' if self.power else 'little')
            return octets
        if (region == 'cell data' and 'slot' in self.checked_bounds and size == 4
                and at == self.slot*(self.width+4)+self.width):
            self.flag_read = True
            return CellState()
        return self.read_input(address, size, word)

    def store(self, address, size, value):
        require(isinstance(address, Pointer) and address.region == 'stack'
                and self.regs[self.sp].offset <= address.offset <= -size,
                'writes outside its own stack frame')
        at = address.offset
        for key, (extent, _) in list(self.stack.items()):
            if at < key+extent and key < at+size:
                del self.stack[key]
        self.stack[at] = (size, value)
        if isinstance(value, int):
            value = tuple((value % (1 << (size*8))).to_bytes(size, 'big' if self.power else 'little'))
        for i in range(size):
            self.byte_stack[at+i] = value[i] if isinstance(value, tuple) and len(value) == size else None

    def shift_octets(self, value, count, width):
        if isinstance(value, int):
            return (value % (1 << (8*width))) >> count
        require(isinstance(value, tuple) and len(value) == width and count % 8 == 0,
                'uses a non-byte shift on symbolic octets')
        amount = count//8
        if self.power:
            return ((0,)*amount + value)[:width]
        return (value + (0,)*amount)[amount:amount+width]

    def xor_word(self, value, mask, width):
        mask %= 1 << (8*width)
        if isinstance(value, int):
            return value ^ mask
        require(isinstance(value, tuple) and len(value) == width, 'xors an unresolved word')
        octets = mask.to_bytes(width, 'big' if self.power else 'little')
        return tuple(x ^ y if isinstance(x, int) else ('xor', x, y) if y else x
                     for x, y in zip(value, octets))

    def xaddr(self, operand):
        match = re.fullmatch(r'(-?0x[0-9a-f]+)?\(%e(\w+)(?:,%e(\w+)(?:,(\d+))?)?\)', operand)
        require(match is not None, 'uses an unsupported i686 memory operand')
        disp, base, index, scale = match.groups()
        delta = int(disp or '0', 0)
        left = self.regs[base]
        if index is not None:
            right = self.regs[index]
            if isinstance(right, Pointer):
                require(isinstance(left, int) and int(scale or '1') == 1,
                        'uses a different indexed pointer form')
                left, right = right, left
            if isinstance(left, Pointer) and right >= 2**31:
                right -= 2**32
            delta += right*int(scale or '1')
        return left+delta

    def xread(self, operand, size):
        if '(' in operand:
            return self.read(self.xaddr(operand), size)
        if operand.startswith('$'):
            return int(operand[1:], 0)
        if operand == '%cl':
            value = self.regs['cx']
            if isinstance(value, Leaf):
                value = value.octets(4, 'little')
            return value[0:1] if isinstance(value, tuple) else value & 255
        if re.fullmatch(r'%(?:[abcd][lhx]|[sd]i)', operand):
            key = operand[1:] if operand.endswith('i') else operand[1]+'x'
            value = self.regs[key]
            if isinstance(value, Leaf):
                value = value.octets(4, 'little')
            start = int(operand.endswith('h'))
            return value[start:start+size] if isinstance(value, tuple) else (
                (value >> (8*start)) & ((1 << (8*size))-1))
        name = operand[2:] if operand.startswith('%e') else operand
        require(name in self.regs, 'reads an unresolved i686 register')
        value = self.regs[name]
        return value[:size] if isinstance(value, tuple) else value

    def xstep(self, op, args):
        if op in ('movl', 'movb', 'movw', 'movsd', 'movaps'):
            size = {'movl': 4, 'movb': 1, 'movw': 2, 'movsd': 8, 'movaps': 16}[op]
            value = self.xread(args[0], size)
            if '(' in args[1]:
                address = self.xaddr(args[1])
                if op == 'movaps':
                    require(address.region == 'stack' and (address.offset+12)%16 == 0,
                            'uses an unaligned MOVAPS store')
                self.store(address, size, value)
            else:
                self.regs[args[1][2:] if args[1].startswith('%e') else args[1]] = value
        elif op in ('movzbl', 'movzwl'):
            size = 1 if op == 'movzbl' else 2
            value = self.xread(args[0], size)
            self.regs[args[1][2:]] = value + (0,)*(4-size) if isinstance(value, tuple) else value
        elif op == 'xorps' and args[0] == args[1] and args[0].startswith('%xmm'):
            self.regs[args[0]] = (0,)*16
        elif op == 'rolw':
            rotation, dest = args
            require(rotation == '$0x8', 'uses a different address halfword rotation')
            key = dest[1:] if dest.endswith('i') else dest[1]+'x'
            value = self.regs[key]
            if isinstance(value, tuple):
                self.regs[key] = value[1::-1] + value[2:]
            else:
                self.regs[key] = (value & ~0xffff) | ((value & 255) << 8) | ((value >> 8) & 255)
            self.compare.clear()
        elif op == 'leal':
            self.regs[args[1][2:]] = self.xaddr(args[0])
        elif op == 'pushl':
            value = self.xread(args[0], 4)
            self.regs['sp'] += -4
            self.store(self.regs['sp'], 4, value)
        elif op in ('cmpl', 'cmpb', 'testl', 'testb'):
            left, right = [self.xread(arg, 1 if op.endswith('b') else 4) for arg in reversed(args)]
            if op == 'testl' and isinstance(left, CellState) and args[0] == args[1]:
                self.compare[0] = left, 0
            else:
                self.compare[0] = (left, right) if op.startswith('cmp') else (left & right, 0)
        elif op == 'cmovnel':
            left, right = self.compare[0]
            if left != right:
                self.regs[args[1][2:]] = self.xread(args[0], 4)
        elif op == 'shldl':
            count = self.xread(args[0], 1) & 31
            if count:
                high, low = self.xread(args[2], 4), self.xread(args[1], 4)
                self.regs[args[2][2:]] = ((high << count) | (low >> (32-count))) % 2**32
                self.compare.clear()
        elif op in ('xorb', 'xorl') and '(' in args[1]:
            width = 1 if op == 'xorb' else 4
            address = self.xaddr(args[1])
            self.store(address, width, self.xor_word(self.read(address, width), self.xread(args[0], width), width))
            self.compare.clear()
        elif op == 'xorl' and args[0] == args[1] and args[0].startswith('%e'):
            self.regs[args[1][2:]] = 0
            self.compare[0] = 0, 0
        elif op in ('shll', 'shrl', 'xorl', 'subl', 'addl', 'imull', 'andl'):
            self.compare.clear()
            rhs, lhs = [self.xread(arg, 4) for arg in args]
            if op == 'shrl' and isinstance(lhs, Leaf) and lhs.base == 0:
                value = lhs.shifted(rhs & 31)
            elif op == 'shrl':
                octets = lhs.octets(4, 'little') if isinstance(lhs, Leaf) else lhs
                value = self.shift_octets(octets, rhs & 31, 4)
            elif op == 'xorl' and isinstance(lhs, Leaf):
                value = lhs.toggled(rhs)
            elif op == 'shll':
                value = lhs << (rhs & 31)
            elif op == 'imull':
                value = lhs * rhs
            elif op == 'andl':
                value = lhs & rhs
            elif op == 'subl':
                value = lhs + (-rhs)
            elif op == 'addl':
                value = rhs + lhs if isinstance(rhs, Leaf) else lhs + rhs
            else:
                raise ValueError(f'native scalar SHAKE cannot replay i686 {op} {args}')
            self.regs[args[1][2:]] = value
        elif op in ('incl', 'decl'):
            dest = args[0]
            value = (self.xread(dest, 4) + (1 if op == 'incl' else -1)) % 2**32
            if '(' in dest:
                self.store(self.xaddr(dest), 4, value)
            else:
                self.regs[dest[2:]] = value
            self.compare[0] = value, 0
        elif op == 'lock':
            self.locked = True
        elif not op.startswith('nop'):
            raise ValueError(f'native scalar SHAKE cannot replay i686 {op} {args}')

    def paddr(self, operand):
        disp, base = re.fullmatch(r'(-?\d+)\((\d+)\)', operand).groups()
        return self.regs[base]+int(disp)

    def pstep(self, op, args):
        if op == 'nop':
            return
        dest, *sources = args
        if op in ('ld', 'lwz', 'lbz'):
            self.regs[dest] = self.read(self.paddr(sources[0]), {'ld': 8, 'lwz': 4, 'lbz': 1}[op])
        elif op in ('ldx', 'ldux', 'lwzx'):
            base, index = sources
            address = self.regs[index] if base == '0' else self.regs[base]+self.regs[index]
            self.regs[dest] = self.read(address, 4 if op == 'lwzx' else 8)
            if op == 'ldux':
                self.regs[base] = address
        elif op in ('std', 'stw', 'stb'):
            size = {'std': 8, 'stw': 4, 'stb': 1}[op]
            value = self.regs[dest]
            if isinstance(value, Leaf):
                value = value.octets(size, 'big')
            elif isinstance(value, tuple):
                value = value[-size:]
            self.store(self.paddr(sources[0]), size, value)
        elif op in ('stdx', 'stvx', 'lvx'):
            base, index = sources
            address = self.regs[index] if base == '0' else self.regs[base]+self.regs[index]
            if op in ('stvx', 'lvx'):
                require(isinstance(address, Pointer) and address.region == 'stack',
                        'accesses a PowerPC vector outside the stack')
                aligned = Pointer('stack', address.offset & ~15)
                if op == 'stvx':
                    self.store(aligned, 16, self.regs.get('v'+dest))
                else:
                    self.regs['v'+dest] = self.read(aligned, 16)
            else:
                self.store(address, 8, self.regs[dest])
        elif op == 'mr':
            self.regs[dest] = self.regs[sources[0]]
        elif op == 'li':
            self.regs[dest] = int(sources[0])
        elif op == 'addi':
            self.regs[dest] = self.regs[sources[0]]+int(sources[1])
        elif op == 'add':
            left, right = (self.regs[r] for r in sources)
            if isinstance(right, (Pointer, Leaf)):
                left, right = right, left
            self.regs[dest] = left + right
        elif op in ('sub', 'mulld', 'slw'):
            left, right = (self.regs[r] for r in sources)
            if op == 'sub':
                value = left - right
            elif op == 'mulld':
                value = left * right
            else:
                require(0 <= right < 32 and 0 <= left << right < 2**32, 'shifts outside the 32-bit tree index')
                value = left << right
            self.regs[dest] = value
        elif op == 'sldi':
            self.regs[dest] = self.regs[sources[0]] << int(sources[1])
        elif op == 'srwi':
            value = self.regs[sources[0]]
            if isinstance(value, Leaf):
                value = value.octets(4, 'big')
            self.regs[dest] = self.shift_octets(value, int(sources[1]), 4)
        elif op in ('rldicl', 'rldic', 'rlwinm'):
            value = self.regs[sources[0]]
            shift, clear, *end = map(int, sources[1:])
            if isinstance(value, int):
                width = 32 if op == 'rlwinm' else 64
                value %= 1 << width
                rotated = ((value << shift) | (value >> (width-shift))) & ((1 << width)-1)
                end = end[0] if end else width-1-shift if op == 'rldic' else width-1
                require(clear <= end, 'uses a wrapping rotate mask')
                self.regs[dest] = rotated & (((1 << (end-clear+1))-1) << (width-1-end))
            else:
                require(op == 'rldicl' and isinstance(value, tuple) and len(value) == 8
                        and shift % 8 == clear % 8 == 0,
                        'uses a non-byte PowerPC address rotation')
                start = shift//8
                rotated = value[start:] + value[:start]
                self.regs[dest] = (0,)*(clear//8) + rotated[clear//8:]
        elif op == 'sld':
            value, count = [self.regs[r] for r in sources]
            self.regs[dest] = ((value << (count & 127)) % 2**64)
        elif op == 'srd':
            value, count = [self.regs[r] for r in sources]
            self.regs[dest] = self.shift_octets(value, count & 127, 8)
        elif op == 'xor':
            value, mask = [self.regs[r] for r in sources]
            self.regs[dest] = self.xor_word(value, mask, 8)
        elif op == 'clrldi':
            value = self.regs[sources[0]]
            if isinstance(value, Leaf):
                require(sources[1] == '32' and value.exclusive_bound() <= 2**32,
                        'narrows a different PowerPC tree index')
                self.regs[dest] = value
            else:
                self.regs[dest] = value & ((1 << (64-int(sources[1])))-1)
        elif op == 'mulli':
            self.regs[dest] = self.regs[sources[0]]*int(sources[1])
        elif op == 'clrlwi':
            self.regs[dest] = self.regs[sources[0]] & ((1 << (32-int(sources[1])))-1)
        elif op == 'srw':
            leaf, shift = [self.regs[src] for src in sources]
            require(isinstance(leaf, Leaf) and 0 <= shift < 32, 'shifts a different PowerPC leaf')
            self.regs[dest] = leaf.shifted(shift)
        elif op == 'xori':
            leaf = self.regs[sources[0]]
            require(isinstance(leaf, Leaf), 'flips a different PowerPC leaf')
            self.regs[dest] = leaf.toggled(int(sources[1]))
        elif op.startswith('cmp'):
            field, left, right = args if len(args) == 3 else ('0', *args)
            self.compare[int(field)] = self.regs[left], int(right) if op.endswith('i') else self.regs[right]
        elif op == 'andi.':
            value = self.regs[sources[0]] & int(sources[1])
            self.regs[dest] = value
            self.compare[0] = value, 0
        else:
            raise ValueError(f'native scalar SHAKE cannot replay PowerPC {op} {args}')

    def branch(self, op, args):
        def value(operand):
            return operand.word if isinstance(operand, (CellState, VectorLength)) else operand

        if self.power:
            bit = int(args[0])
            left, right = self.compare[bit//4]
            a, b = value(left), value(right)
            relation = (a < b, a > b, a == b)[bit%4]
            if op == 'bf-' and bit == 30 and isinstance(left, CellState) and left == right:
                self.acquire = 'control'
            if op == 'bf' and bit == 2 and isinstance(left, CellState) and right == 0:
                self.completion_branch = True
            if op.startswith('bf') and bit == 0:
                self.bound(left, right)
            if op == 'bt-' and bit == 1:
                self.bound(left, right+1)
            return relation if op.startswith('bt') else not relation
        left, right = self.compare[0]
        if op == 'jae':
            self.bound(left, right)
            return value(left) >= value(right)
        if op == 'ja':
            self.bound(left, right+1)
            return value(left) > right
        if op == 'jb':
            return value(left) < value(right)
        if op in ('je', 'jne') and isinstance(left, CellState) and right == 0:
            self.completion_branch = True
        return (value(left) == value(right)) == (op == 'je')

    def finish_producer(self, out, outgoing):
        stack = self.regs[self.sp]
        alignment = 0 if self.power else 12
        require((stack.offset+alignment)%16 == 0
                and isinstance(out, Pointer) and out.region == 'stack'
                and stack.offset+(112 if self.power else outgoing) <= out.offset <= -self.width,
                'uses an invalid producer call frame or result buffer')
        self.store(out, self.width, self.digest)
        self.output = out
        self.clear_volatile()

    def clear_volatile(self):
        for reg in (('0', *(str(i) for i in range(3, 13)), *(f'v{i}' for i in range(20))) if self.power else
                    ('ax', 'cx', 'dx', *(f'%xmm{i}' for i in range(8)))):
            self.regs.pop(reg, None)
        self.compare = {field: value for field, value in self.compare.items()
                        if self.power and field in (2, 3, 4)}

    def publish(self):
        require(self.output is not None and not self.published and self.flag_read
                and self.checked_bounds == {self.input_bound, 'slot'} and self.completion_branch
                and (self.acquire is True or not self.power and self.regs.get('bx') == Pointer('GOT')),
                'publishes outside its bounded acquired slot')
        cell, opt = (self.regs[r] for r in (('3', '4') if self.power else ('cx', 'dx')))
        require(cell == Pointer('cell data', self.slot*(self.width+4)), 'publishes to a different cell')
        require(self.read(opt, 1) == 1 and self.read(opt+1, self.width) == self.digest,
                'publishes bytes different from the producer digest')
        self.store(opt, 1, 0)
        self.published = True
        self.publication_count += 1
        self.clear_volatile()



class Replay(Machine):
    input_bound = 'layer'

    def __init__(self, obj, width, height, layer, layers, hp, state, layer_reg, row_reg, slot_reg):
        super().__init__(obj, width, state)
        self.height, self.layer = height, layer
        self.layers, self.hp = layers, hp
        self.slot = layer * hp + height
        self.regs[layer_reg] = layer
        self.regs[row_reg] = Pointer('job row')
        if self.power:
            self.regs[slot_reg] = self.slot
        self.address = tuple(f'address byte {i}' for i in range(12))

    def read_input(self, address, size, word):
        region, at = address.region, address.offset
        if region == 'job row':
            fields = {4: self.height} if self.power else {8: self.height, 12: self.slot}
            if size == 4 and at in fields:
                return fields[at]
        if region in ('layers', 'xmss cells') and size == word:
            if at == 2*word:
                return VectorLength(region, self.layers if region == 'layers' else self.layers*self.hp)
            if at == word:
                return Pointer('layer data' if region == 'layers' else 'cell data')
        if region == 'layer data' and 'layer' in self.checked_bounds:
            start = self.layer*(40 if self.power else 32)
            rel = at-start
            if (rel, size) == ((32 if self.power else 28), 4):
                return Leaf()
            if 0 <= rel < rel+size <= 12:
                return self.address[rel:rel+size]
        raise ValueError(f'native scalar SHAKE reads outside the selected job operands: {address}, {size}')

    def bound(self, left, right):
        if (left, right) == (self.layer, VectorLength('layers', self.layers)) and self.output is None:
            self.checked_bounds.add('layer')
        elif (left, right) == (self.slot, VectorLength('xmss cells', self.layers*self.hp)) and self.output is not None:
            self.checked_bounds.add('slot')
        else:
            raise ValueError('native scalar SHAKE compares a different layer or slot')

    def producer(self):
        require(self.output is None and self.checked_bounds == {'layer'}, 'calls before its layer bound')
        leaf = Leaf(self.height, 1)
        stack = self.regs[self.sp]
        if self.power:
            out, sk, sibling, height, seed, tree, layer = [self.regs.get(str(i)) for i in range(3, 10)]
            address = (tree or ())+(layer or ())
        else:
            out, sk = self.regs['cx'], self.regs['dx']
            sibling, height, seed, *parts = [self.read(stack+i*4, 4) for i in range(6)]
            address = sum(parts, ())
            require(self.regs.get('bx') == Pointer('GOT'), 'calls without the verified i686 GOT')
        require((sk, sibling, height, seed, address) ==
                (Pointer('secret seed'), leaf, self.height, Pointer('public seed'), self.address),
                'calls its producer with different arguments')
        self.finish_producer(out, 24)


def execute(replay, obj, section, code, following, entry, calls, setters, stop, memset=(), absorbs=(),
            permutation=None):
    power = replay.power
    pc = entry
    seen = set()
    while pc != stop:
        point = (pc, replay.publication_count, replay.sponge_reads)
        require(pc in code and point not in seen, 'leaves or loops inside its publication path')
        seen.add(point)
        op, args = code[pc]
        nxt = following[pc]
        if pc in calls:
            replay.producer()
        elif pc in setters:
            replay.publish()
        elif pc in memset:
            replay.zero_sponge()
        elif pc in absorbs:
            replay.absorb()
        elif pc == permutation:
            replay.permute()
        else:
            require(not obj.code_relocations(section, pc, nxt),
                    'uses a relocation outside its checked call sites')
            if op in ('b', 'jmp'):
                nxt = int(args[-1], 16)
            elif op in ('bt', 'bf', 'bt-', 'bf-', 'bt+', 'ja', 'jae', 'jb', 'jne', 'je'):
                if op == 'bf-' and args[0] == '30':
                    require(int(args[-1], 16) == nxt and code[nxt][0] == 'isync',
                            'changes the control-to-ISYNC acquire sequence')
                if replay.branch(op, args):
                    nxt = int(args[-1], 16)
            elif op == 'isync':
                require(replay.acquire == 'control', 'has no control dependency before ISYNC')
                replay.acquire = True
            else:
                (replay.pstep if power else replay.xstep)(op, args)
        pc = nxt


def run(replay, obj, section, code, following, entry, calls, setters, claim, entry_state, **operations):
    execute(replay, obj, section, code, following, entry, calls, setters, claim, **operations)
    power = replay.power
    require(replay.publication_count == replay.publication_limit, 'reclaims before publishing all its digests')
    op, args = code[claim]
    counter = replay.regs.get(args[-1]) if power else replay.xaddr(args[-1])
    require(counter == Pointer('next') and
            replay.regs[replay.sp] == Pointer('stack', entry_state[replay.sp])
            and (power or replay.locked and replay.xread(args[0], 4) == 1),
            're-enters a different claim')

def check(obj, section, code, entry_state, entry, width, calls, setters, claim, layer_reg, row, slot):
    power = obj.order == 'big'
    following = dict(zip(sorted(code), sorted(code)[1:]))
    for params in GROUP['checked_parameter_fields']()[width]:
        hp = params['hp']
        for layers in (params['d']-1, params['d']-2):
            for layer in range(layers):
                for height in range(hp):
                    replay = Replay(obj, width, height, layer, layers, hp, entry_state, layer_reg, row, slot)
                    run(replay, obj, section, code, following, entry, calls, setters, claim, entry_state)
