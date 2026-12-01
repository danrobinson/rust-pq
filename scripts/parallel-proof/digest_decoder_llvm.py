"""Replay the cached signer's digest decoder with symbolic digest bytes."""

from collections import namedtuple
from functools import lru_cache
import re


Address = namedtuple('Address', 'object offset')
SSA = r'%[\w.-]+'
OPERAND = rf'(?:{SSA}|-?\d+)'
BLOCK = r'[\w.-]+'
BINOP = re.compile(rf'(add|sub|mul|and|or|xor|lshr|shl)((?: (?:nuw|nsw|disjoint|exact))*) '
                   rf'i(\d+) ({OPERAND}), ({OPERAND})')


def bit_word(value, width):
    if isinstance(value, tuple):
        return value
    return tuple((value >> bit) & 1 for bit in range(width))


def signed(value, width):
    return value - (1 << width) if value >= 1 << (width - 1) else value


def arithmetic(op, flags, width, left, right):
    limit = 1 << width
    if op in ('shl', 'lshr') and (not isinstance(right, int) or right >= width):
        raise ValueError('digest decoder uses an invalid shift count')
    if isinstance(left, int) and isinstance(right, int):
        if op in ('add', 'sub', 'mul', 'shl'):
            operation = {'add': int.__add__, 'sub': int.__sub__, 'mul': int.__mul__, 'shl': int.__lshift__}[op]
            value = operation(left, right)
            if 'nuw' in flags and not 0 <= value < limit:
                raise ValueError('digest decoder unsigned arithmetic overflows')
            if 'nsw' in flags:
                a = signed(left, width)
                b = right if op == 'shl' else signed(right, width)
                if not -limit // 2 <= operation(a, b) < limit // 2:
                    raise ValueError('digest decoder signed arithmetic overflows')
            return value % limit
        if op == 'lshr':
            if 'exact' in flags and left % (1 << right):
                raise ValueError('digest decoder right shift loses nonzero bits')
            return left >> right
        if 'disjoint' in flags and left & right:
            raise ValueError('digest decoder disjoint OR has overlapping bits')
        return {'and': int.__and__, 'or': int.__or__, 'xor': int.__xor__}[op](left, right)

    if op in ('shl', 'lshr'):
        vector = bit_word(left, width)
        if op == 'shl':
            if 'nuw' in flags and any(vector[width - right:]):
                raise ValueError('symbolic digest shift may overflow unsigned')
            if 'nsw' in flags and any(bit != vector[-1] for bit in vector[width - right - 1:]):
                raise ValueError('symbolic digest shift may overflow signed')
            return ((0,) * right + vector)[:width]
        if 'exact' in flags and any(vector[:right]):
            raise ValueError('symbolic digest shift may lose nonzero bits')
        return vector[right:] + (0,) * right
    if op in ('and', 'or'):
        out = []
        for a, b in zip(bit_word(left, width), bit_word(right, width)):
            if op == 'and':
                value = 0 if a == 0 or b == 0 else b if a == 1 else a if b == 1 else None
            else:
                value = b if a == 0 else a if b == 0 else None
            if value is None:
                raise ValueError('digest decoder combines two live bits')
            out.append(value)
        return tuple(out)
    raise ValueError(f'unrecognized symbolic digest arithmetic {op}')


@lru_cache(maxsize=1)
def parameter_sets(source):
    entries = re.findall(r'pub const SHA2_(\d+)([SF]): Params = Params \{([^}]+)\};', source.read_text())
    if {(level, kind) for level, kind, _ in entries} != {(str(level), kind)
                                                         for level in (128, 192, 256) for kind in ('S', 'F')}:
        raise ValueError('digest replay needs all six parameter geometries')
    return [{key: int(value) for key, value in re.findall(r'(\w+): (\d+)', fields)}
            for _, _, fields in entries]


class Decoder:
    def __init__(self, blocks, offsets, tree, leaf):
        self.blocks = {key: [line.split(', !', 1)[0].strip() for line in code.splitlines()
                             if line.strip() and not line.lstrip().startswith(';')]
                       for key, code in blocks.items()}
        self.offsets = offsets
        self.tree = tree
        self.leaf = leaf

    def replay(self, params, size):
        memory = {offset: params[field] for field, offset in self.offsets.items()}
        registers = {'%p': Address('parameters', 0), '%digest.0': Address('digest', 0), '%digest.1': size}
        reads = []
        current, predecessor = 'start', None

        def get(token, bits=None):
            return registers[token] if token.startswith('%') else int(token) % (1 << bits)

        for _ in range(64):
            phi = {}
            for line in self.blocks[current]:
                if match := re.fullmatch(rf'({SSA}) = phi i(\d+) (.+)', line):
                    args = re.findall(rf'\[ ({OPERAND}), %({BLOCK}) \]', match[3])
                    [operand] = [operand for operand, label in args if label == predecessor]
                    phi[match[1]] = get(operand, int(match[2]))
                    continue
                registers.update(phi)
                phi.clear()
                if match := re.fullmatch(rf'br i1 ({SSA}), label %({BLOCK}), label %({BLOCK})', line):
                    condition = get(match[1])
                    if condition not in (0, 1):
                        raise ValueError('digest decoder branches on a nonpublic bit')
                    predecessor, current = current, match[2] if condition else match[3]
                    break
                if match := re.fullmatch(rf'br label %({BLOCK})', line):
                    predecessor, current = current, match[1]
                    break
                if re.match(r'(?:tail )?call void @llvm\.experimental\.noalias\.scope\.decl\(', line):
                    continue
                if match := re.fullmatch(rf'(?:tail )?call void @llvm\.assume\(i1 ({SSA})\)', line):
                    if get(match[1]) != 1:
                        raise ValueError('digest decoder violates its LLVM assumption')
                    continue
                if re.match(r'(?:tail )?call void @\w+16slice_index_fail\(', line):
                    if self.blocks[current][-1] != 'unreachable':
                        raise ValueError('digest decoder slice failure may return')
                    return None, None, reads
                dest, rhs = line.split(' = ', 1)
                if rhs.startswith('alloca ') and predecessor is None:
                    continue
                registers[dest] = self.evaluate(rhs, get, memory, reads, size)
                if dest == self.leaf:
                    return registers[self.tree], registers[self.leaf], reads
            else:
                raise ValueError('digest decoder block did not branch or deliver its leaf')
        raise ValueError('digest decoder did not finish within its bounded replay')

    def evaluate(self, rhs, get, memory, reads, size):
        if match := BINOP.fullmatch(rhs):
            op, flags, bits, left, right = match.groups()
            width = int(bits)
            return arithmetic(op, flags.split(), width, get(left, width), get(right, width))
        if match := re.fullmatch(rf'(zext(?: nneg)?|trunc) i(\d+) ({SSA}) to i(\d+)', rhs):
            source, width = int(match[2]), int(match[4])
            result = get(match[3])
            if ('nneg' in match[1] and (not isinstance(result, int) or signed(result, source) < 0)
                    or (match[1].startswith('zext') and source >= width)
                    or (match[1] == 'trunc' and source <= width)):
                raise ValueError('digest decoder uses an invalid conversion')
            if isinstance(result, int):
                return result % (1 << width)
            return (result + (0,) * width)[:width]
        if match := re.fullmatch(rf'icmp( samesign)? (eq|ne|ult|ugt|ule|uge) i(\d+) ({OPERAND}), ({OPERAND})', rhs):
            width = int(match[3])
            a, b = get(match[4], width), get(match[5], width)
            if not isinstance(a, int) or not isinstance(b, int):
                raise ValueError('digest decoder compares symbolic bits')
            if match[1] and ((signed(a, width) < 0) != (signed(b, width) < 0)):
                raise ValueError('digest decoder violates samesign')
            return int({'eq': a == b, 'ne': a != b, 'ult': a < b, 'ugt': a > b,
                        'ule': a <= b, 'uge': a >= b}[match[2]])
        if match := re.fullmatch(rf'getelementptr inbounds nuw i8, ptr ({SSA}), i(\d+) ({OPERAND})', rhs):
            pointer, offset = get(match[1]), get(match[3], int(match[2]))
            end = size if pointer.object == 'digest' else max(memory) + 4
            result = pointer.offset + offset if isinstance(offset, int) else -1
            if not 0 <= result <= end:
                raise ValueError('digest decoder forms an out-of-range pointer')
            return Address(pointer.object, result)
        if match := re.fullmatch(rf'load i(8|32), ptr ({SSA}), align (\d+)', rhs):
            pointer = get(match[2])
            if pointer.object == 'parameters' and match[1] == '32' and pointer.offset % int(match[3]) == 0:
                if pointer.offset not in memory:
                    raise ValueError('digest decoder loads an unexpected parameter field')
                return memory[pointer.offset]
            if pointer.object == 'digest' and match[1] == '8' and match[3] == '1' and pointer.offset < size:
                reads.append(pointer.offset)
                return tuple(2 + pointer.offset * 8 + bit for bit in range(8))
            raise ValueError('digest decoder loads outside its byte or parameter view')
        raise ValueError(f'unrecognized digest decoder instruction {rhs}')


def be_bits(start, stop, bits, width):
    return tuple(2 + (stop - 1 - i // 8) * 8 + i % 8 if i < bits else 0 for i in range(width))


def check(blocks, offsets, width, tree, leaf, source):
    decoder = Decoder(blocks, offsets, tree, leaf)
    sets = [params for params in parameter_sets(source) if params['n'] == width]
    if len(sets) != 2:
        raise ValueError('expected fast and small digest geometries for each signer width')
    for params in sets:
        start = (params['a'] * params['k'] + 7) // 8
        tree_bits = params['h'] - params['hp']
        leaf_bits = params['hp']
        cut = start + (tree_bits + 7) // 8
        end = cut + (leaf_bits + 7) // 8
        if end != params['m'] or not 0 < tree_bits <= 64 or not 0 < leaf_bits <= 9:
            raise ValueError('invalid cached digest geometry')
        for length in range(end + 1):
            recovered_tree, recovered_leaf, reads = decoder.replay(params, length)
            if length < end:
                expected_reads = list(range(start, cut)) if length >= cut else []
                if (recovered_tree, recovered_leaf, reads) != (None, None, expected_reads):
                    raise ValueError('short cached digest does not stop at its failing slice check')
                continue
            if (reads != list(range(start, end))
                    or bit_word(recovered_tree, 64) != be_bits(start, cut, tree_bits, 64)
                    or bit_word(recovered_leaf, 32) != be_bits(cut, end, leaf_bits, 32)):
                raise ValueError('cached digest fails to decode the exact big-endian tree and leaf bits')
