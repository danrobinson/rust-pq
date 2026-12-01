"""Replay scalar cached SHAKE caller arguments and digest readback."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
NATIVE = runpy.run_path(str(HERE / 'publication_scalar_digest.py'))
DECODER = runpy.run_path(str(HERE / 'digest_decoder_llvm.py'))
Digest, Pointer, require, replay, check_descriptor = (
    NATIVE[name] for name in ('Digest', 'Pointer', 'require', 'replay', 'check_descriptor'))
CONTEXT, MESSAGE, MESSAGE_LENGTH, RANDOM, RETURN = (
    NATIVE[name] for name in ('CONTEXT', 'MESSAGE', 'MESSAGE_LENGTH', 'RANDOM', 'RETURN'))
OUT, CACHE, PARAMS, SK, TOP, ROWS, DIGEST, HIT = map(Pointer, (
    'signature return', 'cache', 'parameters', 'secret key', 'top rows',
    'penultimate cache entries', 'digest allocation', 'penultimate hit rows'))
TOP_LEN, ROW_LEN, HIT_LEN, UNUSED_LEN = (object() for _ in range(4))
UPDATE_RESULT = Pointer('cache update result')


@dataclass(frozen=True)
class ContextRange:
    low: int
    high: int

    def at_most(self, limit):
        require(self.high <= limit or self.low > limit, 'caller splits a context range unexpectedly')
        return self.high <= limit


class Caller(Digest):
    def __init__(self, obj, width, length, pure, mutable, context_len, hit, release):
        super().__init__(obj, width, length, pure)
        self.regs = {self.sp: Pointer('stack'), **self.saved}
        self.stack.clear()
        self.pure, self.mutable = pure, mutable
        self.context_len = context_len
        self.reject = pure and context_len.low > 255
        self.key_bytes = tuple(('key', i) for i in range(4*width))
        self.hit = (HIT, HIT_LEN) if hit else (0, UNUSED_LEN)
        self.frame = None
        self.compatible = False
        self.looked_up = False
        self.rejected = False
        self.signature = tuple(('signature vector byte', i) for i in range(3*self.word))
        self.signature_return = [None] * len(self.signature)
        self.signed = False
        self.release = release
        self.released = False
        self.condition_saved = False
        self.condition_restored = True
        self.saved_branch_bits = {}
        args = [OUT, CACHE, PARAMS, MESSAGE, MESSAGE_LENGTH]
        if pure:
            args.extend((CONTEXT, context_len))
        args.extend((SK, 4*width, RANDOM))
        if self.power:
            self.regs.update(zip(map(str, range(3, 11)), args[:8]))
            self.stack.update({112+8*i: (8, value) for i, value in enumerate(args[8:])})
        else:
            self.stack.update({4*i: (4, value) for i, value in enumerate([RETURN, *args])})

    def read_input(self, address, size, word):
        offset = address.offset
        if address.region == SK.region:
            require(0 <= offset <= 4*self.width-size, 'caller reads outside the signing key')
            return self.key_bytes[offset:offset+size]
        if address.region == PARAMS.region:
            require(offset == (8 if self.power else 24) and size == word,
                    'caller reads a different Params field for the digest length')
            return self.length
        require(address.region == CACHE.region, 'caller reads outside the compatible cache and inputs')
        if size == 1:
            require(offset == self.width+(64 if self.power else 36), 'caller reads a different family field')
            return 1
        fields = {word: TOP, 2*word: TOP_LEN, 4*word: ROWS, 5*word: ROW_LEN}
        require(size == word and offset in fields, 'caller loads an unexpected cache field')
        return fields[offset]

    def store(self, address, size, value):
        if address.region == OUT.region:
            if self.reject:
                require(address == OUT and size == self.word and value in (-1, (1 << (8*self.word))-1),
                        'caller stores an unexpected oversized-context error')
                self.rejected = True
            else:
                require(self.signed and isinstance(value, tuple) and len(value) == size
                        and 0 <= address.offset <= len(self.signature)-size,
                        'caller writes outside the returned signature vector')
                self.signature_return[address.offset:address.offset+size] = value
            return
        super().store(address, size, value)

    def step(self, op, args):
        if op == 'mfcr':
            require(not self.condition_saved, 'caller saves its condition register twice')
            self.condition_saved = True
            self.condition_restored = False
        if op == 'crmove':
            dest, source = map(int, args)
            require(dest//4 in (2, 3, 4) and source < 3 and self.condition_saved,
                    'caller overwrites an unsaved condition bit')
            self.condition_restored = False
            self.saved_branch_bits[dest] = self.ppc_bit(source)
        elif op == 'cmpldi':
            field = int(args[0]) if len(args) == 3 else 0
            if field in (2, 3, 4):
                require(self.condition_saved, 'caller compares into an unsaved condition field')
                self.condition_restored = False
            self.saved_branch_bits = {bit: value for bit, value in self.saved_branch_bits.items()
                                      if bit//4 != field}
            self.pstep(op, args)
        elif op == 'mtocrf':
            require(self.condition_saved and not self.condition_restored,
                    'caller restores an unsaved condition field')
            self.saved_branch_bits.clear()
            super().step(op, args)
        elif op == 'testl':
            require(args[0] == args[1], 'caller changes the i686 zero test')
            value = self.xread(args[0], 4)
            require(isinstance(value, int), 'caller tests an unresolved i686 word')
            self.compare[0] = value, 0
        else:
            super().step(op, args)

    def ppc_bit(self, bit):
        if bit in self.saved_branch_bits:
            return self.saved_branch_bits[bit]
        a, b = self.compare[bit//4]
        if isinstance(a, ContextRange):
            require(bit%4 == 1, 'caller uses an unsupported unsigned context comparison')
            return not a.at_most(b)
        require(isinstance(a, int) and isinstance(b, int) and bit%4 < 3,
                'caller uses an unsupported PowerPC64 branch comparison')
        return (a < b, a > b, a == b)[bit%4]

    def taken(self, op, args):
        if self.power:
            require(op in ('bt', 'bf', 'bt-', 'bf-'), 'caller uses an unsupported PowerPC64 branch')
            bit = self.ppc_bit(int(args[0]))
            return bit if op.startswith('bt') else not bit
        a, b = self.compare[0]
        if op == 'jbe':
            return a.at_most(b) if isinstance(a, ContextRange) else a <= b
        require(op in ('je', 'jne'), 'caller uses an unsupported i686 branch')
        return (a == b) == (op == 'je')

    def args_fast(self, count):
        require((self.regs[self.sp].offset + (0 if self.power else 12)) % 16 == 0,
                'caller has an unaligned fast-call frame')
        if self.power:
            registers = tuple(self.regs[str(i)] for i in range(3, 3+min(count, 8)))
            if count <= 8:
                return registers
            sp = self.regs['1']
            return registers + tuple(self.read(sp+48+8*i, 8) for i in range(count-8))
        return (self.regs['cx'], self.regs['dx']) + self.call_args(count-2)

    def fast_local(self, pointer, size, arguments):
        return self.call_local(pointer, size) and (self.power or
            pointer.offset >= self.regs[self.sp].offset+4*(arguments-2))

    def key_block(self, pointer, offset, arguments):
        if pointer == SK+offset:
            return True
        return (self.fast_local(pointer, self.width, arguments)
                and self.stack_bytes(pointer, self.width) == self.key_bytes[offset:offset+self.width])

    def expected_hit(self, ptr, length):
        return (ptr, length) == self.hit

    def external(self, symbol, entries):
        compatible, digest, lookup, signer = entries
        require(not self.reject, 'oversized context reaches a native call')
        if symbol == compatible:
            require(not self.compatible and self.args_fast(4) == (CACHE, PARAMS, SK, 4*self.width),
                    'caller checks a different cache, parameter, or key argument')
            self.compatible = True
        elif symbol == digest:
            count = 10 if self.pure else 8
            args = self.args_fast(count)
            frame, length, key, seed, root, random, *slices = args
            expected = (CONTEXT, self.context_len, MESSAGE, MESSAGE_LENGTH) if self.pure else (MESSAGE, MESSAGE_LENGTH)
            require(self.compatible and self.frame is None and length == self.length and random == RANDOM
                    and self.key_block(key, self.width, count) and self.key_block(seed, 2*self.width, count)
                    and self.key_block(root, 3*self.width, count) and tuple(slices) == expected,
                    'caller passes different SHAKE digest inputs')
            require(self.fast_local(frame, self.width+3*self.word, count) and frame.offset % self.word == 0
                    and all(p.region != 'stack' or p.offset + self.width <= frame.offset
                            or frame.offset + self.width+3*self.word <= p.offset for p in (key, seed, root)),
                    'caller gives the SHAKE helper an invalid result tuple')
            self.frame = frame
            # Abstract the checked helper return as arbitrary randomizer bytes and the owning Vec.
            self.store(frame, self.width, self.randomizer)
            for i, value in enumerate((self.length, DIGEST, self.length)):
                self.store(frame+self.width+i*self.word, self.word, value)
        elif symbol == lookup:
            require(self.frame is not None and not self.looked_up and
                    self.args_fast(5) == (ROWS, ROW_LEN, PARAMS, DIGEST, self.length),
                    'caller looks up the penultimate layer using a different digest')
            self.looked_up = True
            self.clear_volatile()
            self.regs.update(zip(('3', '4') if self.power else ('ax', 'dx'), self.hit))
            return False
        elif symbol == signer:
            require(self.frame is not None and self.looked_up and not self.signed,
                    'caller signs before digest and cache lookup or signs twice')
            out, p, key, seed, randomizer, digest_ptr, length, top, top_len, hit, hit_len = self.args_fast(11)
            output = (self.fast_local(out, 3*self.word, 11) if self.pure else out == OUT)
            require(output and p == PARAMS and self.key_block(key, 0, 11)
                    and self.key_block(seed, 2*self.width, 11)
                    and randomizer == self.frame and self.stack_bytes(randomizer, self.width) == self.randomizer
                    and (digest_ptr, length) == (DIGEST, self.length)
                    and (top, top_len) == (TOP, TOP_LEN) and self.expected_hit(hit, hit_len),
                    'caller signs with a different randomizer, digest view, key, or cache rows')
            if self.pure:
                require(all(p.region != 'stack' or p.offset+self.width <= out.offset
                            or out.offset+3*self.word <= p.offset for p in (key, seed, randomizer)),
                        'pure caller overlaps the signer result and inputs')
            self.signed = True
            self.store(out, len(self.signature), self.signature)
        elif symbol == self.release:
            require(self.signed and not self.released and self.call_args(3) == (DIGEST, self.length, 1),
                    'caller deallocates a different digest, size or alignment')
            self.released = True
        else:
            raise ValueError(f'native scalar SHAKE caller reached unexpected routine {symbol}')
        self.clear_volatile()
        return False

    def returned(self):
        require(self.regs[self.sp] == Pointer('stack')
                and (self.link if self.power else self.read(self.regs['sp'], 4)) == RETURN
                and (self.power or self.regs.get('ax') == OUT)
                and self.condition_restored
                and all(self.regs[reg] == value for reg, value in self.saved.items()),
                'caller changes the native return frame')
        if self.reject:
            require(self.rejected and not self.compatible and self.frame is None,
                    'caller returns without the oversized-context error')
        else:
            require(self.signed and self.released and tuple(self.signature_return) == self.signature,
                    'caller returns the wrong signature vector or leaves the digest allocation live')


@dataclass(frozen=True)
class DigestBits:
    bits: tuple


@dataclass(frozen=True)
class CacheRows:
    """A cache view supplied by the normally returning MRU policy."""

    update_hit: bool
    count: int
    match: int | None
    key: int
    high_mismatch: bool = False
    resident_keys: tuple[int, ...] | None = None
    resident_nodes: tuple[tuple[str, int], ...] | None = None

    @classmethod
    def from_policy(cls, target, hit, records):
        keys = tuple(key for key, _, _ in records)
        if not hit:
            # This branch never observes the numeric value of the index.
            return cls(False, len(keys), None, 0, resident_keys=keys)
        require(type(target) is int and target in keys, 'MRU hit has no corresponding resident row')
        match = target if target < len(keys) and keys[target] == target else keys.index(target)
        return cls(True, len(keys), match, target, resident_keys=keys,
                   resident_nodes=tuple((region, length) for _, region, length in records))

    def selected_nodes(self):
        if self.resident_nodes is None:
            return HIT, HIT_LEN
        region, length = self.resident_nodes[self.match]
        return Pointer(region), length


@dataclass(frozen=True)
class RowScan:
    pc: int
    cursor: str
    ordinal: str
    key: tuple[str, ...]
    count: str | None

    def observe(self, machine):
        require(machine.looked_up and machine.rows.update_hit, 'row scan begins without a live cache')
        registers = machine.regs
        ordinal = registers[self.ordinal]
        require(type(ordinal) is int and ordinal == machine.scan_steps and ordinal < machine.rows.count,
                'row scan does not advance the in-range ordinal from zero')
        cursor = ROWS + (24 + 32*(ordinal-1) if machine.power else 12 + 20*ordinal)
        key = (machine.rows.key,) if machine.power else (machine.rows.key, 0)
        length = machine.ctr+ordinal if machine.power else registers[self.count]
        require(registers[self.cursor] == cursor and tuple(registers[reg] for reg in self.key) == key
                and length == machine.rows.count, 'row scan has the wrong cursor, key, or remaining count')
        machine.scan_steps += 1


def row_scan(code, ends, power):
    """Bind the row-search loop step to exact loads, key comparison and increments."""
    expected = (('ldu', 'cmpld', 'bt', 'addi', 'bdnz') if power else
                ('movl', 'movl', 'xorl', 'xorl', 'orl', 'je', 'incl', 'addl', 'cmpl', 'jne'))
    candidates = []
    for pc, (op, args) in code.items():
        if op != expected[-1]:
            continue
        start = int(args[-1], 16)
        if start >= pc:
            continue
        block = sorted(k for k in code if start <= k <= pc)
        if tuple(code[k][0] for k in block) == expected:
            candidates.append(block)
    block, = candidates
    require(all(ends[a] == b for a,b in zip(block, block[1:])), 'row loop is not contiguous')
    operands = [code[k][1] for k in block]
    if power:
        (row, source), (loaded, key), (bit, hit), (ordinal, old, step), _ = operands
        stride, cursor = source.removesuffix(')').split('(')
        require(stride == '32' and loaded == row and bit == '2' and ordinal == old and step == '1'
                and len({row, cursor, ordinal, key}) == 4 and '0' not in (row, cursor, ordinal, key),
                'PowerPC64 row loop changes its compared key or cursor advance')
        result = RowScan(block[0], cursor, ordinal, (key,), None)
    else:
        (source, lo), (upper, hi), (key_lo, low), (key_hi, high), (combine, flags), (hit,), \
            (ordinal,), (stride, cursor), (compared, count), _ = operands
        require(source == f'({cursor})' and upper == f'0x4({cursor})'
                and lo == low == combine and hi == high == flags and stride == '$0x14'
                and compared == ordinal and len({lo, hi, key_lo, key_hi, ordinal, cursor, count}) == 7
                and '%esp' not in (lo, hi, key_lo, key_hi, ordinal, cursor, count),
                'i686 row loop changes its compared key or cursor advance')
        result = RowScan(block[0], cursor[2:], ordinal[2:], (key_lo[2:], key_hi[2:]), count[2:])
    require(int(hit, 16) > block[-1] and int(hit, 16) in code,
            'row loop hit does not exit to row selection')
    check_direct_probe(code, ends, result, power)
    return result


def check_direct_probe(code, ends, scan, power):
    expected = (('ld', 'cmpld', 'bf', 'sldi', 'add', 'ld', 'cmpld', 'bt') if power else (
        'movl', 'cmpl', 'jbe', 'leal', 'movl', 'movl', 'xorl', 'xorl', 'orl', 'movl', 'je'))
    previous = sorted(pc for pc in code if pc < scan.pc)
    candidates = [previous[i:i+len(expected)] for i in range(len(previous)-len(expected)+1)
                  if tuple(code[pc][0] for pc in previous[i:i+len(expected)]) == expected]
    block, = candidates[-1:]
    require(all(ends[a] == b for a, b in zip(block, block[1:])), 'direct row probe is not contiguous')
    operands = [code[pc][1] for pc in block]
    if power:
        ((rows, source), (key, count), (skip, fallback), (offset, shifted, shift), (entry, base, delta),
         (tree, field), (resident, target), (equal, hit)) = operands
        require(source.startswith('32(') and key == shifted == target == scan.key[0]
                and skip == '0' and shift == '5' and entry == delta == offset and base == rows
                and field == f'24({entry})' and tree == resident == entry and equal == '2'
                and len({key, count, rows, offset}) == 4 and '0' not in (key, count, rows, offset),
                'PowerPC64 direct probe changes its row address or equality test')
        setup = sorted(pc for pc in code if int(fallback, 16) <= pc < scan.pc)
        require([code[pc] for pc in setup] == [
            ('addi', [scan.cursor, rows, '-8']), ('li', [scan.ordinal, '0']), ('mtctr', [count])],
            'PowerPC64 direct probe changes the initial scan cursor or count')
    else:
        ((source, rows), (key, count), (fallback,), (scale, offset), (upper, hi), (lower, lo),
         (key_hi, xor_hi), (key_lo, xor_lo), (merge, result), (selected, ordinal), (hit,)) = operands
        require(source.startswith('0x10(')
                and (key, key_lo, key_hi) == ('%e'+scan.key[0], '%e'+scan.key[0], '%e'+scan.key[1])
                and scale == f'({key},{key},4)' and upper == f'0x10({rows},{offset},4)'
                and lower == f'0xc({rows},{offset},4)' and hi == xor_hi == merge and lo == xor_lo == result
                and selected == key and ordinal == '%e'+scan.ordinal and count == '%e'+scan.count
                and len({rows, count, key_lo, key_hi, hi, offset}) == 6 and lo == offset,
                'i686 direct probe changes its row address or equality test')
    require(int(fallback, 16) == ends[block[-1]] <= scan.pc and int(hit, 16) > scan.pc
            and int(hit, 16) in code, 'direct row probe changes its hit or scan continuation')


def word_bits(value, width):
    if isinstance(value, DigestBits):
        require(len(value.bits) == width, 'caller changes the width of a live digest word')
        return value.bits
    require(type(value) is int, 'caller performs digest arithmetic on a non-integer')
    return DECODER['bit_word'](value, width)


def word_value(bits):
    if all(bit in (0, 1) for bit in bits):
        return sum(bit << i for i, bit in enumerate(bits))
    return DigestBits(tuple(bits))


class MutableCaller(Caller):
    """Replay the inlined decoder with an independent symbol for each digest bit."""

    def __init__(self, *args):
        super().__init__(*args)
        self.digest_reads = []
        self.ctr = None
        self.rows = None
        self.scan_steps = 0
        self.row_key_reads = []
        self.row_node_reads = []

    def read_input(self, address, size, word):
        if self.looked_up and self.rows is not None:
            if address == CACHE+5*word and size == word:
                require(self.rows.update_hit, 'caller reads cache rows after an absent update result')
                return self.rows.count
            if address.region == ROWS.region:
                stride = 32 if self.power else 20
                row, field = divmod(address.offset, stride)
                require(0 <= row < self.rows.count, 'caller reads beyond the post-update rows')
                if size == word and field in (word, 2*word):
                    require(row == self.rows.match, 'caller reads the node vector of a different tree')
                    self.row_node_reads.append((row, field))
                    ptr, length = self.rows.selected_nodes()
                    return ptr if field == word else length
                if self.rows.resident_keys is not None:
                    tree = self.rows.resident_keys[row]
                else:
                    mismatch = 2**32 if self.rows.high_mismatch else 1
                    tree = self.rows.key if row == self.rows.match else self.rows.key+mismatch
                tree_offset = 24 if self.power else 12
                if field == tree_offset and size == word:
                    self.row_key_reads.append((row, 0))
                    return tree if self.power else tree % 2**32
                if not self.power and field == tree_offset+4 and size == word:
                    self.row_key_reads.append((row, 1))
                    return tree >> 32
                raise ValueError('native scalar SHAKE caller reads a different penultimate row field')
        if address.region == DIGEST.region:
            require(self.frame is not None and not self.released and size == 1
                    and 0 <= address.offset < self.length, 'caller reads outside the live digest allocation')
            self.digest_reads.append(address.offset)
            return DigestBits(tuple(2 + 8*address.offset + i for i in range(8)))
        if address.region == PARAMS.region and size == 4:
            base = 16 if self.power else 4
            fields = {base+4*i: field for i, field in enumerate(('h', 'd', 'hp', 'a', 'k'))}
            if address.offset in fields:
                return self.geometry[fields[address.offset]]
        return super().read_input(address, size, word)

    def external(self, symbol, entries):
        if symbol != entries[2]:
            return super().external(symbol, entries)
        width = 64 if self.power else 32
        count = 6 if self.power else 7
        cache, depth, height, key, seed, *index = self.args_fast(count)
        p = self.geometry
        require(self.compatible and self.frame is not None and not self.looked_up and not self.reject
                and (cache, depth, height) == (CACHE, p['d'], p['hp'])
                and self.key_block(key, 0, count) and self.key_block(seed, 2*self.width, count),
                'caller passes different cache update arguments')
        start = (p['a'] * p['k'] + 7) // 8
        tree_bits = p['h'] - p['hp']
        end = start + (tree_bits + 7) // 8
        shift = (p['d']-2) * p['hp']
        require(0 < p['hp'] <= 9 and shift >= 0 and shift+p['hp'] == tree_bits <= 64 and end <= self.length,
                'mutable caller needs a supported digest geometry')
        tree = DECODER['be_bits'](start, end, tree_bits, 64)
        expected = tree[shift:] + (0,)*shift
        require(tuple(bit for word in index for bit in word_bits(word, width)) == expected
                and self.digest_reads == list(range(start, end)),
                'caller passes a different penultimate-tree index to the cache update')
        self.looked_up = True
        self.clear_volatile()
        tag = UPDATE_RESULT if self.rows.update_hit else 0
        self.regs.update(zip(('3', '4') if self.power else ('ax', 'dx'), (tag, UNUSED_LEN)))
        if self.rows.update_hit:
            require(0 <= self.rows.key < 2**p['hp'], 'invalid penultimate-tree specialization')
            # Specialize only the bits proved to form the index. An accidental
            # later use of another digest bit remains symbolic and fails closed.
            assignments = {bit: (self.rows.key >> i) & 1
                           for i, bit in enumerate(expected[:p['hp']])}

            def specialize(word):
                if isinstance(word, DigestBits):
                    return word_value(tuple(assignments.get(bit, bit) for bit in word.bits))
                return word

            self.regs = {reg: specialize(value) for reg, value in self.regs.items()}
            self.stack = {offset: (size, specialize(value)) for offset, (size, value) in self.stack.items()}
        return False

    def expected_hit(self, ptr, length):
        rows = self.rows
        probed = rows.update_hit and rows.key < rows.count
        direct = probed and rows.key == rows.match
        scan_count = 0
        if rows.update_hit and not direct:
            scan_count = rows.count if rows.match is None else rows.match+1
        require(self.scan_steps == scan_count, 'row search skips a position before matching or exhausting the cache')
        positions = ([rows.key] if probed else []) + list(range(scan_count))
        keys = [(i, half) for i in positions for half in range(1 if self.power else 2)]
        # The i686 direct probe loads the high half before the low half.
        if probed and not self.power:
            keys[:2] = reversed(keys[:2])
        require(self.row_key_reads == keys, 'caller probes a different sequence of penultimate keys')
        if rows.update_hit and rows.match is not None:
            fields = [(rows.match, self.word), (rows.match, 2*self.word)]
            require(sorted(self.row_node_reads) == fields, 'caller rereads the wrong penultimate node fields')
            return (ptr, length) == rows.selected_nodes()
        return ptr == 0 and not self.row_node_reads

    def taken(self, op, args):
        if op == 'bdnz':
            require(self.power and type(self.ctr) is int and self.ctr > 0, 'invalid digest loop counter')
            self.ctr -= 1
            return self.ctr != 0
        if op == 'ja':
            a, b = self.compare[0]
            require(type(a) is int and type(b) is int, 'caller compares a digest word as a range bound')
            return a % 2**32 > b % 2**32
        if op == 'jae':
            a, b = self.compare[0]
            require(type(a) is int and type(b) is int, 'caller compares a row cursor as a range bound')
            return a % 2**32 >= b % 2**32
        return super().taken(op, args)

    def step(self, op, args):
        if self.frame is None:
            return super().step(op, args)
        if self.power:
            if op == 'mtctr':
                self.ctr = self.regs[args[0]]
                bound = self.rows.count if self.looked_up else 8
                require(type(self.ctr) is int and 0 < self.ctr <= bound, 'invalid mutable caller loop width')
            elif op == 'ldu':
                dst, source = args
                new = self.paddr(source)
                base = source.split('(')[1][:-1]
                require(self.looked_up and isinstance(new, Pointer) and new.region == ROWS.region and dst != base,
                        'invalid mutable row update address')
                self.regs[dst] = self.read(new, 8)
                self.regs[base] = new
            elif op == 'lbzu':
                dst, source = args
                new = self.paddr(source)
                base = source.split('(')[1][:-1]
                require(isinstance(new, Pointer) and new.region == DIGEST.region and dst != base,
                        'invalid digest byte update address')
                self.regs[dst] = word_value(word_bits(self.read(new, 1), 8) + (0,)*56)
                self.regs[base] = new
            elif op in ('mullw', 'neg'):
                dest, left, *right = args
                val = self.regs[left]
                if right:
                    # The low 32 bits of a signed product are sign-extended.
                    val *= self.regs[right[0]]
                    val = DECODER['signed'](val % 2**32, 32)
                else:
                    val = (-val) % 2**64
                self.regs[dest] = val
            elif op == 'rldimi':
                dest, source, shift, first = args
                shift, first = int(shift), int(first)
                require(0 <= shift < 64 and 0 <= first <= 63-shift, 'unsupported digest rotate mask')
                incoming = word_bits(self.regs[source], 64)
                old = word_bits(self.regs[dest], 64)
                rotated = incoming[-shift:] + incoming[:-shift] if shift else incoming
                self.regs[dest] = word_value(old[:shift] + rotated[shift:64-first] + old[64-first:])
            elif op in ('srd', 'and'):
                dest, left, right = args
                x, y = self.regs[left], self.regs[right]
                if op == 'srd':
                    shift = y & 127
                    bits = (word_bits(x, 64) + (0,)*128)[shift:shift+64]
                else:
                    bits = DECODER['arithmetic']('and', '', 64, word_bits(x, 64), word_bits(y, 64))
                self.regs[dest] = word_value(bits)
            elif op in ('cmplw', 'cmplwi', 'cmpld'):
                field, left, right = args if len(args) == 3 else ('0', *args)
                require(field == '0', 'mutable digest comparison changes a preserved condition field')
                modulus = 2**32 if op.startswith('cmplw') else 2**64
                self.compare[0] = (self.regs[left] % modulus,
                                   (int(right) if op.endswith('i') else self.regs[right]) % modulus)
            elif op == 'cmpldi' and args[-1] == '0' and self.regs[args[-2]] == UPDATE_RESULT:
                require(len(args) == 2, 'cache tag comparison overwrites a preserved condition field')
                self.compare[0] = (1, 0)
            else:
                super().step(op, args)
            return
        self.step_i686(op, args)

    def step_i686(self, op, args):
        if op == 'movzbl' and '(' in args[0] and self.xaddr(args[0]).region == DIGEST.region:
            byte = self.read(self.xaddr(args[0]), 1)
            self.regs[args[1][2:]] = word_value(word_bits(byte, 8) + (0,)*24)
        elif op == 'negb':
            require(args == ['%cl'], 'caller negates a different tree-mask shift count')
            value = self.regs['cx']
            self.regs['cx'] = (value & ~255) | (-value & 255)
            self.compare.clear()
        elif op in ('shldl', 'shrdl'):
            count, source, dest = args
            shift = self.xread(count, 1) & 31
            if shift:
                old = word_bits(self.xread(dest, 4), 32)
                incoming = word_bits(self.xread(source, 4), 32)
                bits = ((incoming + old)[32-shift:64-shift] if op == 'shldl'
                        else (old + incoming)[shift:shift+32])
                self.regs[dest[2:]] = word_value(bits)
                self.compare.clear()
        elif op in ('shll', 'shrl', 'andl', 'orl', 'xorl') and args[0] != args[1]:
            source, dest = args
            a = word_bits(self.xread(dest, 4), 32)
            b = self.xread(source, 4)
            if op in ('shll', 'shrl'):
                shift = b & 31
                if shift == 0:
                    return
                bits = DECODER['arithmetic']('shl' if op == 'shll' else 'lshr', '', 32, a, shift)
            elif op == 'xorl':
                require(self.looked_up and type(b) is int and all(bit in (0, 1) for bit in a),
                        'caller XORs unresolved row words')
                bits = word_bits(self.xread(dest, 4)^b, 32)
            else:
                bits = DECODER['arithmetic'](op[:-1], '', 32, a, word_bits(b, 32))
            self.regs[dest[2:]] = word_value(bits)
            self.compare.clear()
            if self.looked_up and type(self.regs[dest[2:]]) is int:
                self.compare[0] = self.regs[dest[2:]], 0
        elif op == 'testl' and self.xread(args[0], 4) == UPDATE_RESULT:
            require(args[0] == args[1], 'caller tests different cache update tags')
            self.compare[0] = 1, 0
        elif op == 'incl' and isinstance(self.xread(args[0], 4), Pointer):
            self.regs[args[0][2:]] += 1
            self.compare.clear()
        elif op == 'addl' and isinstance(self.xread(args[0], 4), Pointer):
            self.regs[args[1][2:]] = self.xread(args[0], 4) + self.xread(args[1], 4)
            self.compare.clear()
        else:
            super().step(op, args)


def check(objdump, path, obj, instruction_ends, callers, geometry, policy_results=None):
    power = obj.order == 'big'
    decoder = runpy.run_path(str(HERE / ('publication_powerpc.py' if power
                                         else 'publication_x86.py')))['decode']
    for name, width, pure, mutable, entries, release in callers:
        section, start = obj.symbols['.text.'+name]
        local = {obj.symbols[entry]: entry for entry in entries if entry is not None}
        if power:
            code, _ = decoder(objdump, path, name, '.text.')
            for entry in (name, *local.values()):
                check_descriptor(obj, entry)
        else:
            code, _ = decoder(objdump, path, name)
            require(obj.symbols[name] == (section, 0), 'caller uses a different i686 entry')
        ends = instruction_ends(objdump, path, obj.sections[section], obj)
        require(start == min(code) == 0 and set(ends) == set(code), 'caller has incomplete native instruction coverage')
        scan = row_scan(code, ends, power) if mutable else None
        contexts = (ContextRange(0, 255), ContextRange(256, (1 << (obj.pointer*8-1))-1)) if pure else (None,)
        for params in geometry:
            if params['n'] != width:
                continue
            for context in contexts:
                rejected = context and context.low > 255
                if mutable:
                    bound = 2**params['hp']
                    scan_cases = (CacheRows(False, 0, None, 0),) if rejected else (
                        CacheRows(False, 0, None, 0), CacheRows(True, 0, None, 0),
                        CacheRows(True, 1, 0, 0), CacheRows(True, 3, 0, 7),
                        CacheRows(True, 5, 3, 1), CacheRows(True, 5, 3, 1, True),
                        CacheRows(True, 5, None, 1), CacheRows(True, bound, bound-1, bound-1),
                        CacheRows(True, bound, bound-1, 0),
                    )
                    if not rejected and policy_results is not None:
                        scan_cases += tuple(CacheRows.from_policy(*result) for result in
                                            policy_results[width, params['m']])
                else:
                    scan_cases = (False,) if rejected else (False, True)
                for case in scan_cases:
                    try:
                        caller = MutableCaller if mutable else Caller
                        machine = caller(obj, width, params['m'], pure, mutable, context, bool(case), release)
                        if mutable:
                            machine.geometry = params
                            machine.rows = case
                        replay(obj, section, code, ends, machine, entries, local_symbols=local,
                               runtime_symbols=(release,), scan_budget=10*case.count if mutable else 0,
                               scan_entry=scan)
                    except (ValueError, KeyError, TypeError) as error:
                        raise ValueError(f'{name}: {error}') from error
