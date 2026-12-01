"""Replay the pinned portable Keccak object, checking the round loop and ABI."""

from dataclasses import dataclass
from functools import reduce
from operator import xor
from pathlib import Path
import re
import runpy
import subprocess


HERE = Path(__file__).resolve().parent
SPEC = HERE.parents[1] / 'lean' / 'Spec' / 'Shake256.lean'


def spec_tables():
    source = SPEC.read_text()
    rot, constants = (re.search(rf'def {name} : Array \w+ := #\[(.*?)\]', source, re.S)[1]
                      for name in ('rotations', 'rc'))
    rotations = [int(x) for x in re.findall(r'\d+', rot)]
    rounds = [int(x, 16) for x in re.findall(r'0x[0-9a-f]+', constants)]
    require(len(rotations) == 25 and len(rounds) == 24, 'has different specification table extents')
    return rotations, rounds


def require(condition, message):
    if not condition:
        raise ValueError(f'native scalar Keccak {message}')


@dataclass(frozen=True)
class Address:
    region: str
    offset: int = 0

    def __add__(self, offset):
        return Address(self.region, self.offset+offset)


ZERO, ONE = frozenset(), frozenset((0,))
INPUTS = tuple(tuple(frozenset((1+64*i+j,)) for j in range(64)) for i in range(25))


def constant(value, width):
    return tuple(ONE if (value >> i) & 1 else ZERO for i in range(width))


def word(value, width):
    if isinstance(value, int):
        return constant(value, width)
    require(isinstance(value, tuple) and len(value) == width, 'reads an unresolved lane word')
    return value


class Logic:
    def __init__(self):
        self.products = {}

    @staticmethod
    def xor(a, b):
        require(len(a) == len(b), 'XOR operands have different widths')
        return tuple(x ^ y for x, y in zip(a, b))

    @staticmethod
    def neg(a):
        return tuple(x ^ ONE for x in a)

    def and_(self, a, b):
        require(len(a) == len(b), 'AND operands have different widths')

        def multiply(x, y):
            if not x or y == ONE or x == y:
                return x
            if not y or x == ONE:
                return y
            if x ^ y == ONE:
                return ZERO
            return self.products.setdefault(frozenset((x, y)), frozenset((1601+len(self.products),)))
        return tuple(multiply(x, y) for x, y in zip(a, b))

    @staticmethod
    def rot(a, n):
        return a[-n:] + a[:-n]


def projected_round(ops, lanes, rc, rotations):
    parity = [reduce(ops.xor, lanes[x::5]) for x in range(5)]
    delta = [ops.xor(parity[(x-1)%5], ops.rot(parity[(x+1)%5], 1)) for x in range(5)]
    moved = []
    for j in range(25):
        x, y = j%5, j//5
        k = (x+3*y)%5 + 5*x
        moved.append(ops.rot(ops.xor(lanes[k], delta[k%5]), rotations[k]))
    result = []
    for j, lane in enumerate(moved):
        row, x = (j//5)*5, j%5
        result.append(ops.xor(lane, ops.and_(ops.neg(moved[row+(x+1)%5]), moved[row+(x+2)%5])))
    result[0] = ops.xor(result[0], rc)
    return result


def check_projection(lean):
    class Lean:
        xor = staticmethod(lambda a, b: f'({a} ^^^ {b})')
        and_ = staticmethod(lambda a, b: f'({a} &&& {b})')
        neg = staticmethod(lambda a: f'(~~~{a})')
        rot = staticmethod(lambda a, n: f'(BitVec.rotateLeft {a} {n})')

    rotations, constants = spec_tables()
    expressions = projected_round(Lean, [f'a[{i}]!' for i in range(25)], 'c', rotations)
    table = ', '.join(hex(value) for value in constants)
    source = [
        'import Spec.ShakeWords', 'open Spec.Keccak',
        f'theorem nativeScalarConstants : (#[{table}] : Array Lane) = rc := rfl',
        '#print axioms nativeScalarConstants',
    ]
    names = ['nativeScalarConstants']
    for i, expr in enumerate(expressions):
        name = f'nativeScalarRound{i}'
        names.append(name)
        source += [f'theorem {name} (a : State) (c : Lane) :',
                   f'  {expr} = (round a c)[{i}]! := by',
                   f'  rw [roundAt _ _ {i} (by decide)]', '  rfl',
                   f'#print axioms {name}']
    result = subprocess.run(['lake', 'env', 'lean', '--stdin'], input='\n'.join(source)+'\n',
                            text=True, capture_output=True, cwd=lean)
    require(result.returncode == 0, f'projection failed its Lean check\n{result.stdout}{result.stderr}')
    for name in names:
        report, = re.findall(rf"^'{name}' (?:does not depend on any axioms|"
                             r"depends on axioms: \[([^\]]*)\])$", result.stdout, re.M)
        require(set(report.split(', ')) <= {'', 'propext', 'Classical.choice', 'Quot.sound'},
                'round projection uses an unexpected Lean axiom')


class Machine:
    def __init__(self, obj, section, code, following, refs, constants):
        self.obj, self.section, self.code, self.following, self.refs = obj, section, code, following, refs
        self.constants = constants
        self.power = obj.order == 'big'
        self.width = 64 if self.power else 32
        self.word_bytes = self.width//8
        self.logic = Logic()
        self.regs = {}
        self.stack = {}
        self.state = dict(enumerate(self.split(INPUTS)))
        self.saved = {r: Address('saved '+r) for r in (('2', *(str(i) for i in range(13,32)))
                    if self.power else ('bp','bx','si','di'))}
        self.regs.update(self.saved)
        self.sp = '1' if self.power else 'sp'
        self.regs[self.sp] = Address('stack')
        self.regs['3' if self.power else 'cx'] = Address('state')
        if not self.power:
            self.stack[0] = Address('return')
        self.counter = None
        self.zero = None
        self.reads = []
        self.pending_toc = None

    def split(self, lanes):
        return tuple(lane[i:i+self.width] for lane in lanes for i in range(0,64,self.width))

    def read(self, address):
        require(isinstance(address, Address) and address.offset % self.word_bytes == 0,
                'reads through an invalid word pointer')
        region, at = address.region, address.offset
        if region == 'stack' and at in self.stack:
            return self.stack[at]
        if region == 'state' and 0 <= at < 200:
            return self.state[at//self.word_bytes]
        if region == 'constant table':
            section, origin = self.table
            offset = at-origin
            require(0 <= offset < 192, 'reads beyond the Keccak constants')
            self.reads.append(offset)
            return self.obj.word(section, at, self.word_bytes)
        raise ValueError('native scalar Keccak reads outside the state, frame, and constant table')

    def store(self, address, value):
        require(isinstance(address, Address) and address.offset % self.word_bytes == 0,
                'stores through an invalid word pointer')
        region, at = address.region, address.offset
        if region == 'stack':
            floor = -240 if self.power else max(-312, self.regs[self.sp].offset)
            require(floor <= at <= -self.word_bytes, 'writes outside the live frame')
            self.stack[at] = value
        elif region == 'state':
            require(0 <= at < 200, 'writes beyond the state')
            self.state[at//self.word_bytes] = value
        else:
            raise ValueError('native scalar Keccak writes to a read-only region')

    def bind_constants(self, symbol, addend):
        section, origin = self.obj.symbols[symbol]
        start = origin+addend
        require(not any(start-7 <= at < start+192 for at in self.obj.relocations[section]),
                'relocates bytes in the round constant table')
        require([self.obj.word(section, start+8*i, 8) for i in range(24)] == self.constants,
                'selects a different FIPS round constant table')
        self.table = section, start
        return Address('constant table', start)

    def power_step(self, pc, op, args):
        refs = self.refs[pc]
        if op in ('addis', 'addi') and refs:
            ((location, ref),) = refs
            at = pc-self.obj.sections[self.section].address
            encoded = self.obj.word(self.section, at, 4)
            dest, base, value = args
            require(location == at+2 and value == '0' and encoded & 0xffff == 0,
                    'changes the PowerPC TOC instruction or relocation placement')
            if op == 'addis':
                require(ref.kind == 'R_PPC64_TOC16_HA' and base == '2'
                        and self.regs[base] == self.saved['2'] and self.pending_toc is None,
                        'changes the high TOC relocation')
                self.pending_toc = dest, ref.symbol, ref.addend
                self.regs[dest] = Address('TOC high')
            else:
                require(ref.kind == 'R_PPC64_TOC16_LO' and self.regs[base] == Address('TOC high')
                        and self.pending_toc == (base, ref.symbol, ref.addend),
                        'changes the low TOC relocation')
                self.pending_toc = None
                self.regs[dest] = Address('TOC data')
                self.toc = ref.symbol, ref.addend
            return
        require(not refs, 'has an unvalidated PowerPC instruction relocation')
        dest, *sources = args
        if op in ('ld', 'ldu', 'std'):
            displacement, base = re.fullmatch(r'(-?\d+)\((\d+)\)', sources[0]).groups()
            require(base != '0', 'selects a PowerPC zero-base memory operand')
            address = self.regs[base]+int(displacement)
            if op == 'std':
                self.store(address, self.regs[dest])
            else:
                self.regs[dest] = self.read(address)
                if op == 'ldu':
                    require(dest != base, 'updates the load register as its own base')
                    self.regs[base] = address
        elif op == 'li':
            self.regs[dest] = int(sources[0])
        elif op == 'addi':
            base, amount = sources
            require(base != '0', 'selects a PowerPC zero-base add')
            value = self.regs[base]
            if value == Address('TOC data'):
                symbol, addend = self.toc
                self.regs[dest] = self.bind_constants(symbol, addend+int(amount)+8)+(-8)
            else:
                self.regs[dest] = value+int(amount)
        elif op == 'mr':
            self.regs[dest] = self.regs[sources[0]]
        elif op == 'mtctr':
            self.counter = self.regs[dest]
        elif op == 'rotldi':
            self.regs[dest] = self.logic.rot(word(self.regs[sources[0]], 64), int(sources[1]))
        elif op in ('xor', 'andc'):
            a, b = [word(self.regs[r], 64) for r in sources]
            self.regs[dest] = self.logic.xor(a,b) if op == 'xor' else self.logic.and_(a,self.logic.neg(b))
        else:
            raise ValueError(f'unmodeled native Keccak PowerPC instruction {op} {args}')

    def xaddress(self, operand):
        match = re.fullmatch(r'(-?0x[0-9a-f]+)?\(%e(\w+)\)', operand)
        require(match is not None, 'uses a different i686 operand form')
        return self.regs[match[2]]+int(match[1] or '0', 0)

    def xread(self, operand):
        if '(' in operand:
            return self.read(self.xaddress(operand))
        if operand.startswith('$'):
            return int(operand[1:], 0)
        return self.regs[operand[2:]]

    def xwrite(self, operand, value):
        if '(' in operand:
            self.store(self.xaddress(operand), value)
        else:
            self.regs[operand[2:]] = value

    def intel_step(self, pc, op, args):
        refs = self.refs[pc]
        if refs:
            ((at, ref),) = refs
            start = pc-self.obj.sections[self.section].address
            value = self.regs.get(args[1][2:])
            if op == 'addl':
                require(ref.kind == 'R_386_GOTPC' and ref.symbol == '_GLOBAL_OFFSET_TABLE_'
                        and at == start+2 and isinstance(value, Address) and value.region == 'local return'
                        and self.obj.word(self.section, at, 4, signed=True) == at-value.offset,
                        'changes the PIC thunk relocation')
                self.xwrite(args[1], Address('GOT'))
                self.zero = None
            else:
                require(op == 'leal' and ref.kind == 'R_386_GOTOFF'
                        and self.xaddress(args[0]) == Address('GOT')
                        and at == start+2 and self.following[pc] == pc+6,
                        'changes the round constant relocation')
                self.xwrite(args[1], self.bind_constants(
                    ref.symbol, self.obj.word(self.section, at, 4, signed=True)))
            return
        if op == 'calll':
            nxt = self.following[pc]
            require(args == [hex(nxt)] and nxt == pc+5 and self.obj.word(self.section, pc, 1) == 0xe8
                    and self.obj.word(self.section, pc+1, 4) == 0, 'changes the address-only local call')
            self.regs['sp'] += -4
            self.store(self.regs['sp'], Address('local return', nxt))
        elif op == 'pushl':
            value = self.xread(args[0])
            self.regs['sp'] += -4
            self.store(self.regs['sp'], value)
        elif op == 'popl':
            self.xwrite(args[0], self.read(self.regs['sp']))
            self.regs['sp'] += 4
        elif op == 'movl':
            self.xwrite(args[1], self.xread(args[0]))
        elif op in ('addl', 'subl'):
            amount = self.xread(args[0])
            self.xwrite(args[1], self.xread(args[1])+(amount if op == 'addl' else -amount))
            self.zero = None
        elif op == 'decl':
            value = self.xread(args[0])-1
            require(0 <= value < 24, 'changes the i686 round counter range')
            self.zero = value == 0
            self.counter = value
            self.xwrite(args[0], value)
        elif op in ('andl', 'xorl'):
            a,b = (word(self.xread(operand),32) for operand in args)
            self.xwrite(args[1], self.logic.and_(a,b) if op == 'andl' else self.logic.xor(a,b))
            self.zero = None
        elif op == 'notl':
            self.xwrite(args[0], self.logic.neg(word(self.xread(args[0]),32)))
        elif op in ('shldl','shrdl'):
            amount = self.xread(args[0]) & 31
            src,dest = (word(self.xread(operand),32) for operand in args[1:])
            if amount:
                shifted = src[32-amount:] + dest[:32-amount] if op == 'shldl' else dest[amount:] + src[:amount]
                self.xwrite(args[2], shifted)
                self.zero = None
        elif op != 'nopl':
            raise ValueError(f'unmodeled native Keccak i686 instruction {op} {args}')

    def step(self, pc):
        (self.power_step if self.power else self.intel_step)(pc, *self.code[pc])

    def returned(self, pc):
        require(self.code[pc] == ('blr' if self.power else 'retl', []) and not self.refs[pc],
                'uses a different return instruction')
        require(self.regs[self.sp] == Address('stack')
                and (self.power or self.read(self.regs['sp']) == Address('return'))
                and all(self.regs.get(r) == v for r,v in self.saved.items()),
                'fails to restore its frame or nonvolatile registers')
        return tuple(self.state[i] for i in range(200//self.word_bytes))

    def remap_round(self, words):
        # Substitute only values proved equal to a complete output word. A
        # surviving partial result must be overwritten before it can be used.
        replacements = dict(zip(words, self.split(INPUTS)))
        require(len(replacements) == len(words), 'cannot identify distinct output lane words')
        for bank in (self.regs, self.stack, self.state):
            for key, value in list(bank.items()):
                if isinstance(value, tuple):
                    bank[key] = replacements.get(value)
        self.logic = Logic()


def instruction_ends(objdump, path, section, obj):
    text = subprocess.check_output([objdump, '--disassemble', '--section', section.name,
                                    '--no-symbolize-operands', path], text=True)
    ends = {}
    end = 0
    for address, octets in re.findall(r'(?m)^\s*([0-9a-f]+):[ \t]+((?:[0-9a-f]{2} )*[0-9a-f]{2})[ \t]+', text):
        pc, raw = int(address, 16), bytes.fromhex(octets)
        require(pc == end and obj.raw[section.offset+pc:section.offset+pc+len(raw)] == raw,
                'has incomplete instruction coverage')
        end = pc+len(raw)
        ends[pc] = end
    return ends


def check(objdump, path, obj):
    (symbol,) = [name for name in obj.symbols
                 if name.startswith('_R') and '7prehash21keccak_f1600_portable' in name]
    power = obj.order == 'big'
    decode = runpy.run_path(str(HERE / ('publication_powerpc.py' if power else 'publication_x86.py')))['decode']
    section, start = obj.symbols['.text.'+symbol]
    code, _ = decode(objdump,path,symbol,'.text.') if power else decode(objdump,path,symbol)
    require(start == 0 and min(code) == 0 and (power or obj.symbols[symbol] == (section,0)),
            'uses a different portable function entry')
    pcs = sorted(code)
    following = instruction_ends(objdump, path, obj.sections[section], obj)
    require(set(following) == set(code), 'has unmodeled instruction bytes')
    refs = {pc: obj.code_relocations(section,pc,following[pc]) for pc in pcs}
    (branch,) = [pc for pc, (op, _) in code.items() if op == ('bdnz' if power else 'jne')]
    loop = int(code[branch][1][0],16)
    require(not refs[branch] and loop in code and 0 < loop < branch, 'has a different local round branch')
    rotations, constants = spec_tables()
    machine = Machine(obj,section,code,following,refs,constants)
    for pc in (pc for pc in pcs if pc < loop):
        machine.step(pc)
    body = [pc for pc in pcs if loop <= pc < branch]
    exit_code = [pc for pc in pcs if branch < pc]
    for index, rc in enumerate(constants):
        machine.reads.clear()
        for pc in body:
            machine.step(pc)
        reads = [8*index] if power else [8*index+4,8*index]
        require(machine.reads == reads, 'reads a different sequence of round constants')
        if power:
            machine.counter -= 1
        require(machine.counter == 23-index and (power or machine.zero == (index == 23)),
                'takes a different number of rounds')
        expected = machine.split(projected_round(machine.logic,INPUTS,constant(rc,64),rotations))
        # The native epilogue projects the live loop representation into the
        # caller's lane order. It only runs on the final round in the real code.
        snapshot = machine.regs.copy(),machine.stack.copy(),machine.state.copy()
        for pc in exit_code:
            if code[pc][0] == ('blr' if power else 'retl'):
                actual = machine.returned(pc)
                break
            machine.step(pc)
        else:
            raise ValueError('native scalar Keccak never reaches its epilogue return')
        require(actual == expected, f'round {index+1} differs from FIPS 202')
        if index < 23:
            machine.regs,machine.stack,machine.state = snapshot
            machine.remap_round(expected)
