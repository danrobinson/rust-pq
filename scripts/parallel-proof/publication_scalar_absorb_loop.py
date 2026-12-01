"""Check the native scalar SHAKE absorb loop for representable slice lengths."""

from dataclasses import dataclass
from pathlib import Path
import runpy


SPONGE = runpy.run_path(str(Path(__file__).with_name('publication_scalar_absorb.py')))
AbsorbReplay, Pointer, require, RATE, step_body = (
    SPONGE[name] for name in ('AbsorbReplay', 'Pointer', 'require', 'RATE', 'step_body'))


def affine(bound, used, words, bias):
    return Affine(bound, used, words, bias) if used or words else bias


@dataclass(frozen=True)
class Affine:
    """An integer expression in U and Q, with U >= 0, Q >= 0, U + 8*Q <= bound."""

    bound: int
    used: int
    words: int
    bias: int

    def __add__(self, other):
        if isinstance(other, Affine):
            require(self.bound == other.bound, 'mixes distinct absorb arithmetic domains')
            return affine(self.bound, self.used+other.used, self.words+other.words, self.bias+other.bias)
        if isinstance(other, int):
            return affine(self.bound, self.used, self.words, self.bias+other)
        return NotImplemented

    __radd__ = __add__

    def __mul__(self, factor):
        return affine(self.bound, self.used*factor, self.words*factor, self.bias*factor)

    __rmul__ = __mul__

    def __sub__(self, other):
        return self+(-1*other)

    def __rsub__(self, other):
        return other+(-1*self)

    def __invert__(self):
        return -1-self

    def extrema(self):
        # For fixed Q the extrema occur at U=0 or U=bound-8*Q.
        # Both endpoints are affine in Q, so test its two integer endpoints.
        last = self.bound//8
        values = tuple(self.bias+self.used*u+self.words*q for q in (0,last)
                       for u in (0,self.bound-8*q))
        return min(values), max(values)

    def __mod__(self, modulus):
        lo, hi = self.extrema()
        require(lo//modulus == hi//modulus, 'has an unresolved native absorb integer wrap')
        return self - (lo//modulus)*modulus

    def __lt__(self, other):
        low, high = extrema(self-other)
        require(high < 0 or low >= 0, 'branches on an unresolved absorb length')
        return high < 0

    def __le__(self, other):
        low, high = extrema(self-other)
        require(high <= 0 or low > 0, 'branches on an unresolved absorb length')
        return high <= 0

    def __gt__(self, other):
        return not self <= other

    def __ge__(self, other):
        return not self < other

    def div_word(self):
        require(self.used % 8 == self.words % 8 == 0 and 0 <= self < 2**64,
                'computes an unresolved PowerPC word count')
        return affine(self.bound, self.used//8, self.words//8, self.bias//8)


def extrema(value):
    return value.extrema() if isinstance(value, Affine) else (value, value)


def equal_branch(left, right):
    lo, hi = extrema(left-right)
    require(lo == hi == 0 or hi < 0 or lo > 0, 'tests an unresolved absorb equality')
    return lo == hi == 0


class SymbolicAbsorb(AbsorbReplay):
    def __init__(self, obj, position, length, used=0):
        super().__init__(obj, position, 0)
        self.length, self.consumed = length, used
        self.ordered_flags = False
        if self.power:
            self.regs['5'] = length
        else:
            self.stack[12] = (4,length)

    def data_at(self, at, size):
        require(0 <= at <= at+size <= self.length, 'reads outside the symbolic absorb slice')
        return tuple(frozenset((('input', at+i),)) for i in range(size))

    def read_input(self, address, size, word):
        if address.region == 'input':
            return self.data_at(address.offset,size)
        return super().read_input(address,size,word)

    def check_chunk(self, end, cursor):
        size = end-self.consumed
        require(isinstance(size,int) and 0 <= size <= RATE-self.chunk_cursor,
                'has an unresolved absorb chunk length')
        expected = list(self.initial)
        for i, byte in enumerate(self.data_at(self.consumed,size), self.chunk_cursor):
            physical = i ^ 7 if self.power else i
            expected[physical] ^= byte
        require(self.cursor == cursor and self.state == expected,
                'changes the symbolic absorb lanes or cursor')

    def xstep(self, op, args):
        if op in ('cmpl', 'cmpb', 'subl'):
            self.ordered_flags = True
        elif op in ('addl', 'andl', 'decl', 'incl', 'orb', 'shll', 'shldl', 'shrl',
                    'testb', 'testl', 'xorl'):
            self.ordered_flags = False
        if op == 'sete' and isinstance(self.compare[0][0], Affine):
            require(args[0] in ('%bh','%bl'), 'sets a different absorb condition byte')
            self.byte_registers[args[0]] = int(equal_branch(*self.compare[0]))
            self.regs.pop('bx',None)
        else:
            super().xstep(op,args)

    def pstep(self, op, args):
        if op.startswith('cmp'):
            require(op in ('cmpdi', 'cmpldi', 'cmpld', 'cmplw'), 'uses an unsupported absorb comparison')
            _, left, right = args if len(args) == 3 else ('0', *args)
            operands = (self.regs[left], int(right) if op.endswith('i') else self.regs[right])
            low_limit, high_limit = (-2**63, 2**63) if op == 'cmpdi' else (0, 2**(32 if op == 'cmplw' else 64))
            require(all(low_limit <= lo and hi < high_limit for lo,hi in map(extrema,operands)),
                    'compares an unresolved native PowerPC absorb word')
        if op == 'rldicl' and isinstance(self.regs[args[1]], Affine):
            require(args[2:] == ['61','3'], 'shifts a different PowerPC word count')
            self.regs[args[0]] = self.regs[args[1]].div_word()
        else:
            super().pstep(op,args)

    def condition(self, bit):
        if bit in self.cr_bits:
            return self.cr_bits[bit]
        a,b = self.compare[bit//4]
        return (lambda: a < b, lambda: a > b, lambda: equal_branch(a,b))[bit%4]()

    def branch(self, op, args):
        if self.power:
            return super().branch(op,args)
        require(op in ('je','jne') or self.ordered_flags, 'uses stale i686 absorb ordering flags')
        a,b = (v % 2**32 for v in self.compare[0])
        tests = {'ja': lambda: a > b, 'jae': lambda: a >= b, 'jb': lambda: a < b,
                 'jbe': lambda: a <= b, 'je': lambda: equal_branch(a,b),
                 'jne': lambda: not equal_branch(a,b)}
        return tests[op]()

    def word_loop_registers(self, used, remaining, cursor):
        if not self.power:
            return {'sp': Pointer('stack',-28), 'bp': Pointer('input'), 'bx': self.length,
                    'dx': used, 'cx': cursor, 'si': remaining}
        whole = remaining.div_word() if isinstance(remaining,Affine) else remaining//8
        return {**{r:v for r,v in self.saved.items() if int(r) not in range(22,31)},
                '1': Pointer('stack',-192), '28': Pointer('input'), '29': self.length,
                '27': used, '25': remaining, '24': Pointer('input',used-8),
                '23': whole+1, '22': 4, '30': Pointer('Sponge'), '4': cursor}

    def loop_entry(self, used, remaining, cursor):
        require(all(self.regs.get(r) == value
                    for r,value in self.word_loop_registers(used,remaining,cursor).items())
                and self.cursor == cursor
                and all(self.compare.get(field) == value for field,value in self.saved_cr.items()),
                'fails to establish the native absorb word-loop invariant')

    def active_frame(self):
        stack = {at:item for at,item in self.stack.items() if at >= self.regs[self.sp].offset}
        octets = {at:item for at,item in self.byte_stack.items() if at >= self.regs[self.sp].offset}
        if not self.power:
            stack.pop(12)
        return stack,octets


def run_fragment(replay, obj, body, start, entry):
    pc = start
    for _ in range(640):
        pc = step_body(replay,obj,body,pc)
        if pc is None or pc == entry:
            return pc
    raise ValueError('native absorb fragment does not reach a word-loop entry or return')


def check_induction(obj, body):
    power = obj.order == 'big'
    entry = 0xfc if power else 0x192
    max_extent = (1 << (8*obj.pointer-1))-1
    frame = None
    for position in range(RATE):
        prefix = (-position)%8
        for length in range(prefix+8):
            short = SymbolicAbsorb(obj,position,length)
            require(run_fragment(short,obj,body,0,entry) is None, 'enters the word loop without eight input bytes')
        for tail in range(8):
            base = prefix+8+tail
            length = Affine(max_extent-base,0,8,base)
            replay = SymbolicAbsorb(obj,position,length)
            require(run_fragment(replay,obj,body,0,entry) == entry, 'does not enter the long absorb word loop')
            cursor = (position+prefix)%RATE
            replay.loop_entry(prefix,length-prefix,cursor)
            replay.check_chunk(prefix,cursor)
            require(replay.blocks == (position+prefix)//RATE, 'permutes at the wrong prefix boundary')
            active = replay.active_frame()
            if frame is None:
                frame = active
            require(active == frame, 'has a different frame at the absorb word-loop entry')

    for position in range(0,RATE,8):
        for tail in range(8):
            for more in (False,True):
                base = (16 if more else 8)+tail
                bound = max_extent-base
                used = Affine(bound,1,0,0)
                remaining = Affine(bound,0,8,base) if more else base
                length = used+remaining
                replay = SymbolicAbsorb(obj,position,length,used)
                replay.stack,replay.byte_stack = (bank.copy() for bank in frame)
                if power:
                    replay.link = Pointer('loop link')
                else:
                    replay.stack[12] = (4,length)
                replay.regs = replay.word_loop_registers(used,remaining,position)
                stop = run_fragment(replay,obj,body,entry,entry)
                require((stop == entry) == more, 'takes a different absorb word-loop continuation')
                if more:
                    cursor = (position+8)%RATE
                    replay.loop_entry(used+8,remaining-8,cursor)
                    replay.check_chunk(used+8,cursor)
                    require(replay.active_frame() == frame, 'changes the absorb word-loop frame')
                require(replay.blocks == (position+(8 if more else base))//RATE,
                        'permutes at the wrong absorb word boundary')


def check(objdump,path,obj,instruction_ends):
    body = SPONGE['sponge_body'](objdump,path,obj,instruction_ends,'6Sponge6absorb')
    check_induction(obj,body)
