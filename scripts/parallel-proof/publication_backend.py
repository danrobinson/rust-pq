"""Replay the uncontended OnceLock setter in the shipped standard-library LLVM bitcode."""

import re
import subprocess
from dataclasses import dataclass


REG = r'%[\w.]+'
OPERAND = rf'(?:{REG}|-?\d+|null|true|false)'


def extract(sysroot, host, target, work):
    rustlib = sysroot / 'lib/rustlib'
    binaries = rustlib / host / 'bin'
    archive, = (rustlib / target / 'lib').glob('libstd-*.rlib')
    member, = [name for name in subprocess.check_output(
        [binaries / 'llvm-ar', 't', archive], text=True).splitlines() if name.endswith('.rcgu.o')]
    obj, bitcode, ir = (work / f'{target}.{ext}' for ext in ('o', 'bc', 'll'))
    section = '__LLVM,__bitcode' if target.endswith('apple-darwin') else '.llvmbc'
    obj.write_bytes(subprocess.check_output([binaries / 'llvm-ar', 'p', archive, member]))
    subprocess.run([binaries / 'llvm-objcopy', '--dump-section', f'{section}={bitcode}', obj], check=True)
    subprocess.run([binaries / 'llvm-dis', bitcode, '-o', ir], check=True)
    return ir


@dataclass(frozen=True)
class Address:
    base: str
    offset: int = 0


class Replay:
    def __init__(self, ir, target, symbol):
        triple = {'aarch64-apple-darwin': 'arm64-apple-macosx11.0.0',
                  'x86_64-apple-darwin': 'x86_64-apple-macosx10.12.0'}.get(target, target)
        if f'target triple = "{triple}"' not in ir:
            raise ValueError('Once backend bitcode target does not match the cached signer')
        function = re.search(rf'(?m)^define void @{re.escape(symbol)}\(([^\n]+)\{{\n([\s\S]*?)^}}', ir)
        if not function:
            raise ValueError(f'{target}: called Once backend missing from the shipped libstd bitcode')
        signature, body = function.groups()
        arguments = re.findall(rf'({REG})(?:,|\))', signature)
        self.queue = target.endswith('apple-darwin')
        self.alignment = 8 if self.queue else 4
        abi = (f'ptr noundef nonnull align {self.alignment} %0, '
               'i1 noundef zeroext %1, ptr noundef nonnull %2, ptr ')
        if arguments != ['%0', '%1', '%2', '%3', '%4'] or not signature.startswith(abi):
            raise ValueError('unexpected Once backend ABI')
        # Unnamed entry block follows five unnamed arguments in this LLVM ABI.
        parts = re.split(r'(?m)^(\d+):[^\n]*\n', '5:\n' + body)
        self.blocks = dict(zip(parts[1::2], parts[2::2]))
        self.pointer = 4 if target.startswith('i686-') else 8
        self.kind = 'ptr' if self.queue else 'i32'
        self.flag = Address('flag')
        self.closure = Address('closure')
        self.vtable = Address('vtable')
        self.fn_mut = Address('fn_mut')
        self.registers = {'%0': self.flag, '%1': 1, '%2': self.closure, '%3': self.vtable}
        self.allocations = {}
        self.live = set()
        self.stack = {}
        self.state = 3
        self.events = []
        self.attempts = []

    def value(self, token):
        if token.startswith('%'):
            return self.registers[token]
        return {'true': 1, 'false': 0, 'null': 0}[token] if token in ('true', 'false', 'null') else int(token)

    def address(self, token):
        address = self.value(token)
        if not isinstance(address, Address):
            raise ValueError('expected a live allocation in the Once backend')
        return address

    def stack_field(self, address, kind, align):
        if address.base not in self.live:
            raise ValueError('Once stack access lies outside the field lifetime')
        size, minimum = self.allocations[address.base]
        field = self.size_of(kind)
        if not 0 <= address.offset <= size - field or address.offset % align or minimum % align:
            raise ValueError('misaligned or out-of-bounds Once stack access')
        return address, kind, align

    def size_of(self, kind):
        return self.pointer if kind == 'ptr' else int(kind[1:]) // 8

    def evaluate(self, rhs, previous, failures):
        val = self.value
        if match := re.fullmatch(r'alloca \[(\d+) x i8\], align (\d+)', rhs):
            self.allocations[self.destination] = int(match[1]), int(match[2])
            return Address(self.destination)
        if match := re.fullmatch(rf'phi .+? (\[ .+)', rhs):
            predecessors = {label: incoming for incoming, label in re.findall(rf'\[ ({OPERAND}), %(\d+) \]', match[1])}
            return val(predecessors[previous])
        if match := re.fullmatch(rf'getelementptr (inbounds nuw )?i8, ptr ({REG}), i(?:32|64) (-?\d+)', rhs):
            base, offset = val(match[2]), int(match[3])
            if isinstance(base, Address):
                result = Address(base.base, base.offset + offset)
                size = 5*self.pointer if base == self.vtable else self.allocations[base.base][0]
                if match[1] and not (0 <= base.offset <= result.offset <= size):
                    raise ValueError('Once inbounds GEP leaves its allocation')
                return result
            if match[1]:
                raise ValueError('Once inbounds GEP uses a tagged state word')
            return base + offset
        if match := re.fullmatch(rf'(?:tail )?call align 4 ptr @llvm\.ptrmask\.p0\.i64\(ptr (?:nonnull )?({REG}), i64 -4\)', rhs):
            return val(match[1]) & ~3
        if match := re.fullmatch(rf'ptrtoint ptr ({REG}) to i64', rhs):
            return int(val(match[1]))
        if match := re.fullmatch(rf'zext i1 ({REG}) to i8', rhs):
            return val(match[1])
        if match := re.fullmatch(rf'(and|or disjoint|icmp eq) i\d+ ({OPERAND}), ({OPERAND})', rhs):
            a, b = val(match[2]), val(match[3])
            if match[1] == 'icmp eq':
                return int(a == b)
            if match[1] == 'and':
                return a & b
            if a & b:
                raise ValueError('Once disjoint OR evaluated to poison')
            return a | b
        if match := re.fullmatch(rf'icmp eq ptr ({OPERAND}), ({OPERAND})', rhs):
            return int(val(match[1]) == val(match[2]))
        if match := re.fullmatch(rf'load atomic (ptr|i32), ptr ({REG}) acquire, align (4|8)', rhs):
            if (match[1], self.address(match[2]), int(match[3])) != (self.kind, self.flag, self.alignment):
                raise ValueError('Once acquire does not load the expected flag')
            self.events.append(('load', self.state))
            return self.state
        if match := re.fullmatch(rf'load (ptr|i32), ptr ({REG}), align (4|8)', rhs):
            address = self.address(match[2])
            if (match[1], address, int(match[3])) == ('ptr', Address('vtable', 4*self.pointer), self.pointer):
                return self.fn_mut
            return self.stack[self.stack_field(address, match[1], int(match[3]))]
        if match := re.fullmatch(rf'cmpxchg weak ptr ({REG}), (ptr|i32) ({REG}), (?:ptr|i32) ({REG}) acquire acquire, align (4|8)', rhs):
            if self.address(match[1]) != self.flag or match[2] != self.kind or int(match[5]) != self.alignment:
                raise ValueError('Once claim does not target the expected flag')
            before, after = val(match[3]), val(match[4])
            if (before, after, self.state) != (3, 1, 3):
                raise ValueError('uncontended Once claim does not change INCOMPLETE to RUNNING')
            self.attempts.append((self.destination, dict(self.registers), dict(self.allocations),
                                  dict(self.stack), frozenset(self.live), self.state))
            success = len(self.attempts) > failures
            self.events.append(('claim', success))
            if success:
                self.state = after
            return before, int(success)
        if match := re.fullmatch(rf'extractvalue \{{ (?:ptr|i32), i1 \}} ({REG}), ([01])', rhs):
            return val(match[1])[int(match[2])]
        if match := re.fullmatch(rf'atomicrmw xchg ptr ({REG}), (ptr|i32) ({REG}) (release|acq_rel), align (4|8)', rhs):
            shape = (self.address(match[1]), match[2], match[4], match[5])
            expected = (self.flag, self.kind, 'acq_rel', '8') if self.queue else (self.flag, self.kind, 'release', '4')
            if shape != expected or val(match[3]) != 0 or self.state != 1:
                raise ValueError('Once completion must publish COMPLETE over RUNNING with release ordering')
            self.events.append(('release', 0))
            self.state = 0
            return 1
        raise ValueError(f'unrecognized Once SSA instruction: {rhs}')

    def run(self, failures):
        current, previous = '5', None
        for _ in range(40):
            raw = self.blocks[current]
            # Keep terminators and strip debug, alias and profile attachments.
            code = re.sub(r', ![^\n]*', '', raw)
            code = re.sub(r'(?ms)^([ \t]*switch [^\n]+\[)\n(.*?)[ \t]*\]',
                          lambda m: m[1] + ' '.join(m[2].split()) + ']', code)
            if len(re.findall(rf'(?m)^[ \t]*{REG} = phi ', code)) > 1:
                raise ValueError('Once replay requires at most one phi per visited block')
            lines = iter(line.strip() for line in code.splitlines() if line.strip())
            for instruction in lines:
                if match := re.fullmatch(rf'({REG}) = (.+)', instruction):
                    self.destination = match[1]
                    self.registers[match[1]] = self.evaluate(match[2], previous, failures)
                elif match := re.fullmatch(rf'store (ptr|i8|i32|i64) ({OPERAND}|inttoptr \(i64 2 to ptr\)), ptr ({REG}), align (4|8)', instruction):
                    address = self.address(match[3])
                    value = 2 if match[2].startswith('inttoptr') else self.value(match[2])
                    field = self.stack_field(address, match[1], int(match[4]))
                    for stored in self.stack:
                        pos, kind, _ = stored
                        if (stored != field and address.base == pos.base
                                and address.offset < pos.offset + self.size_of(kind)
                                and pos.offset < address.offset + self.size_of(match[1])):
                            raise ValueError('overlapping Once stack fields in the projection')
                    self.stack[field] = value
                elif match := re.fullmatch(rf'call void @llvm\.lifetime\.(start|end)\.p0\(ptr nonnull ({REG})\)', instruction):
                    address = self.address(match[2])
                    if address.offset != 0 or address.base not in self.allocations:
                        raise ValueError('Once lifetime marker does not refer to a stack allocation')
                    if match[1] == 'start':
                        if address.base in self.live:
                            raise ValueError('Once stack allocation is already live')
                        self.live.add(address.base)
                    else:
                        self.live.remove(address.base)
                        self.stack = {field: value for field, value in self.stack.items() if field[0].base != address.base}
                elif match := re.fullmatch(rf'br i1 ({OPERAND}), label %(\d+), label %(\d+)', instruction):
                    nxt = match[2] if self.value(match[1]) else match[3]
                    break
                elif match := re.fullmatch(r'br label %(\d+)', instruction):
                    nxt = match[1]
                    break
                elif match := re.fullmatch(rf'switch i(?:32|64) ({REG}), label %(\d+) \[(.*)\]', instruction):
                    cases = dict(re.findall(r'i(?:32|64) (\d+), label %(\d+)', match[3]))
                    nxt = cases.get(str(self.value(match[1])), match[2])
                    break
                elif match := re.fullmatch(rf'invoke void ({REG})\(ptr noundef nonnull ({REG}), ptr noundef nonnull align (4|8) ({REG})\)', instruction):
                    address = self.address(match[4])
                    align = self.alignment
                    if (self.address(match[1]), self.address(match[2]), int(match[3]), self.state) != (
                            self.fn_mut, self.closure, align, 1):
                        raise ValueError('Once did not invoke the supplied FnMut while RUNNING')
                    state = self.stack_field(address, self.kind, align)
                    poison = self.stack_field(Address(address.base, align), 'i8', align)
                    if self.stack[state] != 0 or self.stack[poison] != 0:
                        raise ValueError('Once callback does not receive a normal non-poisoned state')
                    # The previously checked monomorphized setter updates the
                    # supplied payload and leaves this OnceState untouched.
                    self.events.append(('copy', 1))
                    nxt = re.fullmatch(r'to label %(\d+) unwind label %\d+', next(lines))[1]
                    break
                elif instruction == 'ret void':
                    self.events.append(('return', self.state))
                    return
                else:
                    raise ValueError(f'unrecognized Once instruction: {instruction}')
            else:
                raise ValueError('Once block did not end in a supported terminator')
            if next(lines, None) is not None:
                raise ValueError('an instruction follows the Once terminator')
            previous, current = current, nxt
        raise ValueError('Once normal replay exceeded the path bound')


def check(ir, target, symbol):
    replay = Replay(ir, target, symbol)
    replay.run(2)
    if replay.events != [('load', 3), ('claim', False), ('claim', False),
                         ('claim', True), ('copy', 1), ('release', 0), ('return', 0)]:
        raise ValueError('Once publication events do not refine the uncontended setter')
    # The first failed attempt visits new SSA definitions. At subsequent
    # attempts the entire projected state repeats, so the same failure path
    # accounts for arbitrarily many spurious CAS failures.
    if len(replay.attempts) != 3 or replay.attempts[1] != replay.attempts[2]:
        raise ValueError('Once CAS retry did not repeat the same projected state')
    first = Replay(ir, target, symbol)
    first.run(0)
    if first.events != [('load', 3), ('claim', True), ('copy', 1), ('release', 0), ('return', 0)]:
        raise ValueError('Once first-attempt success does not refine the uncontended setter')
