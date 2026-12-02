"""Replay the native uncontended Once path, including both Linux atomic lowerings."""

import re
import subprocess


FLAG, CLOSURE, VTABLE, CALLBACK, FEATURE = range(0x1000, 0x6000, 0x1000)
STACK = 0x10000
CAS, SWAP = '__aarch64_cas4_acq', '__aarch64_swp4_rel'


def decode(objdump, obj, symbol, bounds=None):
    selection = [f'--disassemble-symbols={symbol}'] if bounds is None else [
        '-d',f'--start-address={bounds[0]}',f'--stop-address={bounds[1]}']
    text = subprocess.check_output([objdump, *selection, '--no-symbolize-operands',
                                    '--no-show-raw-insn', '--reloc', obj], text=True)
    code = {}
    for addr, op, operands in re.findall(r'(?m)^\s*([0-9a-f]+):[ \t]+([a-z][a-z.\d]*)([^\n]*)$', text):
        source = re.split(r'\s*(?:<|//|;)', operands, 1)[0].strip()
        args = re.split(r',\s*(?![^\[]*\])', source) if source else []
        code[int(addr, 16)] = op, args
    relocations = {int(addr, 16): (kind, name) for addr, kind, name in re.findall(
        r'(?m)^\s*([0-9a-f]+):[ \t]+(R_AARCH64_\w+)\s+(\w+)$', text)}
    if not code:
        raise ValueError(f'cannot disassemble {symbol} in {obj.name}')
    return code, relocations


def check_pool_readback(objdump, obj, path):
    functions = re.findall(r'(?m)^define [^\n@]*@([\w.]+)\([^\n]*\{\n([\s\S]*?)^}', path.read_text())
    worker, = [name for name, body in functions if '4pool14ensure_workers' in name
               and re.search(r'atomicrmw sub ptr [^\n]*i64 2 seq_cst', body)]
    guard, = [name for name, body in functions if '9PoolGuard' in name and '4Drop4drop' in name
              and 'load atomic i64' in body]
    worker_code, _ = decode(objdump, obj, '_' + worker)
    guard_code, _ = decode(objdump, obj, '_' + guard)
    retire, = [pc for pc, (op, _) in worker_code.items() if op == 'ldaddal']
    writes = [(pc, op, args) for pc, (op, args) in worker_code.items()
              if args and args[0] in ('x26', 'w26') and op not in ('stp', 'ldaddal', 'ldp')]
    if (len(writes) != 1 or writes[0][0] >= retire or writes[0][1:] != ('mov', ['x26', '#-0x2'])
            or worker_code[retire-4] != ('add', ['x8', 'x20', '#0x50'])
            or worker_code[retire] != ('ldaddal', ['x26', 'x8', '[x8]'])):
        raise ValueError('Apple Arm pool retirement operand or counter address changed')
    loads = [pc for pc, (_, args) in guard_code.items() if '[x20, #0x50]' in args]
    locked, = [pc for pc, insn in guard_code.items() if insn == ('ldar', ['x8', '[x8]'])]
    if (not loads or guard_code[min(loads)-4] != ('ldr', ['x20', '[x0]'])
            or any(guard_code[pc] != ('ldapur', ['x8', '[x20, #0x50]']) for pc in loads)
            or guard_code[locked-4] != ('add', ['x8', 'x20', '#0x50'])
            or guard_code[locked+4] != ('cmp', ['x8', '#0x1'])):
        raise ValueError('Apple Arm pool guard acquire instruction or counter address changed')


def linux_helpers(sysroot, host, folder, symbols=(CAS, SWAP)):
    rustlib = sysroot / 'lib/rustlib'
    binaries = rustlib / host / 'bin'
    archive, = (rustlib / 'aarch64-unknown-linux-gnu/lib').glob('libcompiler_builtins-*.rlib')
    members = subprocess.check_output([binaries / 'llvm-ar', 't', archive], text=True).splitlines()
    helpers = {}
    for symbol in symbols:
        member, = [m for m in members if m.endswith('-lse_' + symbol.removeprefix('__aarch64_') + '.o')]
        obj = folder / member
        obj.write_bytes(subprocess.check_output([binaries / 'llvm-ar', 'p', archive, member]))
        helpers[symbol] = decode(binaries / 'llvm-objdump', obj, symbol)
    return helpers


class Machine:
    def __init__(self, apple, lse, failures):
        self.apple = apple
        self.lse = lse
        self.failures = failures
        self.stack = {}
        self.registers = {f'x{i}': f'incoming-x{i}' for i in range(31)}
        self.registers.update(x0=FLAG, x1=1, x2=CLOSURE, x3=VTABLE, sp=STACK)
        self.saved = {name: self.registers[name] for name in ('sp', *(f'x{i}' for i in range(19,31)))}
        self.flags = None
        self.state = 3
        self.reservation = None
        self.events = []
        self.exclusive_attempts = {CAS: [], SWAP: []}

    def read(self, operand):
        if operand.startswith('#') or operand.startswith('0x'):
            return int(operand.lstrip('#'), 0)
        if operand in ('xzr', 'wzr'):
            return 0
        if operand.startswith('w'):
            return self.registers['x' + operand[1:]] & 0xffffffff
        return self.registers[operand]

    def write(self, register, value):
        if register not in ('xzr', 'wzr'):
            if register.startswith('w'):
                self.registers['x' + register[1:]] = value & 0xffffffff
            else:
                bits = 128 if register.startswith('q') else 64
                self.registers[register] = value % (1<<bits) if isinstance(value, int) else value

    def address(self, operand):
        match = re.fullmatch(r'\[(x\d+|sp)(?:, (#-?0x[0-9a-f]+))?\]', operand)
        if not match:
            raise ValueError(f'unsupported AArch64 address {operand}')
        return self.read(match[1]) + (self.read(match[2]) if match[2] else 0)

    def load(self, address, size):
        if address == VTABLE+32 and size == 8:
            return CALLBACK
        if address == FEATURE and size == 1:
            return self.lse
        if self.read('sp') <= address <= STACK-size and address % size == 0:
            data = [self.stack[address+i] for i in range(size)]
            if size == 8 and isinstance(data[0], str) and all(byte == data[0] for byte in data):
                return data[0]
            return int.from_bytes(bytes(data), 'little')
        raise ValueError('AArch64 ordinary load escaped the expected live fields')

    def store(self, address, size, value):
        if not self.read('sp') <= address <= STACK-size or address % size:
            raise ValueError('AArch64 ordinary store escaped the stack')
        if isinstance(value, str):
            if size != 8:
                raise ValueError('native projection used part of an unconstrained incoming register')
            data = [value]*size
        else:
            data = (value % (1 << (size*8))).to_bytes(size, 'little')
        self.stack.update((address+i, byte) for i, byte in enumerate(data))

    def atomic(self, address, size, after, kind):
        expected = {'claim': (3, 1), 'release': (1, 0)}[kind]
        if address != FLAG or size != (8 if self.apple else 4) or (self.state, after) != expected:
            raise ValueError(f'bad AArch64 {kind} state or pointer')
        before = self.state
        self.state = after
        self.events.append((kind, after))
        return before

    def run(self, native, helpers, function='once', intercept=None):
        code, relocations = native
        pc = min(code)
        read, write, address = self.read, self.write, self.address
        for _ in range(180):
            op, args = code[pc]
            destination = pc+4
            intercepted = intercept(pc,destination,op,args) if intercept is not None else False
            if intercepted == 'return':
                return
            if intercepted:
                pc = destination
                continue
            size = 16 if args and args[0].startswith('q') else 4 if args and args[0].startswith('w') else 8
            if op == 'ret':
                if args:
                    raise ValueError('unexpected AArch64 return register')
                return
            if op == 'mov':
                write(args[0], read(args[1]))
            elif op in ('add','sub','and','ands','orr'):
                a,b = map(read,args[1:])
                result = {'add': a+b, 'sub': a-b, 'and': a&b, 'ands': a&b, 'orr': a|b}[op]
                write(args[0],result)
                if op == 'ands':
                    self.flags = read(args[0]) == 0, False
            elif op == 'cmp':
                a,b = map(read,args)
                self.flags = a==b, a<b
            elif op == 'cset' and args[1] == 'eq':
                write(args[0], self.flags[0])
            elif op in ('ldr','ldrb','ldur','str','strb','stur','stp','ldp'):
                if op in ('stp','ldp'):
                    offset = args[2]
                    at = address(offset.removesuffix('!'))
                    if offset.endswith('!'):
                        if not offset.startswith('[sp, '):
                            raise ValueError('AArch64 pair writeback uses an unexpected register')
                        write('sp',at)
                    if op == 'stp':
                        self.store(at,size,read(args[0]))
                        self.store(at+size,size,read(args[1]))
                    else:
                        write(args[0],self.load(at,size))
                        write(args[1],self.load(at+size,size))
                    if len(args)==4:
                        if offset!='[sp]' or op!='ldp':
                            raise ValueError('AArch64 pair uses an unsupported post-index')
                        write('sp',at+read(args[3]))
                elif op in ('ldr','ldrb','ldur'):
                    write(args[0],self.load(address(args[1]),1 if op=='ldrb' else size))
                else:
                    self.store(address(args[1]),1 if op=='strb' else size,read(args[0]))
            elif op in ('ldar','ldapr'):
                if address(args[1]) != FLAG or size != (8 if self.apple else 4):
                    raise ValueError('AArch64 acquire load read the wrong flag')
                write(args[0],self.state)
                self.events.append(('load',self.state))
            elif op == 'casa':
                if read(args[0]) != self.state:
                    raise ValueError('unexpected failed AArch64 CAS on an uncontended cell')
                write(args[0],self.atomic(address(args[2]),size,read(args[1]),'claim'))
            elif op == ('swpal' if self.apple else 'swpl'):
                write(args[1],self.atomic(address(args[2]),size,read(args[0]),'release'))
            elif op == 'adrp' and (function in (CAS,SWAP)
                    and relocations.get(pc) == ('R_AARCH64_ADR_PREL_PG_HI21','__aarch64_have_lse_atomics')
                    and relocations.get(pc+4) == ('R_AARCH64_LDST8_ABS_LO12_NC','__aarch64_have_lse_atomics')):
                write(args[0],FEATURE)
            elif op == {'once': '', CAS: 'ldaxr', SWAP: 'ldxr'}[function]:
                if address(args[1]) != FLAG or size != 4:
                    raise ValueError('AArch64 exclusive load uses a different flag')
                self.reservation = FLAG,self.state
                write(args[0],self.state)
            elif op == {'once': '', CAS: 'stxr', SWAP: 'stlxr'}[function]:
                if self.reservation != (address(args[2]),self.state) or not args[1].startswith('w'):
                    raise ValueError('AArch64 exclusive store does not match its load')
                tries = self.exclusive_attempts[function]
                tries.append((pc,dict(self.registers),dict(self.stack),self.flags,self.reservation))
                self.reservation = None
                if len(tries) <= self.failures:
                    write(args[0],1)
                else:
                    self.atomic(address(args[2]),4,read(args[1]),'claim' if function == CAS else 'release')
                    write(args[0],0)
            elif op == 'bl' and function == 'once':
                kind, helper = relocations[pc]
                if kind != 'R_AARCH64_CALL26' or helper not in (CAS, SWAP) or read('sp') % 16:
                    raise ValueError('unexpected native call on the uncontended path')
                write('x30',destination)
                self.run(helpers[helper],{},helper)
                if read('x30') != destination:
                    raise ValueError('compiler helper did not return to its call site')
            elif op == 'blr' and function == 'once':
                if (read(args[0]),read('x0'),self.state) != (CALLBACK,CLOSURE,1) or read('sp') % 16:
                    raise ValueError('native Once called the wrong callback or did not claim its cell')
                state = read('x1')
                width = 8 if self.apple else 4
                if self.load(state,width) != 0 or self.load(state+width,1) != 0:
                    raise ValueError('native Once callback received the wrong initial state')
                self.events.append(('copy',1))
                # Discard caller-saved integer registers and condition flags.
                for i in range(19):
                    del self.registers[f'x{i}']
                write('x30',destination)
                self.flags = None
            elif op in ('b','b.eq','b.ne','b.lo','b.hs','cbz','cbnz','tbz','tbnz'):
                if op == 'b':
                    take = True
                elif op.startswith('b.'):
                    equal,lower = self.flags
                    take = {'b.eq': equal, 'b.ne': not equal, 'b.lo': lower, 'b.hs': not lower}[op]
                else:
                    value = read(args[0])
                    if not isinstance(value,int):
                        raise ValueError('AArch64 branch depends on an unspecified register')
                    nonzero = bool(value & (1 << read(args[1]))) if op.startswith('tb') else bool(value)
                    take = nonzero == op.endswith('nz')
                if take:
                    destination = read(args[-1])
            else:
                raise ValueError(f'unsupported AArch64 {function} instruction at {pc:#x}: {op} {args}')
            pc = destination
        raise ValueError('AArch64 Once did not return within the replay bound')


def check(sysroot, host, target, symbol, obj, folder):
    objdump = sysroot / 'lib/rustlib' / host / 'bin/llvm-objdump'
    apple = target.endswith('apple-darwin')
    native = decode(objdump,obj,('_' if apple else '')+symbol)
    helpers = {} if apple else linux_helpers(sysroot,host,folder)
    for lse,failures in ([(1,0)] if apple else [(1,0),(0,0),(0,2)]):
        machine = Machine(apple,lse,failures)
        machine.run(native,helpers)
        if (machine.events != [('load',3),('claim',1),('copy',1),('release',0)]
                or machine.state != 0 or any(machine.read(r) != value for r,value in machine.saved.items())):
            raise ValueError('AArch64 Once native path did not publish and return as specified')
        if failures:
            for attempts in machine.exclusive_attempts.values():
                if len(attempts) != 3 or attempts[1] != attempts[2]:
                    raise ValueError('AArch64 lost reservation does not repeat the same helper state')
