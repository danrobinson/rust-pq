"""Replay the recursive scalar FORS node bodies and their Sponge consumers."""

from dataclasses import dataclass
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
RUNTIME = runpy.run_path(str(HERE / 'publication_scalar_xmss.py'))
Machine, Pointer, require = (RUNTIME[name] for name in ('Machine', 'Pointer', 'require'))
RETURN = Pointer('return address')
OUTPUT = Pointer('node result')
SECRET = Pointer('secret seed')
SEED = Pointer('public seed')
ADDRESS = Pointer('FORS address')
GOT = Pointer('GOT')


@dataclass(frozen=True)
class Index:
    scale: int = 1
    addend: int = 0

    def __add__(self, amount):
        if isinstance(amount, Index):
            return Index(self.scale+amount.scale, self.addend+amount.addend)
        return Index(self.scale, self.addend+amount)

    __radd__ = __add__

    def __mul__(self, factor):
        return Index(self.scale*factor, self.addend*factor)

    __rmul__ = __mul__

    def octets(self, order):
        result = tuple((self, i) for i in range(4))
        return result if order == 'little' else result[::-1]


def disjoint(left, size, right, width):
    return (left.region != right.region or left.offset+size <= right.offset
            or right.offset+width <= left.offset)


class Node(Machine):
    algorithm = 'FORS'
    instruction_budget = 512

    def __init__(self, obj, width, height):
        super().__init__(obj, width, {('1' if obj.order == 'big' else 'sp'): 0})
        self.order, self.word = obj.order, obj.pointer
        self.frame = dict(zip((16, 24, 32), (624, 656, 672) if self.power else (396, 412, 444)))[width]
        self.height = height
        self.index = Index()
        self.inputs = {p.region: tuple((p.region, i) for i in range(length))
                       for p, length in ((SECRET,width), (SEED,width),
                                         (ADDRESS,32 if self.power else 28))}
        self.result = [None]*width
        self.children = []
        self.messages = []
        self.spongebufs = {}
        self.link = RETURN
        self.saved = {r: Pointer('saved '+r) for r in (('2', *(str(i) for i in range(13,32)))
                      if self.power else ('bp','bx','di','si'))}
        if self.power:
            self.saved['v31'] = tuple(('saved v31', i) for i in range(16))
        self.regs.update(self.saved)
        self.saved_cr = {i: (Pointer('preserved condition '+str(i)),0) for i in (2,3,4)} if self.power else {}
        self.compare.update(self.saved_cr)
        if self.power:
            self.regs.update(zip(map(str, range(3,9)), (OUTPUT, SECRET, self.index, height, SEED, ADDRESS)))
        else:
            self.regs.update({'cx': OUTPUT, 'dx': SECRET})
            self.stack.update({4*i: (4, value) for i, value in
                               enumerate((RETURN, self.index, height, SEED, ADDRESS))})

    def read(self, address, size):
        if isinstance(address, Pointer) and address.region == 'stack':
            require(address.offset >= self.regs[self.sp].offset, 'reads below the FORS frame')
        return super().read(address, size)

    def read_input(self, address, size, word):
        region, at = address.region, address.offset
        require(region in self.inputs and 0 <= at <= at+size <= len(self.inputs[region]),
                'reads outside the FORS node inputs')
        return self.inputs[region][at:at+size]

    def bytes_at(self, pointer, size):
        require(isinstance(pointer, Pointer) and isinstance(size, int) and size > 0,
                'uses an invalid FORS call slice')
        if pointer.region != 'stack':
            return self.read_input(pointer, size, self.word)
        at = pointer.offset
        require(self.regs[self.sp].offset <= at and at+size <= 0,
                'reads an invalid FORS call slice')
        result = tuple(self.byte_stack.get(at+i) for i in range(size))
        require(None not in result, f'reads uninitialized {self.algorithm} call bytes')
        return result

    def store(self, address, size, value):
        require(isinstance(address, Pointer), 'uses an unresolved FORS node store')
        if address.region == 'node result':
            at = address.offset
            require(0 <= at <= at+size <= self.width and isinstance(value, tuple) and len(value) == size,
                    'writes outside the FORS node result')
            self.result[at:at+size] = value
        elif self.power and address == Pointer('stack', 16) and size == 8:
            require(value == RETURN, 'writes a different FORS saved link')
            self.stack[16] = (size, value)
        else:
            super().store(address, size, value)
            if isinstance(value, Index):
                self.byte_stack.update(enumerate(value.octets(self.order), address.offset))

    def xread(self, operand, size):
        if len(operand) == 3 and operand[0] == '%' and operand[2] in 'lh':
            value = self.regs.get(operand[1]+'x')
            if isinstance(value, Index):
                at = int(operand[2] == 'h')
                return value.octets(self.order)[at:at+size]
        return super().xread(operand, size)

    def xstep(self, op, args):
        if op == 'popl':
            self.regs[args[0][2:]] = self.read(self.regs['sp'], 4)
            self.regs['sp'] += 4
        elif op == 'shrl' and isinstance(self.xread(args[1], 4), Index):
            value = self.xread(args[1], 4).octets(self.order)
            self.regs[args[1][2:]] = self.shift_octets(value, self.xread(args[0], 4) & 31, 4)
            self.compare.clear()
        else:
            super().xstep(op, args)

    def pstep(self, op, args):
        if op == 'mflr':
            self.regs[args[0]] = self.link
        elif op == 'mtlr':
            self.link = self.regs[args[0]]
        elif op == 'stdu':
            require(args[0] == '1' and self.regs['1'] == Pointer('stack'),
                    'moves a different FORS backchain')
            address = self.paddr(args[1])
            require(address.offset < 0 and address.offset % 16 == 0,
                    'uses a misaligned FORS stack frame')
            stack = self.regs['1']
            self.regs['1'] = address
            self.store(address, 8, stack)
        elif op == 'slwi':
            dest, source, shift = args
            require(shift == '1' and isinstance(self.regs[source], Index),
                    'uses a different FORS index doubling')
            self.regs[dest] = self.regs[source]*2
        elif op == 'clrldi' and isinstance(self.regs[args[1]], Index):
            require(args[2] == '32', 'narrows a different FORS child index')
            self.regs[args[0]] = self.regs[args[1]]
        elif op == 'srwi' and isinstance(self.regs[args[1]], Index):
            value = self.regs[args[1]].octets(self.order)
            self.regs[args[0]] = self.shift_octets(value, int(args[2]), 4)
        elif op == 'stb' and isinstance(self.regs[args[0]], Index):
            self.store(self.paddr(args[1]), 1, self.regs[args[0]].octets(self.order)[-1:])
        elif op == 'vxor':
            require(args[1] == args[2],
                    'uses a different FORS vector zeroing operation')
            self.regs['v'+args[0]] = (0,)*16
        else:
            super().pstep(op, args)

    def serialized(self, prf=False):
        raw = self.inputs[ADDRESS.region]
        def field(start, stop):
            value = raw[start:stop]
            return value if self.power else value[::-1]
        return (field(8,12)+(0,)*4+field(0,8)+((0,0,0,6) if prf else field(12,16))
                +field(16,20)+tuple((0 if prf else self.height).to_bytes(4, 'big'))
                +self.index.octets('big'))

    def local_buffer(self, pointer, size, outgoing):
        return (isinstance(pointer, Pointer) and pointer.region == 'stack'
                and self.regs[self.sp].offset+outgoing <= pointer.offset <= -size)

    def child(self):
        stack = self.regs[self.sp]
        if self.power:
            out, sk, i, z, seed, address = [self.regs.get(str(r)) for r in range(3,9)]
        else:
            out, sk = self.regs['cx'], self.regs['dx']
            i, z, seed, address = [self.read(stack+4*r, 4) for r in range(4)]
        self.child_result(out, (sk, i, z, seed, address), (ADDRESS,), 16)

    def child_result(self, out, arguments, address, outgoing):
        child = len(self.children)
        require(self.height > 0 and child < 2 and
                arguments == (SECRET, self.index*2+child, self.height-1, SEED, *address),
                f'calls a different recursive {self.algorithm} child')
        require(self.local_buffer(out, self.width, 112 if self.power else outgoing)
                and all(disjoint(out,self.width,prior,self.width) for prior in self.children),
                f'aliases recursive {self.algorithm} result buffers')
        self.children.append(out)
        self.store(out, self.width, tuple(('child', child, i) for i in range(self.width)))

    def image(self, payload):
        body = payload+(0,)*(200-len(payload))
        if self.power:
            body = tuple(value for i in range(0,200,8) for value in body[i:i+8][::-1])
        return body+tuple(len(payload).to_bytes(self.word, self.order))

    def call_args(self):
        if self.power:
            return [self.regs.get(str(r)) for r in (3,4,5)]
        return [self.read(self.regs['sp']+4*i, 4) for i in range(3)]

    def permits_absorb(self, size, payload):
        return 0 < size < 136-len(payload)

    def sponge(self, operation):
        ptr, target, size = self.call_args()
        image_size = 200+self.word
        outgoing = 112 if self.power else 12
        require(self.local_buffer(ptr, image_size, outgoing) and ptr.offset%self.word == 0,
                f'passes an invalid {self.algorithm} Sponge buffer')
        payload = self.spongebufs.get(ptr, ())
        require(self.bytes_at(ptr, image_size) == self.image(payload),
                f'changes the {self.algorithm} Sponge bytes or cursor')
        if operation == 'absorb':
            require(isinstance(size, int) and self.permits_absorb(size, payload)
                    and isinstance(target, Pointer) and disjoint(ptr,image_size,target,size),
                    f'leaves the checked {self.algorithm} absorb span')
            if target.region == 'stack':
                require(self.local_buffer(target,size,outgoing), f'passes a non-live {self.algorithm} absorb input')
            payload += self.bytes_at(target,size)
            self.spongebufs[ptr] = payload
            self.store(ptr, image_size, self.image(payload))
        else:
            require(ptr in self.spongebufs and size == self.width and self.local_buffer(target,size,outgoing)
                    and disjoint(ptr,image_size,target,size), f'passes an invalid {self.algorithm} squeeze destination')
            self.messages.append(payload)
            self.store(target, size, self.digest_of(payload))
            # Finish consumes the Sponge. Later uses must reinitialize it.
            self.store(ptr, image_size, tuple(('consumed Sponge', i) for i in range(image_size)))
            del self.spongebufs[ptr]

    def digest_of(self, data):
        return tuple(('SHAKE', data, i) for i in range(self.width))

    def call_depth(self, operation):
        return self.frame

    def relocated(self, obj, section, pc, end, op, args, refs):
        return False

    def invoke(self, operation, return_pc):
        sp = self.regs[self.sp]
        require(sp == Pointer('stack', -self.call_depth(operation)) and (sp.offset+(0 if self.power else 12))%16 == 0
                and self.regs.get('2' if self.power else 'bx') == (self.saved['2'] if self.power else GOT),
                f'loses the {self.algorithm} call frame or TOC/GOT')
        if operation == 'child':
            self.child()
        elif operation == 'wots':
            self.wots_leaf()
        elif operation == 'memset':
            ptr, byte, size = self.call_args()
            require(self.power and (byte,size) == (0,208) and self.local_buffer(ptr,size,112),
                    'uses a different FORS memset extent')
            self.store(ptr, size, byte)
        else:
            self.sponge(operation)
        self.clear_volatile()
        if self.power:
            self.link = Pointer('local return', return_pc)
            # The ABI allows nested calls to use the linkage and argument save area.
            lo, hi = sp.offset+8, sp.offset+112
            self.stack = {at: item for at, item in self.stack.items()
                          if at+item[0] <= lo or at >= hi}
            self.byte_stack = {at: byte for at, byte in self.byte_stack.items()
                               if not lo <= at < hi}
        else:
            self.stack = {at: item for at, item in self.stack.items() if at >= sp.offset}
            self.byte_stack = {at: byte for at, byte in self.byte_stack.items() if at >= sp.offset}
        if operation == 'memset':
            self.regs['3'] = ptr

    def check_frame(self):
        require(self.regs[self.sp] == Pointer('stack') and self.link == RETURN
                and (self.power or self.read(self.regs['sp'],4) == RETURN)
                and all(self.regs.get(r) == value for r,value in self.saved.items())
                and all(self.compare.get(i) == value for i,value in self.saved_cr.items()),
                f'does not restore the scalar {self.algorithm} frame')

    def returned(self):
        self.check_frame()
        seed = self.inputs[SEED.region]
        prefix = seed+self.serialized()
        if self.height == 0:
            secret = seed+self.serialized(prf=True)+self.inputs[SECRET.region]
            final = prefix+self.digest_of(secret)
            expected = [secret,final]
        else:
            final = prefix+tuple(('child',child,i) for child in range(2) for i in range(self.width))
            expected = [final]
        require(len(self.children) == (2 if self.height else 0) and self.messages == expected
                and self.result == list(self.digest_of(final)) and not self.spongebufs,
                'returns a different scalar FORS node or hash transcript')


def target_call(obj, section, pc, op, args, end, refs, self_symbol, calls):
    if obj.order == 'big':
        [(at, ref)] = refs
        require(op == 'bl' and at == pc and end == pc+4 and args == [hex(pc)]
                and obj.word(section,pc,4) == 0x48000001 and ref.kind == 'R_PPC64_REL24',
                'has a different PowerPC scalar SHAKE call encoding')
        if ref.symbol == 'memset':
            require(not ref.addend, 'changes the FORS memset entry')
            return 'memset'
        location = obj.symbols[ref.symbol]
        destination = location[0], location[1]+ref.addend
        if destination == obj.symbols[self_symbol]:
            return 'child'
    else:
        require(op == 'calll' and end == pc+5 and obj.word(section,pc,1) == 0xe8,
                'has a different i686 FORS call encoding')
        if not refs:
            require(args == ['0x0'] and obj.word(section,pc+1,4,signed=True) == -end,
                    'changes the i686 recursive FORS entry')
            return 'child'
        [(at, ref)] = refs
        destination = obj.symbols[ref.symbol]
        kind = 'R_386_PC32' if calls.get(destination) == 'wots' else 'R_386_PLT32'
        require(at == pc+1 and args == [hex(pc+1)] and not ref.addend and ref.kind == kind
                and obj.word(section,at,4,signed=True) == -4, 'has a different i686 scalar SHAKE call')
    require(destination in calls, 'calls outside the checked scalar SHAKE node primitives')
    return calls[destination]


def replay(machine, obj, section, code, ends, refs, symbol, calls):
    pc = 0
    for _ in range(machine.instruction_budget):
        op, args = code[pc]
        end = ends[pc]
        reloc = refs[pc]
        if op == ('blr' if machine.power else 'retl'):
            require(not args and not reloc, 'uses a different FORS return')
            machine.returned()
            return
        if not machine.power and op == 'calll' and args == [hex(end)]:
            require(not reloc and end == pc+5 and obj.word(section,pc,1) == 0xe8
                    and obj.word(section,pc+1,4) == 0, 'changes the FORS PIC thunk')
            machine.regs['sp'] += -4
            machine.store(machine.regs['sp'],4,Pointer('local return',end))
        elif not machine.power and op == 'addl' and reloc:
            [(at, ref)] = reloc
            saved = machine.regs.get(args[1][2:])
            require(ref.kind == 'R_386_GOTPC' and ref.symbol == '_GLOBAL_OFFSET_TABLE_'
                    and at == pc+2 and end == pc+6 and isinstance(saved,Pointer)
                    and saved.region == 'local return'
                    and obj.word(section,at,4,signed=True) == int(args[0][1:],0) == at-saved.offset,
                    'changes the FORS GOT relocation')
            machine.regs[args[1][2:]] = GOT
            machine.compare.clear()
        elif op in ('bl','calll'):
            operation = target_call(obj,section,pc,op,args,end,reloc,symbol,calls)
            if machine.power and operation == 'memset':
                require(code[end] == ('nop', []) and not refs[end], 'loses the PowerPC TOC restore slot')
            machine.invoke(operation,end)
        elif reloc and machine.relocated(obj,section,pc,end,op,args,reloc):
            pass
        else:
            require(not reloc, 'leaves the checked FORS relocation paths')
            if op in ('b','jmp'):
                end = int(args[-1],16)
            elif op in ('bt','bf','je','jne','jae'):
                field = int(args[0])//4 if machine.power else 0
                left, right = machine.compare[field]
                require(isinstance(left,int) and isinstance(right,int)
                        and 0 <= left < 2**32 and 0 <= right < 2**32,
                        'branches on an unresolved scalar SHAKE counter')
                if machine.power:
                    bit = int(args[0])%4
                    require(op in ('bt','bf') and bit < 3, 'uses a different PowerPC branch test')
                    taken = (left < right, left > right, left == right)[bit] == (op == 'bt')
                else:
                    taken = {'je': left == right, 'jne': left != right, 'jae': left >= right}[op]
                if taken:
                    end = int(args[-1],16)
            else:
                (machine.pstep if machine.power else machine.xstep)(op,args)
        pc = end
        require(machine.regs[machine.sp].offset >= -machine.frame,
                'extends below the checked FORS stack frame')
    raise ValueError('native scalar FORS node did not reach its return')


def check_nodes(objdump, path, obj, instruction_ends, stem, machine, cases, leaf=None):
    power = obj.order == 'big'
    decode = runpy.run_path(str(HERE / ('publication_powerpc.py' if power else 'publication_x86.py')))['decode']
    sponge = {}
    for suffix in ('absorb','finish'):
        (name,) = [name for name in obj.symbols if name.startswith('_R') and '6Sponge6'+suffix in name]
        sponge[obj.symbols[name]] = suffix
    for width in (16,24,32):
        (symbol,) = [name for name in obj.symbols if name.startswith('_R')
                     and f'{stem}Kj{width:x}_' in name]
        calls = sponge.copy()
        if leaf is not None:
            (entry,) = [name for name in obj.symbols if name.startswith('_R')
                        and f'{leaf}Kj{width:x}_' in name]
            leaf_section = obj.symbols['.text.'+entry]
            require(leaf_section[1] == 0 and (power or obj.symbols[entry] == leaf_section),
                    'uses a different scalar WOTS entry')
            if power:
                # Check the descriptor's text and TOC relocations at the cut.
                decode(objdump, path, entry, '.text.')
            calls[obj.symbols[entry]] = 'wots'
        section, start = obj.symbols['.text.'+symbol]
        code, _ = decode(objdump,path,symbol,'.text.') if power else decode(objdump,path,symbol)
        require(start == min(code) == 0 and (power or obj.symbols[symbol] == (section,0)),
                'uses a different scalar FORS entry')
        ends = instruction_ends(objdump,path,obj.sections[section],obj)
        require(set(ends) == set(code), 'has unmodeled native FORS instruction bytes')
        refs = {pc: obj.code_relocations(section,pc,ends[pc]) for pc in code}
        for arguments in cases:
            replay(machine(obj,width,*arguments),obj,section,code,ends,refs,symbol,calls)


def check(objdump, path, obj, instruction_ends):
    check_nodes(objdump, path, obj, instruction_ends, '18fors_node_portable', Node,
                [(height,) for height in range(15)])
