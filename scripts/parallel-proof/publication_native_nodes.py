"""Check native packed FORS control flow, call targets, and recursive operands."""

from dataclasses import dataclass
from pathlib import Path
import re
import runpy


HERE = Path(__file__).resolve().parent
OBJECT = runpy.run_path(str(HERE / 'publication_object.py'))['Object']
SHAKE = runpy.run_path(str(HERE / 'publication_header_llvm.py'))
DECODERS = {arch: runpy.run_path(str(HERE / f'publication_{arch}.py'))['decode']
            for arch in ('aarch64', 'x86')}


def immediate(text):
    return int(text.lstrip('#$'), 0)


def arm_register(reg):
    if reg.startswith('w'):
        return 'x' + reg[1:]
    if reg.startswith(('d', 's', 'v')) and reg[1:].isdigit():
        return 'q' + reg[1:]
    return reg


def x86_register(reg):
    if reg.startswith(('%xmm', '%r')) and not reg.endswith('d'):
        return reg
    return reg.removesuffix('d') if reg.startswith('%r') else '%r' + reg[2:]


@dataclass(frozen=True)
class Address:
    region: str
    offset: int = 0


def offset(value, delta):
    return Address(value.region, value.offset + delta) if isinstance(value, Address) else (
        value + delta if isinstance(value, int) else None)


def bits(value, width):
    if isinstance(value, int):
        return tuple((value >> bit) & 1 for bit in range(width))
    if isinstance(value, tuple) and len(value) >= width:
        return value[:width]
    return None


def narrow(value, width):
    if isinstance(value, int):
        return value % (1 << width)
    return bits(value, width)


def doubled(value, low):
    word = bits(value, 32)
    return (low,) + word[:31] if word is not None else None


def symbolic_bits(label, count):
    return tuple(f'{label}{i}' for i in range(count))


def literal_read(obj, sec, pc, next_pc, operand):
    if not obj.apple or obj.arm or next_pc != pc + 8:
        raise ValueError('native FORS vector literal uses an unexpected instruction form')
    at = pc - obj.sections[sec].address
    if obj.word(sec, at, 4) != 0x056f0f66:
        raise ValueError('native FORS vector literal is not the expected RIP-relative MOVDQA')
    [(location, ref)] = obj.code_relocations(sec, pc, next_pc)
    if (location != at + 4 or ref.kind != 'X86_64_RELOC_SIGNED'
            or ref.mach_attributes != (1, 2, 0, 0) or ref.addend or ref.symbol != '__literal16'):
        raise ValueError('native FORS vector literal relocation changed')
    (number,) = [number for number, section in obj.sections.items() if section.name == ref.symbol]
    address = next_pc + obj.word(sec, location, 4, signed=True)
    if immediate(operand.removesuffix('(%rip)')) != address - next_pc or address % 16:
        raise ValueError('native FORS vector literal has a different address or alignment')
    return obj.word(number, address - obj.sections[number].address, 16)


class NodeReplay:
    def __init__(self, arm, windows, lanes, n, height):
        self.arm, self.windows = arm, windows
        self.lanes, self.n = lanes, n
        self.output_extent = lanes * n
        self.height = height
        self.stack = {}
        self.stack_bits = {}
        self.output_bits = {}
        self.secret = symbolic_bits('secret-', n * 8)
        self.public = symbolic_bits('public-', n * 8)
        self.secret_digest = symbolic_bits('prf-', lanes * n * 8)
        self.digest = symbolic_bits('node-', lanes * n * 8)
        self.child_digests = [symbolic_bits(f'child-{child}-', lanes * n * 8) for child in range(2)]
        self.pending_state = None
        self.input_indices = symbolic_bits('index-', lanes * 32)
        self.input_address = symbolic_bits('address-', 32 * 8)
        self.hashes = 0
        self.regs = {}
        self.sp = 'sp' if arm else '%rsp'
        self.regs[self.sp] = Address('stack')
        self.flags = None
        if arm:
            abi = tuple(f'x{i}' for i in range(7 if lanes == 3 and n == 16 else 6))
            self.height_reg = abi[-1]
        elif windows:
            abi = ('%rcx', '%rdx', '%r8', '%r9')
            self.height_reg = None
            self.stack[48] = (4, height)
        else:
            abi = ('%rdi', '%rsi', '%rdx', '%rcx', '%r8', '%r9')
            self.height_reg = '%r9'
        self.abi = abi
        self.children = []
        self.secret_output = None
        for i, reg in enumerate(abi):
            self.regs[reg] = Address('output' if i == 0 else f'input{i}')
        if self.height_reg:
            self.regs[self.height_reg] = height
        split_secret = arm and lanes == 3 and n == 16
        self.seed_region = Address('input3' if split_secret else 'input2')
        self.address_region = Address('input4' if split_secret else 'input3')
        self.input_context = tuple(Address(f'input{i}') for i in range(1, 5 if split_secret else 4))
        if split_secret:
            self.regs['x1'], self.regs['x2'] = self.secret[:64], self.secret[64:]
            self.input_context = (self.regs['x1'], self.regs['x2'], *self.input_context[2:])
        if windows:
            self.stack[40] = (8, Address('indices'))
        else:
            self.regs[abi[5 if split_secret else 4]] = Address('indices')
        if arm:
            saved = tuple(f'x{i}' for i in range(19, 31))
        else:
            saved = ('%rbx', '%rbp', '%r12', '%r13', '%r14', '%r15')
            if windows:
                saved += ('%rsi', '%rdi') + tuple(f'%xmm{i}' for i in range(6, 16))
        self.saved = {reg: Address(f'saved {reg}') for reg in saved}
        self.regs.update(self.saved)

    def check_return(self):
        if self.regs[self.sp] != Address('stack') or any(self.regs.get(reg) != value
                                                        for reg, value in self.saved.items()):
            raise ValueError('native FORS return does not restore its frame or saved registers')
        if self.pending_state is not None or self.read(Address('output'), self.lanes * self.n) != self.digest:
            raise ValueError('native FORS node returns different digest bytes')

    def read(self, address, size):
        if not isinstance(address, Address):
            return None
        at = address.offset
        if address.region == 'stack':
            span, value = self.stack.get(at, (0, None))
            if span == size and value is not None:
                return value
        if address.region in ('stack', 'output'):
            region = self.stack_bits if address.region == 'stack' else self.output_bits
            value = tuple(bit for byte in range(at, at + size) for bit in region.get(byte, (None,) * 8))
            return value if None not in value else None
        if address.region == 'indices':
            value = self.input_indices
        elif address.region == self.address_region.region:
            value = self.input_address
        elif address.region == self.seed_region.region:
            value = self.public
        elif address.region == 'input1':
            value = self.secret
        else:
            return None
        if at < 0 or (at + size) * 8 > len(value):
            raise ValueError('native FORS index or address load exceeds its input extent')
        return value[at * 8:(at + size) * 8]

    def write(self, address, size, value=None):
        if not isinstance(address, Address):
            raise ValueError('native FORS node has an unresolved store address')
        if address.region == 'stack':
            pos = address.offset
            if not self.regs[self.sp].offset <= pos < pos + size <= 0:
                raise ValueError('native FORS node writes outside its own stack frame')
            for at, (extent, _) in list(self.stack.items()):
                if at < pos + size and pos < at + extent:
                    del self.stack[at]
            self.stack[pos] = (size, value)
            region = self.stack_bits
        elif address.region == 'output':
            pos = address.offset
            if not 0 <= pos < pos + size <= self.output_extent:
                raise ValueError('native FORS node writes beyond its result')
            region = self.output_bits
        else:
            raise ValueError('native FORS node writes through a read-only argument')
        image = bits(value, size * 8)
        for byte in range(size):
            if image is None:
                region.pop(pos + byte, None)
            else:
                region[pos + byte] = image[byte * 8:(byte + 1) * 8]

    def arm_read(self, reg):
        if reg in ('wzr', 'xzr'):
            return 0
        value = self.regs.get(arm_register(reg))
        if reg.startswith(('d', 's', 'w')) and reg[1:].isdigit():
            return narrow(value, 64 if reg.startswith('d') else 32)
        return value

    def arm_step(self, op, args):
        if op in ('ldr', 'ldur', 'ldp', 'str', 'stur', 'stp'):
            pair = op in ('ldp', 'stp')
            index = 2 if pair else 1
            base, disp, pre = re.fullmatch(r'\[(\w+)(?:, (#-?\w+))?\](!)?', args[index]).groups()
            address = offset(self.regs.get(base), immediate(disp) if disp else 0)
            if pre:
                self.regs[base] = address
            size = {'w': 4, 'x': 8, 'q': 16, 'd': 8, 's': 4}[args[0][0]]
            for i, reg in enumerate(args[:index]):
                pos = offset(address, i * size)
                if op.startswith('l'):
                    self.regs[arm_register(reg)] = self.read(pos, size)
                else:
                    self.write(pos, size, self.arm_read(reg))
            if len(args) > index + 1:
                self.regs[base] = offset(self.regs[base], immediate(args[-1]))
        elif op == 'mov':
            dest, source = args
            self.regs[arm_register(dest)] = immediate(source) if source.startswith('#') else self.arm_read(source)
        elif op in ('add', 'sub') and len(args) == 3 and args[2].startswith('#'):
            dest, source, amount = args
            value = offset(self.regs.get(arm_register(source)), immediate(amount) * (1 if op == 'add' else -1))
            self.regs[arm_register(dest)] = value
        elif op == 'lsl' and args[0].startswith('w') and args[1].startswith('w') and args[2] == '#1':
            self.regs[arm_register(args[0])] = doubled(self.arm_read(args[1]), 0)
        elif op == 'bfi' and args[0].startswith('w') and args[1].startswith('w') and args[2:] == ['#1', '#31']:
            old = bits(self.arm_read(args[0]), 32)
            self.regs[arm_register(args[0])] = doubled(self.arm_read(args[1]), old[0]) if old else None
        else:
            raise ValueError(f'unrecognized native Arm FORS height instruction: {op} {args}')

    def intel_address(self, operand):
        parsed = re.fullmatch(r'(-?(?:0x[0-9a-f]+|\d+))?\((%\w+)(?:,(%\w+),(\d+))?\)', operand)
        if not parsed:
            return None
        value = offset(self.regs.get(x86_register(parsed[2])), immediate(parsed[1]) if parsed[1] else 0)
        if parsed[3]:
            index = self.regs.get(x86_register(parsed[3]))
            return offset(value, index * int(parsed[4])) if isinstance(index, int) else None
        return value

    def intel_read(self, operand, size):
        if '(' in operand:
            return self.read(self.intel_address(operand), size)
        if operand.startswith('$'):
            return immediate(operand)
        value = self.regs.get(x86_register(operand))
        return narrow(value, 32) if size == 4 else value

    def intel_write(self, operand, size, value):
        if '(' in operand:
            self.write(self.intel_address(operand), size, value)
        else:
            self.regs[x86_register(operand)] = narrow(value, 32) if size == 4 else value

    def lea32(self, operand):
        pair = re.fullmatch(r'(0x1)?\((%r\w+),\2\)', operand)
        scaled = re.fullmatch(r'(0x1)?\(,(%r\w+),2\)', operand)
        lane = pair or scaled
        if lane:
            return doubled(self.intel_read(lane[2], 4), int(lane[1] is not None))
        return self.intel_address(operand)

    def intel_step(self, op, args, literal):
        if op == 'pushq':
            value = self.intel_read(args[0], 8)
            self.regs[self.sp] = offset(self.regs[self.sp], -8)
            self.write(self.regs[self.sp], 8, value)
        elif op == 'popq':
            self.intel_write(args[0], 8, self.read(self.regs[self.sp], 8))
            self.regs[self.sp] = offset(self.regs[self.sp], 8)
        elif op in ('subq', 'addq') and args[0].startswith('$'):
            self.flags = None
            dest = args[1]
            delta = immediate(args[0]) * (1 if op == 'addq' else -1)
            self.intel_write(dest, 8, offset(self.intel_read(dest, 8), delta))
        elif op in ('movl', 'movq', 'movd', 'movaps', 'movups', 'movdqa', 'movdqu'):
            size = {'movl': 4, 'movq': 8, 'movd': 4}.get(op, 16)
            if op in ('movaps', 'movdqa') and literal is None:
                for operand in args:
                    if '(' in operand:
                        address = self.intel_address(operand)
                        if not isinstance(address, Address) or address.region != 'stack' or (address.offset + 8) % 16:
                            raise ValueError('native FORS aligned vector move has a misaligned operand')
            source = literal if literal is not None else self.intel_read(args[0], size)
            self.intel_write(args[-1], size, source)
        elif op == 'leaq':
            value = self.intel_address(args[0]) if literal is None else literal
            self.intel_write(args[-1], 8, value)
        elif op == 'leal':
            self.intel_write(args[-1], 4, self.lea32(args[0]))
        elif op == 'decl':
            self.flags = None
            self.intel_write(args[0], 4, offset(self.intel_read(args[0], 4), -1))
        elif op == 'testl' and len(args) == 2 and args[0] == args[1]:
            self.flags = self.intel_read(args[0], 4)
        elif op == 'paddd' and args[0] == args[1]:
            words = bits(self.intel_read(args[0], 16), 128)
            result = tuple(bit for at in range(0, 128, 32) for bit in doubled(words[at:at + 32], 0)) if words else None
            self.intel_write(args[1], 16, result)
        elif op == 'por':
            left = bits(self.intel_read(args[0], 16), 128)
            right = bits(self.intel_read(args[1], 16), 128)
            if not left or not right or any(x and y and x != y and 1 not in (x, y) for x, y in zip(left, right)):
                raise ValueError('native FORS index vector OR has unresolved bit provenance')
            self.intel_write(args[1], 16, tuple(1 if 1 in (x, y) else x or y for x, y in zip(left, right)))
        elif op == 'pextrd':
            words = bits(self.intel_read(args[1], 16), 128)
            at = (immediate(args[0]) & 3) * 32
            self.intel_write(args[2], 4, words[at:at + 32] if words else None)
        elif not op.startswith('nop'):
            raise ValueError(f'unrecognized native Intel FORS height instruction: {op} {args}')

    def step(self, op, args, literal=None):
        if self.arm:
            self.arm_step(op, args)
        else:
            self.intel_step(op, args, literal)

    def relocated_operand(self, obj, sec, pc, next_pc, op, args):
        if op != 'movdqa' or '%rip' not in args[0]:
            raise ValueError('native FORS has an unchecked RIP-relative operand')
        return literal_read(obj, sec, pc, next_pc, args[0])

    def branch(self, op, args):
        seen = self.arm_read(args[0]) if self.arm else self.flags
        if op != ('cbz' if self.arm else 'je') or seen != self.height:
            raise ValueError('native FORS zero-height branch tests a different operand')
        return int(args[-1], 16) if seen == 0 else None

    def abi_operand(self, number):
        if self.windows and number >= 4:
            return self.read(offset(self.regs[self.sp], 8 * number), 8)
        return self.regs.get(self.abi[number])

    @staticmethod
    def disjoint(output, extent, argument, size):
        if not isinstance(output, Address) or not isinstance(argument, Address):
            raise ValueError('native FORS call has an unresolved buffer')
        if (output.region == argument.region and output.offset < argument.offset + size
                and argument.offset < output.offset + extent):
            raise ValueError('native FORS call aliases its input and output buffers')

    def hash_inputs(self):
        if self.height == 0 and self.hashes == 0:
            base = self.input_address[:96] + bits(6, 32) + self.input_address[128:160] + bits(0, 32)
            messages, result = [self.secret * self.lanes], self.secret_digest
        else:
            base = self.input_address[:160] + bits(self.height, 32)
            messages = self.child_digests if self.height else [self.secret_digest]
            result = self.digest
        records = [base + self.input_indices[at:at + 32] for at in range(0, self.lanes * 32, 32)]
        return records, messages, result

    def hash_addresses(self, seed, address, records):
        if seed != self.seed_region:
            raise ValueError('native FORS hash uses a different public seed')
        for lane, record in enumerate(records):
            if self.read(offset(address, 32 * lane), 28) != record:
                raise ValueError('native FORS hash uses a different address record')

    def hash_state(self, records, inputs, size):
        width = self.n * 8
        prefixes = [self.public + SHAKE['address_bytes'](record)
                    + tuple(bit for data in inputs for bit in data[lane * width:(lane + 1) * width])
                    for lane, record in enumerate(records)]
        return SHAKE['padded_state'](prefixes, size)

    def permutation_image(self, digest):
        width = self.n * 8
        prefix = tuple(bit for row in range(self.n // 8) for lane in range(self.lanes)
                       for bit in digest[lane * width + row * 64:lane * width + (row + 1) * 64])
        return prefix + symbolic_bits(f'permuted-{self.hashes}-', (25 - self.n // 8) * self.lanes * 64)

    def cut_call(self, role):
        if (self.regs[self.sp].offset + (0 if self.arm else 8)) % 16:
            raise ValueError('native FORS call has a misaligned stack')
        address = self.abi_operand(0)
        split_secret = self.arm and self.lanes == 3 and self.n == 16
        size = self.lanes * self.n
        if role == 'node':
            operand = (self.read(offset(self.regs[self.sp], 40), 4) if self.windows
                       else self.regs.get(self.height_reg))
            if operand != self.height - 1:
                raise ValueError('native FORS recursive call passes a different height')
            idx = 5 if split_secret else 4
            for number in range(1, idx):
                if self.abi_operand(number) != self.input_context[number - 1]:
                    raise ValueError('native FORS recursive call passes a different seed or address')
            indices = self.abi_operand(idx)
            if (not isinstance(indices, Address) or indices.region != 'stack'
                    or not self.regs[self.sp].offset <= indices.offset <= -4 * self.lanes):
                raise ValueError('native FORS recursive call has no local index array')
            if not isinstance(address, Address) or address.region != 'stack':
                raise ValueError('native FORS recursive call outputs outside its local frame')
            if (indices.offset < address.offset + self.lanes * self.n
                    and address.offset < indices.offset + 4 * self.lanes):
                raise ValueError('native FORS recursive result aliases its index array')
            if self.children and abs(address.offset - self.children[0].offset) < self.lanes * self.n:
                raise ValueError('native FORS child results overlap')
            low = len(self.children)
            children = tuple(bit for at in range(0, self.lanes * 32, 32)
                             for bit in doubled(self.input_indices[at:at + 32], low))
            if bits(self.read(indices, 4 * self.lanes), self.lanes * 32) != children:
                raise ValueError('native FORS recursive index buffer contains different child indices')
            self.children.append(address)
            result = self.child_digests[low]
        elif role in ('pair', 'short'):
            records, messages, result = self.hash_inputs()
            if role == 'pair' and [self.abi_operand(3), self.abi_operand(4)] != self.children:
                raise ValueError('native FORS pair does not read both child outputs in order')
            if role == 'short' and self.hashes == 1 and self.abi_operand(3) != self.secret_output:
                raise ValueError('native FORS leaf hash does not read its secret')
            if (result == self.digest) != (address == Address('output')):
                raise ValueError('native FORS hash writes to a different result pointer')
            self.hash_addresses(self.abi_operand(1), self.abi_operand(2), records)
            self.disjoint(address, size, self.abi_operand(2), self.lanes * 32)
            for number, message in enumerate(messages, 3):
                arg = self.abi_operand(number)
                if self.read(arg, size) != message:
                    raise ValueError('native FORS hash reads different payload bytes')
                self.disjoint(address, size, arg, size)
            self.secret_output = address
            self.hashes += 1
        elif role == 'secret':
            if (self.abi_operand(1) != Address('input1') or self.abi_operand(2) != self.seed_region
                    or self.abi_operand(3) != self.address_region
                    or self.read(self.abi_operand(4), self.lanes * 4) != self.input_indices):
                raise ValueError('native FORS secret helper reads different inputs')
            self.secret_output = address
            result = self.secret_digest
            self.hashes += 1
        elif role in ('header', 'permute'):
            records, messages, digest = self.hash_inputs()
            message_size = (len(messages) + 1) * self.n + 32
            size = self.lanes * 25 * 8
            if role == 'header':
                if self.pending_state is not None or self.abi_operand(3) != message_size:
                    raise ValueError('native FORS inline header uses a different message extent')
                self.hash_addresses(self.abi_operand(1), self.abi_operand(2), records)
                arg = self.abi_operand(2)
                self.disjoint(address, size, arg, self.lanes * 32)
                self.pending_state = address
                result = self.hash_state(records, [], message_size)
            else:
                want = self.hash_state(records, messages, message_size)
                if address != self.pending_state or self.read(address, size) != want:
                    raise ValueError('native FORS inline permutation receives different state bytes')
                result = self.permutation_image(digest)
                self.pending_state = None
                self.hashes += 1
        else:
            raise ValueError(f'unrecognized native FORS call role: {role}')
        self.return_from_call(address, size, result)

    def return_from_call(self, address=None, size=0, result=None):
        if self.windows:
            self.write(self.regs[self.sp], 32)
        if address is not None:
            self.write(address, size, result)
        if self.arm:
            volatile = tuple(f'x{i}' for i in range(19)) + ('x30',) + tuple(f'q{i}' for i in range(32))
        else:
            volatile = ('%rax', '%rcx', '%rdx', '%r8', '%r9', '%r10', '%r11')
            volatile += (() if self.windows else ('%rsi', '%rdi'))
            volatile += tuple(f'%xmm{i}' for i in range(6 if self.windows else 16))
        for reg in volatile:
            self.regs.pop(reg, None)
        self.flags = None


def address_of(obj, symbol):
    if symbol not in obj.symbols:
        raise ValueError(f'native FORS relocation target has no object definition: {symbol}')
    sec, off = obj.symbols[symbol]
    return sec, obj.sections[sec].address + off


def call_destination(obj, sec, pc, next_pc, args, got_roles=(), external_roles=()):
    at = pc - obj.sections[sec].address
    refs = obj.code_relocations(sec, pc, next_pc)
    if obj.arm:
        word = obj.word(sec, at, 4)
        if word >> 26 != 0b100101 or next_pc != pc + 4:
            raise ValueError('native FORS Arm call lacks its BL encoding')
        displacement = word & ((1 << 26) - 1)
        if displacement >= 1 << 25:
            displacement -= 1 << 26
        if not refs:
            return (sec, pc + 4 * displacement)
        [(location, ref)] = refs
        kind = 'ARM64_RELOC_BRANCH26' if obj.apple else 'R_AARCH64_CALL26'
        if location != at or displacement or ref.kind != kind or ref.addend:
            raise ValueError('native FORS Arm call relocation changed')
    else:
        if not refs:
            if next_pc != pc + 5 or obj.word(sec, at, 1) != 0xe8:
                raise ValueError('native FORS Intel local call lacks its rel32 encoding')
            return (sec, next_pc + obj.word(sec, at + 1, 4, signed=True))
        [(location, ref)] = refs
        kind = ('X86_64_RELOC_BRANCH' if obj.apple else 'IMAGE_REL_AMD64_REL32' if obj.windows else 'R_X86_64_PLT32')
        got = not (obj.apple or obj.windows) and ref.kind == 'R_X86_64_GOTPCREL'
        opcode = (next_pc == pc + 6 and obj.word(sec, at, 2) == 0x15ff and args == ['*(%rip)']
                  if got else next_pc == pc + 5 and obj.word(sec, at, 1) == 0xe8 and ref.kind == kind)
        if not opcode or location != at + (2 if got else 1) or obj.word(sec, location, 4) or (
                ref.addend != (0 if obj.apple or obj.windows else -4)):
            raise ValueError('native FORS Intel call relocation changed')
        if got and not any(marker in ref.symbol for marker in ('9panicking18panic_bounds_check', *got_roles)):
            raise ValueError('native FORS unexpected indirect call')
    if obj.apple and ref.mach_attributes != (1, 2, 1, 0):
        raise ValueError('native FORS Mach-O branch relocation attributes changed')
    if ref.symbol in external_roles:
        return ref.symbol
    if '9panicking18panic_bounds_check' in ref.symbol:
        return 'bounds panic'
    if re.fullmatch(r'_+RNvNtC\w*4core9panicking5panic', ref.symbol):
        return 'feature panic'
    return address_of(obj, ref.symbol)


def branches(obj, code, sec, entry, roles, route=None, got_roles=(), external_roles=()):
    follow = dict(zip(list(code), list(code)[1:]))
    pending = [(entry, (), frozenset())]
    outcomes = set()
    while pending:
        pc, trace, visited = pending.pop()
        if pc in visited or pc not in code:
            raise ValueError('native FORS route loops or leaves its decoded instructions')
        visited = visited | {pc}
        op, args = code[pc]
        next_pc = follow.get(pc)
        references = obj.code_relocations(sec, pc, next_pc or pc + (4 if obj.arm else 1))
        if op in ('bl', 'callq'):
            # A final noreturn panic call has no next disassembled instruction.
            call_end = next_pc or pc + (4 if obj.arm else 6 if args == ['*(%rip)'] else 5)
            destination = call_destination(obj, sec, pc, call_end, args, got_roles, external_roles)
            if destination == 'bounds panic' and route is None:
                outcomes.add(trace + (destination,))
                continue
            if destination == 'feature panic' and 'feature panic' in roles:
                route.check_panic()
                outcomes.add(trace + (destination,))
                continue
            if destination not in roles:
                raise ValueError('native FORS call resolves to a different object entry')
            role = roles[destination]
            trace += (role,)
            if route:
                route.cut_call(role)
        elif op in ('ret', 'retq'):
            if references:
                raise ValueError('native FORS return has an unexpected relocation')
            if args:
                raise ValueError('native FORS return uses a different operand')
            if route:
                route.check_return()
            outcomes.add(trace + ('return',))
            continue
        elif op in ('b', 'jmp', 'cbz', 'tbz', 'tbnz', 'je', 'jne', 'b.hs', 'jae'):
            if references:
                raise ValueError('native FORS local branch has an unexpected relocation')
            if op in ('b', 'jmp'):
                next_pc = int(args[-1], 16)
            elif route:
                taken = route.branch(op, args)
                if taken is not None:
                    next_pc = taken
            elif op in ('b.hs', 'jae'):
                pending.append((int(args[-1], 16), trace, visited))
            else:
                raise ValueError('native FORS group has an unexpected conditional transfer')
        elif op.startswith(('j', 'call', 'cb', 'tb', 'b.')) or op in ('br', 'blr', 'ud2', 'brk', 'int3'):
            raise ValueError(f'unrecognized native FORS control transfer: {op}')
        elif route:
            literal = None
            if references or any('%rip' in operand for operand in args):
                literal = route.relocated_operand(obj, sec, pc, next_pc, op, args)
            route.step(op, args, literal)
        pending.append((next_pc, trace, visited))
    return outcomes


def entry(obj, functions, marker):
    (name,) = [name for name in functions if marker in name]
    return obj.spelling(name)


def check(objdump, path, target, functions, *, apple_runtime_sha3=False):
    if not target.startswith(('aarch64-', 'x86_64-')):
        return
    obj = OBJECT(objdump.with_name('llvm-readobj'), path, target)
    decode = DECODERS['aarch64' if obj.arm else 'x86']
    lanes = 3 if obj.arm and not obj.apple else 8
    for n in (16, 24, 32):
        node = entry(obj, functions, f'9shake_ops4simd10fors_nodesKj{n:x}_')
        roles = {address_of(obj, node): 'node'}
        if lanes == 3:
            roles[address_of(obj, entry(obj, functions, f'9shake_ops4simd6headerKj{n:x}_'))] = 'header'
            roles[address_of(obj, entry(obj, functions, '8shake2568parallel5mixed7permute'))] = 'permute'
            leaf, parent = ('header', 'permute', 'header', 'permute'), ('node', 'node', 'header', 'permute')
        else:
            for marker, role in (('5short', 'short'), ('4pair', 'pair')):
                roles[address_of(obj, entry(obj, functions, f'9shake_ops4simd{marker}Kj{n:x}_'))] = role
            leaf, parent = ('short', 'short'), ('node', 'node', 'pair')
            if obj.arm and n == 16 and not apple_runtime_sha3:
                roles[address_of(obj, entry(obj, functions, '9shake_ops4simd12fors_secretsKj10_'))] = 'secret'
                leaf = ('secret', 'short')
        sec, start = address_of(obj, node)
        code, _ = decode(objdump, path, node)
        for height in range(15):
            route = NodeReplay(obj.arm, obj.windows, lanes, n, height)
            actual = branches(obj, code, sec, start, roles, route)
            expected = {(leaf if height == 0 else parent) + ('return',)}
            if actual != expected:
                raise ValueError(f'native FORS N={n}, height={height} has a different call trace: {actual}')
        if lanes == 8:
            group = entry(obj, functions, f'9shake_ops4simd16fors_group_levelKj{n:x}_')
            group_section, group_start = address_of(obj, group)
            code, _ = decode(objdump, path, group)
            if branches(obj, code, group_section, group_start, roles) != {('bounds panic',), ('node', 'return')}:
                raise ValueError('native FORS group has a different returning or bounds path')
