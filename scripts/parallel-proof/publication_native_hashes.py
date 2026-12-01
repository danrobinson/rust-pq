"""Replay emitted packed SHAKE wrappers across the native header and permutation boundaries."""

from pathlib import Path
import re
import runpy


NODES = runpy.run_path(str(Path(__file__).with_name('publication_native_nodes.py')))
Address = NODES['Address']
offset = NODES['offset']
immediate = NODES['immediate']
symbolic_bits = NODES['symbolic_bits']


class HashReplay(NODES['NodeReplay']):
    def __init__(self, obj, n, role, cache=None, observed=None, initialized=None):
        super().__init__(obj.arm, obj.windows, 8, n, height=0)
        self.role, self.cache = role, cache
        self.observed, self.initialized = observed, initialized
        self.cache_reads = self.initializations = 0
        self.hash_blocks = None
        if role != 'secret':
            self.seed_region = Address('input1')
            self.address_region = Address('input2')
            self.lane_addresses = [symbolic_bits(f'hash address {lane}-', 32 * 8) for lane in range(8)]
            self.input_arrays = [symbolic_bits(f'hash input {i}-', 8 * n * 8)
                                 for i in range(2 if role == 'pair' else 1)]
            inputs = {self.seed_region.region: self.public,
                      self.address_region.region: sum(self.lane_addresses, ())}
            for i, values in enumerate(self.input_arrays, 3):
                inputs[f'input{i}'] = values
            self.hash_blocks = inputs
            if role == 'pair':
                if obj.windows:
                    self.stack[40] = (8, Address('input4'))
                else:
                    self.regs[self.abi[4]] = Address('input4')

    def hash_inputs(self):
        if self.role == 'secret':
            records, inputs, _ = super().hash_inputs()
            return records, inputs, self.digest
        return [record[:224] for record in self.lane_addresses], self.input_arrays, self.digest

    def read(self, address, size):
        if isinstance(address, Address) and self.hash_blocks and address.region in self.hash_blocks:
            value = self.hash_blocks[address.region]
            at = address.offset
            if not 0 <= at <= at + size <= len(value) // 8:
                raise ValueError('native packed hash reads beyond its input buffer')
            return value[at * 8:(at + size) * 8]
        if address == Address('AVX-512 feature byte') and size == 1 and self.cache:
            self.cache_reads += 1
            return self.observed
        return super().read(address, size)

    def arm_step(self, op, args):
        if op == 'dup.2d':
            dest, element = args
            source = re.fullmatch(r'v(\d+)\[0\]', element)
            if not source or not re.fullmatch(r'v\d+', dest):
                raise ValueError('native secret broadcast uses a different vector form')
            value = NODES['bits'](self.regs.get(f'q{source[1]}'), 64)
            self.regs[NODES['arm_register'](dest)] = None if value is None else value * 2
        else:
            super().arm_step(op, args)

    def intel_read(self, operand, size):
        if operand == '%al' and size == 1:
            return NODES['narrow'](self.regs.get('%rax'), 8)
        return super().intel_read(operand, size)

    def intel_step(self, op, args, literal):
        if op == 'movzbl':
            value = self.intel_read(args[0], 1) if literal is None else literal
            if not isinstance(value, int) or not 0 <= value <= 255:
                raise ValueError('native packed hash reads an unknown feature byte')
            self.intel_write(args[1], 4, value)
        elif op in ('cmpb', 'cmpl', 'testb'):
            size = 4 if op == 'cmpl' else 1
            left, right = (self.intel_read(reg, size) for reg in args)
            if not isinstance(left, int) or not isinstance(right, int):
                raise ValueError('native packed hash has an unknown feature comparison')
            self.flags = (left & right) == 0 if op == 'testb' else left == right
        elif op == 'movq' and literal is not None:
            self.intel_write(args[1], 8, literal)
        else:
            super().intel_step(op, args, literal)

    def branch(self, op, args):
        if op not in ('je', 'jne') or type(self.flags) is not bool or not self.cache:
            raise ValueError('native packed hash takes an unverified feature branch')
        return int(args[-1], 16) if self.flags == (op == 'je') else None

    def relocated_operand(self, obj, sec, pc, next_pc, op, args):
        if self.arm or args[0] != '(%rip)' or next_pc != pc + 7:
            raise ValueError('native packed hash has an unexpected relocation operand')
        [(location, ref)] = obj.code_relocations(sec, pc, next_pc)
        at = pc - obj.sections[sec].address
        if location != at + 3 or obj.word(sec, location, 4):
            raise ValueError('native packed hash RIP-relative displacement changed')
        if obj.apple and ref.mach_attributes != (1, 2, 1, 0):
            raise ValueError('native packed hash Mach-O data relocation changed')
        direct = ('X86_64_RELOC_SIGNED' if obj.apple else
                  'IMAGE_REL_AMD64_REL32' if obj.windows else 'R_X86_64_PC32')
        if ref.addend != (0 if obj.apple or obj.windows else -4):
            raise ValueError('native packed hash data relocation addend changed')
        if ref.symbol == self.cache:
            if (obj.apple or obj.windows) and op == 'movzbl' and ref.kind == direct:
                if obj.word(sec, at, 3) != 0x05b60f:
                    raise ValueError('native packed hash feature load opcode changed')
                return self.read(Address('AVX-512 feature byte'), 1)
            if not (obj.apple or obj.windows) and op == 'movq' and ref.kind == 'R_X86_64_GOTPCREL':
                if obj.word(sec, at, 3) != 0x058b48:
                    raise ValueError('native packed hash GOT load opcode changed')
                return Address('AVX-512 feature byte')
        if op == 'leaq' and ref.kind == direct and ref.symbol in obj.symbols and 'alloc_' in ref.symbol:
            return Address(f'panic data {ref.symbol}')
        raise ValueError('native packed hash uses an unexpected feature or panic relocation')

    def cut_call(self, role):
        if role == 'initialize':
            if self.regs[self.sp].offset % 16 != 8:
                raise ValueError('native packed hash calls its initializer on a misaligned stack')
            if self.cache_reads != 1 or self.observed != 255 or self.initialized is None:
                raise ValueError('native packed hash initializes AVX-512 without its uninitialized flag')
            self.initializations += 1
            self.return_from_call()
            self.regs['%rax'] = int(self.initialized)
        else:
            super().cut_call(role)

    def check_panic(self):
        if self.regs[self.sp].offset % 16 != 8 or self.hashes or self.output_bits:
            raise ValueError('native packed hash panic altered its output or stack alignment')


class AppleRuntimeHashReplay(HashReplay):
    SHA3_BIT = 46

    def __init__(self, obj, n, role, cache, cold, available):
        super().__init__(obj, n, role, cache)
        self.cold, self.available = cold, available

    def feature_word(self, cached):
        word = list(symbolic_bits('Apple feature ', 64))
        word[self.SHA3_BIT] = int(self.available)
        word[63] = int(cached)
        return tuple(word)

    def read(self, address, size):
        if address == Address('Apple feature cache') and size == 8:
            self.cache_reads += 1
            return 0 if self.cold else self.feature_word(cached=True)
        return super().read(address, size)

    def branch(self, op, args):
        value = self.arm_read(args[0])
        if len(args) == 2 and op == 'cbz':
            word = NODES['bits'](value, 64)
            if word and (1 in word or all(bit == 0 for bit in word)):
                return int(args[-1], 16) if 1 not in word else None
        if len(args) == 3 and op in ('tbz', 'tbnz') and immediate(args[1]) == self.SHA3_BIT:
            word = NODES['bits'](value, 64)
            if word and word[self.SHA3_BIT] in (0, 1):
                return int(args[-1], 16) if word[self.SHA3_BIT] == (op == 'tbnz') else None
        raise ValueError('native Apple SHAKE takes an unverified feature branch')

    def relocated_operand(self, obj, sec, pc, next_pc, op, args):
        [(location, ref)] = obj.code_relocations(sec, pc, next_pc)
        at = pc - obj.sections[sec].address
        if location != at or next_pc != pc + 4 or ref.symbol != self.cache or ref.addend:
            raise ValueError('native Apple SHAKE feature GOT relocation target changed')
        dest = re.fullmatch(r'x([0-9]|[12][0-9]|30)', args[0])
        reg = int(dest[1]) if dest else -1
        word = obj.word(sec, at, 4)
        if (dest and op == 'adrp' and word == (0x90000000 | reg)
                and ref.kind == 'ARM64_RELOC_GOT_LOAD_PAGE21' and ref.mach_attributes == (1, 2, 1, 0)):
            return Address('Apple feature GOT')
        if (dest and op == 'ldr' and args == [args[0], f'[{args[0]}]']
                and word == (0xf9400000 | (reg << 5) | reg)
                and ref.kind == 'ARM64_RELOC_GOT_LOAD_PAGEOFF12' and ref.mach_attributes == (0, 2, 1, 0)
                and self.regs.get(args[0]) == Address('Apple feature GOT')):
            return Address('Apple feature cache')
        raise ValueError('native Apple SHAKE feature GOT instruction changed')

    def step(self, op, args, literal=None):
        if literal is not None:
            self.regs[args[0]] = literal
        else:
            super().step(op, args)

    def cut_call(self, role):
        if role == 'initialize':
            if self.regs[self.sp].offset % 16 or self.cache_reads != 1 or not self.cold or self.initializations:
                raise ValueError('native Apple SHAKE calls feature detection outside the cold path')
            self.initializations += 1
            self.return_from_call()
            self.regs['x0'] = self.feature_word(cached=False)
        elif role in ('sha3', 'neon'):
            if role == 'neon' and self.arm_read('w1') != self.lanes:
                raise ValueError('native Apple NEON SHAKE uses a different active lane count')
            super().cut_call('permute')
        else:
            super().cut_call(role)


def check_apple_runtime(objdump, path, functions):
    obj = NODES['OBJECT'](objdump.with_name('llvm-readobj'), path, 'aarch64-apple-darwin')
    decode = NODES['DECODERS']['aarch64']
    sha3 = NODES['entry'](obj, functions, '8shake2568parallel4sha37permute')
    neon = NODES['entry'](obj, functions, '8shake2568parallel4neon14permute_active')
    referenced = {ref.symbol for section in obj.relocations.values()
                  for refs in section.values() for ref in refs}
    (cache,) = [name for name in referenced if re.fullmatch(
        r'__RNvNtNtC\w*10std_detect6detect5cache5CACHE', name)]
    (initializer,) = [name for name in referenced if re.fullmatch(
        r'__RNvNtNtC\w*10std_detect6detect5cache21detect_and_initialize', name)]
    if cache in obj.symbols or initializer in obj.symbols:
        raise ValueError('native Apple SHAKE feature detector must be supplied by std_detect')
    common = {NODES['address_of'](obj, sha3): 'sha3', NODES['address_of'](obj, neon): 'neon',
              initializer: 'initialize'}
    for n in (16, 24, 32):
        header = NODES['entry'](obj, functions, f'9shake_ops4simd6headerKj{n:x}_')
        roles = {**common, NODES['address_of'](obj, header): 'header'}
        for role, marker in (('short', '5short'), ('pair', '4pair')):
            symbol = NODES['entry'](obj, functions, f'9shake_ops4simd{marker}Kj{n:x}_')
            sec, start = NODES['address_of'](obj, symbol)
            code, _ = decode(objdump, path, symbol)
            for cold in (False, True):
                for available in (False, True):
                    replay = AppleRuntimeHashReplay(obj, n, role, cache, cold, available)
                    actual = NODES['branches'](obj, code, sec, start, roles, replay,
                                               external_roles=(initializer,))
                    prefix = ('header', 'initialize') if cold else ('header',)
                    permutation = 'sha3' if available else 'neon'
                    if actual != {prefix + (permutation, 'return')}:
                        raise ValueError(f'native Apple packed {role} hash takes a different SHA-3 route')
                    if (replay.cache_reads, replay.initializations) != (1, int(cold)):
                        raise ValueError('native Apple packed hash performs a different feature probe')


def check(objdump, path, target, functions):
    if target == 'aarch64-unknown-linux-gnu' or not target.startswith(('aarch64-', 'x86_64-')):
        return
    obj = NODES['OBJECT'](objdump.with_name('llvm-readobj'), path, target)
    decode = NODES['DECODERS']['aarch64' if obj.arm else 'x86']
    backend = '4sha3' if obj.arm else '6avx512'
    permute = NODES['entry'](obj, functions, f'8shake2568parallel{backend}7permute')
    common = {NODES['address_of'](obj, permute): 'permute'}
    if obj.arm:
        cache, modes, got_roles = None, ((None, None, True),), ()
    else:
        (cache,) = [name for name in obj.symbols
                    if re.fullmatch(r'_+RN\w*6sha2563x8610has_avx5127STORAGE', name)]
        sec, off = obj.symbols[cache]
        if obj.word(sec, off, 1) != 255:
            raise ValueError('native packed hash AVX-512 cache does not start uninitialized')
        marker = '6sha2563x8610has_avx5128init_get10init_inner'
        initializer = NODES['entry'](obj, functions, marker)
        common.update({NODES['address_of'](obj, initializer): 'initialize', 'feature panic': 'feature panic'})
        modes = ((0, None, False), (1, None, True), (255, False, False), (255, True, True))
        got_roles = (marker, '8shake2568parallel6avx5127permute', '4core9panicking5panic')
    for n in (16, 24, 32):
        header = NODES['entry'](obj, functions, f'9shake_ops4simd6headerKj{n:x}_')
        roles = {**common, NODES['address_of'](obj, header): 'header'}
        wrappers = [('short', '5short'), ('pair', '4pair')]
        if obj.arm and n == 16:
            wrappers.append(('secret', '12fors_secrets'))
        for role, marker in wrappers:
            symbol = NODES['entry'](obj, functions, f'9shake_ops4simd{marker}Kj{n:x}_')
            sec, start = NODES['address_of'](obj, symbol)
            code, _ = decode(objdump, path, symbol)
            for observed, initialized, available in modes:
                replay = HashReplay(obj, n, role, cache, observed, initialized)
                actual = NODES['branches'](obj, code, sec, start, roles, replay, got_roles)
                prefix = ('header', 'initialize') if observed == 255 else ('header',)
                suffix = ('permute', 'return') if available else ('feature panic',)
                if actual != {prefix + suffix}:
                    raise ValueError(f'native packed {role} hash follows a different feature route')
                if cache and (replay.cache_reads, replay.initializations) != (1, int(observed == 255)):
                    raise ValueError('native packed hash performs a different AVX-512 probe or initialization')
