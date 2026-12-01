"""Replay scalar SHAKE FORS level and small tickets through native publication."""

from pathlib import Path
import runpy


RUNTIME = runpy.run_path(str(Path(__file__).with_name('publication_scalar_xmss.py')))
Machine, Leaf, Pointer, VectorLength, require = (
    RUNTIME[key] for key in ('Machine', 'Leaf', 'Pointer', 'VectorLength', 'require'))


class ForsReplay(Machine):
    input_bound = 'digit'

    def __init__(self, obj, width, state, params, tree, height):
        super().__init__(obj, width, state)
        self.tree, self.height = tree, height
        self.count, self.depth = params['k'], params['a']
        self.stride = self.depth + 1
        self.slot = tree*self.stride + 1 + height
        self.address = tuple(f'FORS address byte {i}' for i in range(32 if self.power else 28))

    def read_input(self, address, size, word):
        region, at = address.region, address.offset
        if region == 'job row' and (at, size) == ((4 if self.power else 12), 4):
            return self.height
        if region == 'params' and (at, size) == ((28 if self.power else 16), 4):
            return self.depth
        if region == 'FORS stride' and (at, size) == (0, word):
            return self.stride
        if region in ('digit vector', 'FORS cells') and size == word:
            if at == 2*word:
                count = self.count if region == 'digit vector' else self.count*self.stride
                return VectorLength(region, count)
            if at == word:
                return Pointer('digit data' if region == 'digit vector' else 'cell data')
        if region == 'digit data' and 'digit' in self.checked_bounds and (at, size) == (4*self.tree, 4):
            return Leaf(bits=self.depth)
        if region == 'FORS address' and 0 <= at < at+size <= len(self.address):
            return self.address[at:at+size]
        raise ValueError(f'native scalar SHAKE FORS reads outside the selected job operands: {address}, {size}')

    def bound(self, left, right):
        if (left, right) == (self.tree, VectorLength('digit vector', self.count)) and self.output is None:
            self.checked_bounds.add('digit')
        elif (left, right) == (self.slot, VectorLength('FORS cells', self.count*self.stride)):
            require(self.output is not None, 'checks the FORS output slot before producing its value')
            self.checked_bounds.add('slot')
        else:
            raise ValueError('native scalar SHAKE FORS compares a different tree or slot')

    def producer(self):
        require(self.output is None and self.checked_bounds == {'digit'}, 'calls before its digit bound')
        sibling = Leaf(self.height, 1, self.tree << (self.depth-self.height), self.depth)
        stack = self.regs[self.sp]
        if self.power:
            out, sk, index, height, seed, address = [self.regs.get(str(i)) for i in range(3, 9)]
        else:
            out, sk = self.regs['cx'], self.regs['dx']
            index, height, seed, address = [self.read(stack+i*4, 4) for i in range(4)]
            require(self.regs.get('bx') == Pointer('GOT'), 'calls without the verified i686 GOT')
        require((sk, index, height, seed) == (Pointer('secret seed'), sibling, self.height, Pointer('public seed')),
                'calls its FORS producer with different arguments')
        require(isinstance(address, Pointer) and address.region == 'stack'
                and stack.offset+(112 if self.power else 16) <= address.offset <= -len(self.address)
                and address.offset % (8 if self.power else 4) == 0
                and self.read(address, len(self.address)) == self.address,
                'calls its FORS producer with a different address')
        require(isinstance(out, Pointer) and (out.region != address.region
                or out.offset+self.width <= address.offset or address.offset+len(self.address) <= out.offset),
                'aliases its FORS producer output with its address')
        self.finish_producer(out, 16)


class LevelReplay(ForsReplay):
    def __init__(self, obj, width, state, params, tree, height, tree_reg, row_reg, active_reg):
        super().__init__(obj, width, state, params, tree, height)
        self.regs[tree_reg] = tree
        self.regs[row_reg] = Pointer('job row')
        self.regs[active_reg] = 1


def check(obj, section, code, entry_state, entry, width, calls, setters, claim, tree_reg, row, active):
    pcs = sorted(code)
    following = dict(zip(pcs, pcs[1:]))
    for params in RUNTIME['GROUP']['checked_parameter_fields']()[width]:
        for tree in range(params['k']):
            for height in range(min(params['a'], 7), params['a']):
                replay = LevelReplay(obj, width, entry_state, params, tree, height, tree_reg, row, active)
                RUNTIME['run'](replay, obj, section, code, following, entry, calls, setters, claim, entry_state)


class SmallReplay(LevelReplay):
    def __init__(self, obj, width, state, params, tree, tree_reg, row, active):
        super().__init__(obj, width, state, params, tree, min(params['a'], 7), tree_reg, row, active)
        self.zero_call = None
        self.sponge = None
        self.frame = self.regs[self.sp]
        self.absorbed = ()
        self.absorb_count = 0
        self.cutoff = self.height
        self.publication_limit = 1 + self.cutoff
        self.slot = tree*self.stride
        self.permuted = False

    def read(self, address, size):
        if (self.permuted and self.publication_count == 0 and isinstance(address, Pointer)
                and address.region == 'stack'
                and self.sponge.offset <= address.offset < self.sponge.offset+200):
            self.sponge_reads += 1
            require(self.sponge_reads <= 2*self.width, 'reads too many lanes or bytes during secret squeeze')
        return super().read(address, size)

    def read_input(self, address, size, word):
        if not self.power and address == Pointer('job row', 8) and size == 4:
            return 1
        if not self.power and address == Pointer('params', 16) and size == 1:
            return self.depth
        return super().read_input(address, size, word)

    def zero_sponge(self):
        sponge, byte, size = (self.regs.get(str(i)) for i in (3, 4, 5))
        require(self.zero_call is None and (byte, size) == (0, 208)
                and isinstance(sponge, Pointer) and sponge.region == 'stack'
                and self.regs[self.sp].offset+112 <= sponge.offset <= -size
                and sponge.offset % 8 == 0,
                'uses a different PowerPC Sponge initialization')
        self.store(sponge, size, 0)
        self.zero_call = sponge
        self.clear_volatile()

    def sponge_image(self, suffix=()):
        state = self.absorbed + suffix
        state += (0,)*(200-len(state))
        if self.power:
            state = tuple(byte for at in range(0, 200, 8) for byte in state[at:at+8][::-1])
        return state

    def absorb(self):
        stack = self.regs[self.sp]
        if self.power:
            sponge, source, size = (self.regs.get(str(i)) for i in (3, 4, 5))
            require(sponge == self.zero_call, 'absorbs into a different PowerPC Sponge')
        else:
            sponge, source, size = (self.read(stack+4*i, 4) for i in range(3))
            require(self.regs.get('bx') == Pointer('GOT'), 'absorbs without the verified i686 GOT')
        image_size = 208 if self.power else 204
        require((stack.offset+(0 if self.power else 12)) % 16 == 0
                and isinstance(sponge, Pointer) and sponge.region == 'stack'
                and stack.offset+(112 if self.power else 12) <= sponge.offset <= -image_size
                and self.absorb_count < 3, 'uses a different Sponge call frame')
        cursor_size = image_size - 200
        secret_index = Leaf(base=self.tree << self.depth, bits=self.depth)
        if self.absorb_count == 0:
            index = (self.regs.get('28') if self.power else
                     self.read(self.frame+0x7c, 4) if self.width == 16 else
                     self.regs['di' if self.width == 24 else 'bp'])
            require('digit' in self.checked_bounds and index == secret_index,
                    'forms a different FORS secret index')
            require((source, size) == (Pointer('public seed'), self.width)
                    and self.read(sponge, image_size) == 0,
                    'passes a different seed or Sponge image to the first absorb')
            self.sponge = sponge
            message = tuple(f'public seed byte {i}' for i in range(size))
        else:
            require(sponge == self.sponge and self.read(sponge, 200) == self.sponge_image()
                    and self.read(sponge+200, cursor_size) == len(self.absorbed),
                    'changes the Sponge state or cursor between absorbs')
            if self.absorb_count == 1:
                require(size == 32 and isinstance(source, Pointer) and source.region == 'stack'
                        and (source.offset+size <= sponge.offset or sponge.offset+image_size <= source.offset),
                        'passes an invalid FORS PRF address buffer')
                def be_bytes(start, stop):
                    octets = self.address[start:stop]
                    return octets if self.power else octets[::-1]
                message = (be_bytes(8, 12) + (0,)*4 + be_bytes(0, 8) + (0, 0, 0, 6)
                           + be_bytes(16, 20) + (0,)*4 + secret_index.octets(4, 'big'))
                require(self.read(source, size) == message, 'serializes a different FORS PRF address')
            else:
                require((source, size) == (Pointer('secret seed'), self.width),
                        'absorbs a different FORS secret seed')
                message = tuple(f'secret seed byte {i}' for i in range(size))
        self.absorbed += message
        self.absorb_count += 1
        self.store(sponge, 200, self.sponge_image())
        self.store(sponge+200, cursor_size, len(self.absorbed))
        self.clear_volatile()

    def bound(self, left, right):
        if self.absorb_count == 3 and (left, right) == (len(self.absorbed), 200):
            self.checked_bounds.add('sponge')
        else:
            super().bound(left, right)

    def permute(self):
        abi = '3' if self.power else 'cx'
        cursor_size = 8 if self.power else 4
        suffix = (0x1f,) + (0,)*(134-len(self.absorbed)) + (0x80,)
        require(not self.permuted and self.absorb_count == 3 and 'sponge' in self.checked_bounds,
                'permutes without checking the Sponge cursor')
        require(self.regs.get(abi) == self.sponge, 'calls Keccak with a different Sponge pointer')
        stack = self.regs[self.sp]
        require((stack.offset+(0 if self.power else 12)) % 16 == 0
                and (self.power or self.regs.get('bx') == Pointer('GOT')),
                'calls Keccak without the verified aligned frame and ABI context')
        require(self.read(self.sponge+200, cursor_size) == len(self.absorbed),
                'changes the Sponge cursor before Keccak')
        actual, expected = self.read(self.sponge, 200), self.sponge_image(suffix)
        require(actual == expected, 'calls Keccak with different padded Sponge bytes')
        image = tuple(f'permuted Sponge byte {i}' for i in range(200))
        self.digest = image[:self.width]
        if self.power:
            image = tuple(byte for at in range(0, 200, 8) for byte in image[at:at+8][::-1])
        self.store(self.sponge, 200, image)
        self.output = self.sponge
        self.permuted = True
        self.checked_bounds.remove('sponge')
        self.clear_volatile()

    def producer(self):
        require(self.permuted and 1 <= self.publication_count < self.publication_limit,
                'calls a FORS producer outside the small authentication range')
        super().producer()

    def publish(self):
        super().publish()
        self.height = self.publication_count-1
        self.slot += 1
        self.digest = tuple(f'FORS height {self.height} digest byte {i}' for i in range(self.width))
        self.output = None
        self.checked_bounds = {'digit'}
        self.flag_read = self.acquire = self.published = self.completion_branch = False


def check_small(obj, section, code, states, entry, width, first_absorbs, tree_reg, row, active,
                             level_calls, setters, claim):
    (absorb,) = first_absorbs
    pcs = sorted(code)
    following = dict(zip(pcs, pcs[1:]))
    power = obj.order == 'big'

    def relocation(pc):
        stop = following.get(pc, pc + (4 if obj.order == 'big' else 5))
        offset = pc - obj.sections[section].address
        return tuple((at-offset, ref) for at, ref in obj.code_relocations(section, pc, stop))

    target = relocation(absorb)
    call_op = code[absorb][0]
    calls = [pc for pc, (op, _) in code.items() if op == call_op]
    absorbs = [pc for pc in calls if relocation(pc) == target]
    require(len(absorbs) == 3 and absorbs[0] == absorb, 'links a different number of Sponge absorbs')
    markers = [name for name in obj.symbols if name.startswith('_R') and '7prehash21keccak_f1600_portable' in name]
    (keccak,) = markers
    if power:
        opd, offset = obj.symbols[keccak]
        require(opd == obj.symbols['.opd'][0]
                and [(ref.kind, ref.symbol, ref.addend) for ref in obj.relocations[opd][offset]]
                == [('R_PPC64_ADDR64', '.text.' + keccak, 0)]
                and [(ref.kind, ref.addend) for ref in obj.relocations[opd][offset+8]]
                == [('R_PPC64_TOC', 0)], 'links a different portable Keccak descriptor')
        expected = (0, 'R_PPC64_REL24', '.opd', offset)
    else:
        expected = (1, 'R_386_PC32', '.text.' + keccak, 0)
        require(obj.symbols[keccak] == obj.symbols['.text.' + keccak],
                'links a different i686 portable Keccak body')

    permutations = [pc for pc in calls if tuple((delta, ref.kind, ref.symbol, ref.addend)
                                                for delta, ref in relocation(pc)) == (expected,)]
    require(permutations and absorbs[-1] < permutations[0], 'changes the portable permutation entry')
    permutation = permutations[0]
    (level_call,) = level_calls
    (auth_call,) = [pc for pc in calls if pc != level_call and relocation(pc) == relocation(level_call)]
    for pc in (*absorbs, permutation, auth_call):
        if power:
            require(obj.word(section, pc, 4) == 0x48000001, 'uses a different Sponge branch encoding')
        else:
            require(following[pc] == pc+5 and obj.word(section, pc, 1) == 0xe8
                    and obj.word(section, pc+1, 4, signed=True) == -4,
                    'uses a different Sponge call encoding')
    memset = {pc for pc, (op, _) in code.items() if op == 'bl' and
              tuple((ref.kind, ref.symbol, ref.addend) for _, ref in
                    obj.code_relocations(section, pc, pc+4)) == (('R_PPC64_REL24', 'memset', 0),)}
    entry_state = states[entry]
    for params in RUNTIME['GROUP']['checked_parameter_fields']()[width]:
        for tree in range(params['k']):
            replay = SmallReplay(obj, width, entry_state, params, tree, tree_reg, row, active)
            RUNTIME['run'](replay, obj, section, code, following, entry, {auth_call}, setters, claim,
                           entry_state, memset=memset, absorbs=absorbs, permutation=permutation)
