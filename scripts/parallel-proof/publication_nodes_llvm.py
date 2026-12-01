"""Replay a packed FORS node at each reachable height with recursive calls cut."""

import re
import runpy
from pathlib import Path


SHAKE = runpy.run_path(str(Path(__file__).with_name('publication_header_llvm.py')))
BitReplay = SHAKE['BitReplay']
bits = SHAKE['bits']
address_bytes = SHAKE['address_bytes']
padded_state = SHAKE['padded_state']
REG = SHAKE['REG']
PTR = SHAKE['PTR']


def lane_words(vector, word):
    return [vector[start:start + word] for start in range(0, len(vector), word)]


def expected_messages(seed, addresses, values, n):
    lanes = len(addresses)
    width = 8 * n
    return [seed + address_bytes(addresses[lane])
            + tuple(bit for source in values for bit in source[lane * width:(lane + 1) * width])
            for lane in range(lanes)]


class NodeReplay(BitReplay):
    def __init__(self, blocks, arguments, n, lanes, symbols, height):
        super().__init__(blocks)
        self.n, self.lanes, self.symbols, self.height = n, lanes, symbols, height
        self.width = lanes * n
        self.output, *sk, seed, addr, indices, level = arguments
        self.allocate(self.output, self.width, 1)
        if len(sk) == 2:
            self.secret = self.fresh(n * 8)
            lo, hi = sk
            self.values[lo], self.values[hi] = lane_words(self.secret, 64)
        else:
            self.secret = self.allocate(sk[0], n, 1, readonly=True)
        self.public = self.allocate(seed, n, 1, readonly=True)
        self.context = self.allocate(addr, 32, 8, readonly=True)
        self.indices = self.allocate(indices, lanes * 4, 4, readonly=True)
        self.values[level] = bits(height, 32)
        self.result = self.fresh(self.width * 8)

        indices = lane_words(self.indices, 32)
        self.parent_addresses = [self.context[:160] + bits(height, 32) + index for index in indices]
        self.secret_addresses = [
            self.context[:96] + bits(6, 32) + self.context[128:160] + bits(0, 32) + index
            for index in indices
        ]
        self.secret_lanes = self.secret * lanes
        self.leaf_secrets = self.fresh(self.width * 8)
        self.children = [self.fresh(self.width * 8), self.fresh(self.width * 8)]
        self.steps = ['left', 'right', 'pair'] if height else ['secret', 'leaf']
        self.pending_header = None
        self.completed = 0

    def next_step(self):
        if self.completed == len(self.steps):
            raise ValueError('packed FORS node makes an extra hash or recursive call')
        return self.steps[self.completed]

    def address_records(self, pointer):
        # The last four bytes of each Rust address are padding.
        root, start = self.access(pointer, self.lanes * 32, 8)
        return lane_words(self.memory[root][start:start + self.lanes * 256], 256)

    def hash_spec(self, step):
        if step == 'secret':
            return self.secret_addresses, [self.secret_lanes], self.leaf_secrets
        if step == 'leaf':
            return self.parent_addresses, [self.leaf_secrets], self.result
        if step == 'pair':
            return self.parent_addresses, self.children, self.result
        raise ValueError('packed FORS node hashes before obtaining both children')

    def recursive(self, params, step):
        args = re.findall(rf'(ptr|i64|i32) (?:[^,]* )?({REG})(?=,|$)', params)
        expected = ('ptr', 'i64', 'i64', 'ptr', 'ptr', 'ptr', 'i32') if len(args) == 7 else (
            'ptr', 'ptr', 'ptr', 'ptr', 'ptr', 'i32')
        if step not in ('left', 'right') or tuple(kind for kind, _ in args) != expected:
            raise ValueError('packed FORS node recurses in a different order or with a different ABI')
        if (len(args) == 7) != (self.lanes == 3 and self.n == 16):
            raise ValueError('packed FORS recursive secret seed uses a different ABI')
        output, *secret, seed, address, indices, height = [name for _, name in args]
        sk = self.secret_operand(secret)
        right = int(step == 'right')
        required = tuple(bit for word in lane_words(self.indices, 32) for bit in (right,) + word[:31])
        if self.load(indices, self.lanes * 4, 4) != required:
            raise ValueError(f'packed FORS node uses a different {step} child index')
        if self.operand(height, 'i32') != bits(self.height - 1, 32):
            raise ValueError('packed FORS node does not recurse at the preceding height')
        self.check_context(output, sk, seed, address, indices, secret)
        self.store(output, self.children[right])

    def secret_operand(self, operands):
        if len(operands) == 1:
            return self.load(operands[0], self.n)
        return tuple(bit for reg in operands for bit in self.operand(reg, 'i64'))

    def check_context(self, output, secret, seed, address, indices, secret_operands):
        if secret != self.secret or self.load(seed, self.n) != self.public:
            raise ValueError('packed FORS node forwards a different secret or public seed')
        if self.load(address, 28, 8) != self.context[:224]:
            raise ValueError('packed FORS node forwards a different base address')
        out_root = self.pointers[output][0]
        operands = [seed, address, indices]
        if len(secret_operands) == 1:
            operands.extend(secret_operands)
        if out_root in {self.pointers[argument][0] for argument in operands}:
            raise ValueError('packed FORS node aliases its inputs and output')

    def call(self, line):
        call = re.fullmatch(r'(?:tail )?call (fastcc )?void @([\w.]+)\((.*)\)', line)
        if not call or call[2] not in self.symbols:
            return super().call(line)
        step = self.next_step()
        role = self.symbols[call[2]]
        if (call[1] is None) != (role == 'permute'):
            raise ValueError('packed FORS node call convention changed')
        params = re.sub(r'captures\([^)]*\)', '', call[3])
        regs = re.findall(rf'{PTR}(?=,|$)', params)
        if role == 'node':
            self.recursive(params, step)
        elif role == 'fors_secrets':
            if step != 'secret' or len(regs) != 5:
                raise ValueError('packed FORS node uses its secret helper out of order')
            out, sk, seed, addr, indices = regs
            self.check_context(out, self.secret_operand([sk]), seed, addr, indices, [sk])
            if self.load(indices, self.lanes * 4, 4) != self.indices:
                raise ValueError('packed FORS leaf secret call uses different lane indices')
            self.store(out, self.leaf_secrets)
        elif role in ('short', 'pair'):
            addresses, inputs, digest = self.hash_spec(step)
            if (role == 'pair') != (step == 'pair') or len(regs) != len(inputs) + 3:
                raise ValueError('packed FORS node calls a different hash')
            out, seed, addr, *values = regs
            actual = expected_messages(self.load(seed, self.n), self.address_records(addr),
                                       [self.load(reg, self.width) for reg in values], self.n)
            if actual != expected_messages(self.public, addresses, inputs, self.n):
                raise ValueError(f'packed FORS node passes different {step} hash inputs')
            if self.pointers[out][0] in {self.pointers[reg][0] for reg in regs[1:]}:
                raise ValueError('packed FORS hash output aliases an input')
            self.store(out, digest)
        elif role == 'header':
            _, values, _ = self.hash_spec(step)
            size = (len(values) + 1) * self.n + 32
            if self.pending_header is not None or len(regs) != 3 or not params.endswith(f', i64 noundef {size}'):
                raise ValueError('packed FORS inline hash uses a different header extent')
            state, seed, address = regs
            self.pending_header = self.pointers[state]
            prefix = expected_messages(self.load(seed, self.n), self.address_records(address), [], self.n)
            self.store(state, padded_state(prefix, size), 8)
            return
        else:
            if len(regs) != 1 or self.pending_header != self.pointers[regs[0]]:
                raise ValueError('packed FORS inline hash permutes a different state')
            state = regs[0]
            addresses, inputs, digest = self.hash_spec(step)
            size = (len(inputs) + 1) * self.n + 32
            want = padded_state(expected_messages(self.public, addresses, inputs, self.n), size)
            SHAKE['check_state'](self.load(state, self.lanes * 25 * 8, 8), want, self.n, size,
                                 self.lanes, f'FORS {step} hash input')
            # Independent words expose any wrong row or lane during inline readback.
            tail = self.fresh(self.lanes * (25 - self.n // 8) * 64)
            post = tuple(bit for row in range(self.n // 8) for lane in range(self.lanes)
                         for bit in digest[lane * self.n * 8 + row * 64:lane * self.n * 8 + (row + 1) * 64])
            self.store(state, post + tail, 8)
            self.pending_header = None
        self.completed += 1


def check_nodes(blocks, arguments, n, lanes, symbols):
    for height in range(15):
        replay = NodeReplay(blocks, arguments, n, lanes, symbols, height)
        if (replay.run() != 'ret void' or replay.completed != len(replay.steps)
                or replay.pending_header is not None or replay.memory[replay.output] != replay.result):
            raise ValueError(f'packed FORS node N={n}, height={height} returns a different digest or skips a step')
