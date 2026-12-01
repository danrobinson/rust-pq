"""Replay release packed SHAKE headers and hash wrappers over arbitrary input bits."""

import re


REG = r'%[\w.-]+'
TYPE = r'(?:i\d+|<\d+ x i\d+>)'
VALUE = rf'(?:{REG}|-?\d+|poison|splat \(i\d+ -?\d+\))'
PTR = rf'ptr [^,]*?({REG})'


def shape(kind):
    return tuple(map(int, re.findall(r'\d+', kind))) if kind.startswith('<') else (1, int(kind[1:]))


def bits(number, width):
    return tuple((number >> bit) & 1 for bit in range(width))


def number(value):
    if any(bit not in (0, 1) for bit in value):
        raise ValueError('packed SHAKE header uses a symbolic control or address operand')
    return sum(bit << i for i, bit in enumerate(value))


def reverse_bytes(word):
    return tuple(bit for byte in range(len(word) - 8, -1, -8) for bit in word[byte:byte + 8])


class BitReplay:
    def __init__(self, blocks):
        self.blocks = blocks
        self.memory = {}
        self.values = {}
        self.pointers = {}
        self.readonly = set()
        self.alignments = {}
        self.live = set()
        self.locals = set()
        self.next_bit = 2

    def fresh(self, count):
        # Distinct symbolic bits encode arbitrary, independent bytes at each input offset.
        first = self.next_bit
        self.next_bit += count
        return tuple(range(first, self.next_bit))

    def allocate(self, root, size, align, *, readonly=False):
        self.pointers[root] = (root, 0)
        self.alignments[root] = align
        self.live.add(root)
        self.memory[root] = self.fresh(size * 8) if readonly else (None,) * (size * 8)
        if readonly:
            self.readonly.add(root)
        return self.memory[root]

    def operand(self, token, kind):
        lanes, width = shape(kind)
        if token == 'poison':
            return (None,) * (lanes * width)
        splat = re.fullmatch(r'splat \(i(\d+) (-?\d+)\)', token)
        if splat:
            if int(splat[1]) != width or not kind.startswith('<'):
                raise ValueError('bad splat type in packed SHAKE header')
            return bits(int(splat[2]), width) * lanes
        value = self.values[token] if token.startswith('%') else bits(int(token), width)
        if len(value) != lanes * width:
            raise ValueError('packed SHAKE header operand extent differs from its type')
        return value

    def interval(self, pointer, count):
        root, offset = self.pointers[pointer]
        if offset < 0 or offset + count > len(self.memory[root]) // 8:
            raise ValueError('packed SHAKE header accesses memory outside its typed input or local')
        return root, offset * 8

    def access(self, pointer, count, align):
        root, start = self.interval(pointer, count)
        if root not in self.live or self.alignments[root] % align or (start // 8) % align:
            raise ValueError('packed SHAKE header accesses dead or misaligned memory')
        return root, start

    def load(self, pointer, count, align=1):
        root, start = self.access(pointer, count, align)
        value = self.memory[root][start:start + count * 8]
        if None in value:
            raise ValueError('packed SHAKE header loads uninitialized memory')
        return value

    def store(self, pointer, value, align=1):
        root, start = self.access(pointer, len(value) // 8, align)
        if root in self.readonly or None in value:
            raise ValueError('packed SHAKE header writes read-only memory or a poison value')
        memory = self.memory[root]
        self.memory[root] = memory[:start] + value + memory[start + len(value):]

    def binary(self, op, flags, kind, left, right):
        count, width = shape(kind)
        left = self.operand(left, kind)
        right = self.operand(right, kind)
        result = []
        for start in range(0, count * width, width):
            a, b = left[start:start + width], right[start:start + width]
            if op in ('and', 'or'):
                for x, y in zip(a, b):
                    if None in (x, y) or 'disjoint' in flags and x != 0 and y != 0:
                        raise ValueError('undefined bitwise operation in packed SHAKE header')
                    if op == 'and' and (x == 0 or y == 0):
                        result.append(0)
                    elif op == 'or' and (x == 1 or y == 1):
                        result.append(1)
                    elif x == y or y == (1 if op == 'and' else 0):
                        result.append(x)
                    elif x == (1 if op == 'and' else 0):
                        result.append(y)
                    else:
                        raise ValueError('unsupported combination of independent input bits')
            elif op == 'add':
                lhs, rhs = number(a), number(b)
                total = lhs + rhs
                if 'nuw' in flags and total >= 1 << width:
                    raise ValueError('packed SHAKE header addition violates nuw')
                if 'nsw' in flags and a[-1] == b[-1] and ((total >> (width - 1)) & 1) != a[-1]:
                    raise ValueError('packed SHAKE header addition violates nsw')
                result.extend(bits(total, width))
            else:
                shift = number(b)
                if shift >= width:
                    raise ValueError('packed SHAKE header shift is undefined')
                if op == 'shl':
                    if 'nuw' in flags and any(a[width - shift:]):
                        raise ValueError('packed SHAKE header shift violates nuw')
                    if 'nsw' in flags and any(bit != a[-1] for bit in a[width - shift - 1:]):
                        raise ValueError('packed SHAKE header shift violates nsw')
                    result.extend((0,) * shift + a[:width - shift])
                else:
                    result.extend(a[shift:] + (0,) * shift)
        return tuple(result)

    def instruction(self, line):
        assignment = re.fullmatch(rf'({REG}) = (.*)', line)
        lhs, rhs = assignment.groups() if assignment else (None, line)
        local = re.fullmatch(r'alloca \[(\d+) x i8\], align (\d+)', rhs)
        if local:
            self.allocate(lhs, int(local[1]), int(local[2]))
            self.locals.add(lhs)
            return
        gep = re.fullmatch(rf'getelementptr inbounds nuw (i8|\[(\d+) x i8\]), ptr ({REG}), i64 ({REG}|\d+)', rhs)
        if gep:
            root, offset = self.pointers[gep[3]]
            at = offset + int(gep[2] or 1) * number(self.operand(gep[4], 'i64'))
            self.pointers[lhs] = (root, at)
            self.interval(lhs, 0)
            return
        load = re.fullmatch(rf'load ({TYPE}), ptr ({REG}), align (\d+)', rhs)
        if load:
            count, width = shape(load[1])
            self.values[lhs] = self.load(load[2], count * width // 8, int(load[3]))
            return
        store = re.fullmatch(rf'store ({TYPE}) ({VALUE}), ptr ({REG}), align (\d+)', rhs)
        if store:
            self.store(store[3], self.operand(store[2], store[1]), int(store[4]))
            return
        if lhs is None:
            self.call(rhs)
        else:
            self.values[lhs] = self.compute(rhs)

    def compute(self, rhs):
        op = re.fullmatch(rf'(shl|lshr|and|or|add)((?: (?:nuw|nsw|disjoint))*) ({TYPE}) ({VALUE}), ({VALUE})', rhs)
        if op:
            return self.binary(*op.groups())
        swap = re.fullmatch(rf'(?:tail )?call ({TYPE}) @llvm\.bswap\.(\w+)\(\1 ({REG})\)', rhs)
        if swap:
            count, width = shape(swap[1])
            suffix = f'v{count}i{width}' if swap[1].startswith('<') else f'i{width}'
            if swap[2] != suffix or width not in (32, 64):
                raise ValueError('packed SHAKE header uses a different byte-swap intrinsic')
            source = self.operand(swap[3], swap[1])
            return tuple(bit for lane in range(count)
                         for bit in reverse_bytes(source[lane * width:(lane + 1) * width]))
        extend = re.fullmatch(rf'zext( nneg)? ({TYPE}) ({REG}) to ({TYPE})', rhs)
        if extend:
            count, width = shape(extend[2])
            out_count, out_width = shape(extend[4])
            if out_count != count or out_width <= width:
                raise ValueError('packed SHAKE header uses an invalid zero extension')
            source = self.operand(extend[3], extend[2])
            words = [source[lane * width:(lane + 1) * width] for lane in range(count)]
            if extend[1] and any(word[-1] != 0 for word in words):
                raise ValueError('packed SHAKE header extension violates nneg')
            return tuple(bit for word in words for bit in word + (0,) * (out_width - width))
        insert = re.fullmatch(rf'insertelement (<\d+ x i(\d+)>) ({REG}|poison), i\2 ({REG}), i64 (\d+)', rhs)
        if insert:
            count, width = shape(insert[1])
            lane = int(insert[5])
            if lane >= count:
                raise ValueError('packed SHAKE header inserts outside a vector')
            value = self.operand(insert[3], insert[1])
            return value[:lane * width] + self.operand(insert[4], f'i{width}') + value[(lane + 1) * width:]
        shuffle = re.fullmatch(
            rf'shufflevector (<\d+ x i\d+>) ({REG}), \1 ({REG}|poison), '
            r'<(\d+) x i32> (zeroinitializer|<i32 \d+(?:, i32 \d+)*>)', rhs)
        if shuffle:
            count, width = shape(shuffle[1])
            lanes = [int(n) for n in re.findall(r'i32 (\d+)', shuffle[5])]
            if shuffle[5] == 'zeroinitializer':
                lanes = [0] * int(shuffle[4])
            if len(lanes) != int(shuffle[4]) or any(lane >= 2 * count for lane in lanes):
                raise ValueError('packed SHAKE header uses an invalid vector shuffle')
            value = self.operand(shuffle[2], shuffle[1]) + self.operand(shuffle[3], shuffle[1])
            return tuple(bit for lane in lanes for bit in value[lane * width:(lane + 1) * width])
        extract = re.fullmatch(rf'extractelement (<\d+ x i\d+>) ({REG}), i64 (\d+)', rhs)
        if extract:
            count, width = shape(extract[1])
            lane = int(extract[3])
            if lane >= count:
                raise ValueError('packed SHAKE helper extracts outside a vector')
            return self.operand(extract[2], extract[1])[lane * width:(lane + 1) * width]
        compare = re.fullmatch(rf'icmp eq (i32|i64) ({REG}), (\d+)', rhs)
        if compare:
            return (int(number(self.operand(compare[2], compare[1])) == int(compare[3])),)
        raise ValueError(f'unrecognized packed SHAKE header expression: {rhs}')

    def call(self, line):
        if re.fullmatch(r'(?:tail )?call void @llvm\.experimental\.noalias\.scope\.decl\(metadata !\d+\)', line):
            return
        lifetime = re.fullmatch(rf'call void @llvm\.lifetime\.(start|end)\.p0\({PTR}\)', line)
        if lifetime:
            root, offset = self.pointers[lifetime[2]]
            if offset != 0 or root not in self.locals:
                raise ValueError('packed SHAKE header lifetime marker is outside a local allocation')
            if lifetime[1] == 'start':
                self.live.add(root)
                self.memory[root] = (None,) * len(self.memory[root])
            else:
                self.live.remove(root)
            return
        copy = re.fullmatch(rf'call void @llvm\.memcpy\.p0\.p0\.i64\({PTR}, {PTR}, i64 (\d+), i1 false\)', line)
        if copy:
            dest, source, size = copy.groups()
            if self.pointers[dest][0] == self.pointers[source][0]:
                raise ValueError('packed SHAKE header memcpy aliases its input')
            self.store(dest, self.load(source, int(size)))
            return
        fill = re.fullmatch(rf'call void @llvm\.memset\.p0\.i64\({PTR}, i8 (\d+), i64 (\d+), i1 false\)', line)
        if fill:
            self.store(fill[1], bits(int(fill[2]), 8) * int(fill[3]))
            return
        pattern = re.fullmatch(rf'call void @llvm\.experimental\.memset\.pattern\.p0\.i64\.i64'
                               rf'\({PTR}, i64 (\d+), i64 (\d+), i1 false\)', line)
        if pattern:
            self.store(pattern[1], bits(int(pattern[2]), 64) * int(pattern[3]))
            return
        raise ValueError(f'unrecognized packed SHAKE header instruction: {line}')

    def run(self):
        block = 'start'
        previous = None
        for _ in range(25):
            lines = self.blocks[block]
            term = lines[-1]
            if term == ']':
                (start,) = [index for index, line in enumerate(lines) if line.startswith('switch ')]
                term = ' '.join(lines[start:])
                lines = lines[:start]
            else:
                lines = lines[:-1]
            for line in lines:
                phi = re.fullmatch(rf'({REG}) = phi i64 (.*)', line)
                if phi:
                    entries = re.findall(rf'\[ ({REG}|\d+), %([\w.-]+) \]', phi[2])
                    incoming, = [value for value, parent in entries if parent == previous]
                    self.values[phi[1]] = self.operand(incoming, 'i64')
                else:
                    self.instruction(line)
            if term in ('ret void', 'unreachable'):
                return term
            jump = re.fullmatch(r'br label %([\w.-]+)', term)
            branch = re.fullmatch(rf'br i1 ({REG}), label %([\w.-]+), label %([\w.-]+)', term)
            previous = block
            if jump:
                block = jump[1]
            elif branch:
                block = branch[2 if number(self.operand(branch[1], 'i1')) else 3]
            else:
                block = self.switch(term)
        raise ValueError('packed SHAKE helper did not exit within its loop budget')

    def switch(self, term):
        raise ValueError(f'unrecognized packed SHAKE helper control: {term}')


def address_bytes(addr):
    # Rust's in-memory field order is tree, layer, type, keypair, word2, word3.
    bytes_at = (11, 10, 9, 8, None, None, None, None, 7, 6, 5, 4, 3, 2, 1, 0,
                15, 14, 13, 12, 19, 18, 17, 16, 23, 22, 21, 20, 27, 26, 25, 24)
    return tuple(bit for byte in bytes_at
                 for bit in ((0,) * 8 if byte is None else addr[byte * 8:byte * 8 + 8]))


def padded_state(prefixes, size):
    state = []
    for row in range(25):
        for prefix in prefixes:
            word = prefix[row * 64:(row + 1) * 64] or bits(0, 64)
            if row == size // 8:
                word = bits(31, 64)
            if row == 16:
                word = word[:-1] + (1,)
            state.extend(word)
    return tuple(state)


def check_state(actual, expected, n, size, lanes, role):
    for row in range(25):
        for lane in range(lanes):
            at = (row * lanes + lane) * 64
            if actual[at:at + 64] != expected[at:at + 64]:
                raise ValueError(f'packed SHAKE {role} N={n}, size={size}, lane={lane}, row={row} differs')


def check_header(blocks, arguments, n, lanes):
    out, seed, addresses, extent = arguments
    for size in (n + 32, 2 * n + 32, 3 * n + 32):
        replay = BitReplay(blocks)
        replay.allocate(out, 25 * lanes * 8, 8)
        public = replay.allocate(seed, n, 1, readonly=True)
        addr = replay.allocate(addresses, lanes * 32, 8, readonly=True)
        replay.values[extent] = bits(size, 64)
        if replay.run() != 'ret void':
            raise ValueError('packed SHAKE header does not return')
        prefixes = [public + address_bytes(addr[lane * 256:(lane + 1) * 256]) for lane in range(lanes)]
        check_state(replay.memory[out], padded_state(prefixes, size), n, size, lanes, 'header')


class HashReplay(BitReplay):
    def __init__(self, blocks, n, header, permute, features, size):
        super().__init__(blocks)
        self.n = n
        self.header = header
        self.permute = permute
        self.features = features
        self.size = size
        self.expected = None
        self.flag_reads = 0
        self.initializations = 0
        self.headers = 0
        self.digest = None
        self.panicked = False

    def compute(self, rhs):
        if self.features is not None:
            storage, initializer, flag, init = self.features
            if rhs == f'load atomic i8, ptr @{storage} monotonic, align 1':
                self.flag_reads += 1
                return bits(flag, 8)
            if rhs == f'tail call noundef zeroext i1 @{initializer}()':
                if self.flag_reads != 1 or flag != 255 or init is None:
                    raise ValueError('packed SHAKE AVX-512 initializer runs without an uninitialized observation')
                self.initializations += 1
                return (int(init),)
        return super().compute(rhs)

    def call(self, line):
        header = re.fullmatch(rf'call fastcc void @{re.escape(self.header)}\({PTR}, {PTR}, {PTR}, i64 noundef (\d+)\)',
                              re.sub(r'captures\([^)]*\)', '', line))
        if header:
            if self.headers or int(header[4]) != self.size:
                raise ValueError('packed SHAKE helper uses a different header extent or calls it twice')
            self.headers += 1
            state, seed, address = header.groups()[:3]
            public = self.load(seed, self.n)
            root, start = self.access(address, 8 * 32, 8)
            addr = self.memory[root][start:start + 8 * 256]
            prefixes = [public + address_bytes(addr[lane * 256:(lane + 1) * 256]) for lane in range(8)]
            self.store(state, padded_state(prefixes, self.size), 8)
            return
        permute = re.fullmatch(rf'call void @{re.escape(self.permute)}\({PTR}\)', line)
        if permute:
            if self.headers != 1 or self.digest is not None or self.panicked:
                raise ValueError('packed SHAKE permutation is out of sequence')
            ptr = permute[1]
            check_state(self.load(ptr, 1600, 8), self.expected, self.n, self.size, 8, 'hash input')
            # The permutation contract supplies arbitrary result words. Readback must keep their positions.
            post = self.fresh(25 * 8 * 64)
            self.store(ptr, post, 8)
            self.digest = tuple(bit for lane in range(8) for row in range(self.n // 8)
                                for bit in post[(row * 8 + lane) * 64:(row * 8 + lane + 1) * 64])
            return
        if self.features is not None and re.fullmatch(r'tail call void @[\w.]*4core9panicking5panic\(.*\) #\d+', line):
            if self.digest is not None or self.panicked:
                raise ValueError('packed SHAKE unsupported-feature path reaches a permutation or second panic')
            self.panicked = True
            return
        super().call(line)

    def switch(self, term):
        match = re.fullmatch(rf'switch i8 ({REG}), label %([\w.-]+) \[ ((?:i8 -?\d+, label %[\w.-]+ )*)\]', term)
        if not match:
            return super().switch(term)
        cases = {}
        for value, label in re.findall(r'i8 (-?\d+), label %([\w.-]+)', match[3]):
            key = int(value) % 256
            if key in cases:
                raise ValueError('packed SHAKE feature switch has a duplicate case')
            cases[key] = label
        return cases.get(number(self.operand(match[1], 'i8')), match[2])


def check_hash(blocks, arguments, n, role, header, permute, probe_symbols):
    modes = ((1, None, True), (0, None, False), (255, True, True), (255, False, False)) if probe_symbols else (
        (None, None, True),)
    size = (3 if role == 'pair' else 2) * n + 32
    for flag, init, available in modes:
        features = (*probe_symbols, flag, init) if probe_symbols else None
        replay = HashReplay(blocks, n, header, permute, features, size)
        output = arguments[0]
        replay.allocate(output, 8 * n, 1)
        if role == 'fors_secrets':
            _, sk, seed, address, indices = arguments
            secret = replay.allocate(sk, n, 1, readonly=True)
            public = replay.allocate(seed, n, 1, readonly=True)
            base = replay.allocate(address, 32, 8, readonly=True)
            ids = replay.allocate(indices, 8 * 4, 4, readonly=True)
            # The secret helper sets the domain, retains the key pair and clears the height.
            records = [base[:96] + bits(6, 32) + base[128:160] + bits(0, 32) + ids[i * 32:(i + 1) * 32]
                       for i in range(8)]
            prefixes = [public + address_bytes(record) + secret for record in records]
        else:
            _, seed, address, *values = arguments
            public = replay.allocate(seed, n, 1, readonly=True)
            addr = replay.allocate(address, 8 * 32, 8, readonly=True)
            inputs = [replay.allocate(reg, 8 * n, 1, readonly=True) for reg in values]
            prefixes = [public + address_bytes(addr[i * 256:(i + 1) * 256])
                        + tuple(bit for src in inputs for bit in src[i * n * 8:(i + 1) * n * 8])
                        for i in range(8)]
        replay.expected = padded_state(prefixes, size)
        terminal = replay.run()
        if features and (replay.flag_reads, replay.initializations) != (1, int(flag == 255)):
            raise ValueError('packed SHAKE feature dispatch performs a different read or initialization')
        if available:
            if terminal != 'ret void' or replay.panicked or replay.digest is None or replay.memory[output] != replay.digest:
                raise ValueError(f'packed SHAKE {role} returns a different digest byte or lane')
        elif (terminal != 'unreachable' or not replay.panicked or replay.digest is not None
              or replay.memory[output] != (None,) * (8 * n * 8)):
            raise ValueError(f'packed SHAKE {role} enters the hash without AVX-512')
