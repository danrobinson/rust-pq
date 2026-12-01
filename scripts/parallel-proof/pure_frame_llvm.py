"""Replay short SHA-2 message framing over the full accepted length range."""

from dataclasses import dataclass
import re


REG = r'%[\w.-]+'
LABEL = r'[\w.-]+'
VAL = rf'(?:{REG}|-?\d+|null)'


@dataclass(frozen=True)
class Length:
    constant: int = 0
    context: int = 0
    message: int = 0

    def __add__(self, other):
        return Length(self.constant + other.constant, self.context + other.context,
                      self.message + other.message)

    def __sub__(self, other):
        return Length(self.constant - other.constant, self.context - other.context,
                      self.message - other.message)

    def bounds(self, contexts, messages):
        # A linear expression reaches its extrema at corners of the length ranges.
        values = [self.constant + self.context*c + self.message*m for c in contexts for m in messages]
        return min(values), max(values)


@dataclass(frozen=True)
class Address:
    region: str
    offset: Length = Length()


def check(fn):
    for contexts in ((0, 0), (1, 255)):
        for messages in ((0, 0), (1, 1023)):
            replay(fn, contexts, messages)


def replay(fn, contexts, messages):
    word, align = fn.word, fn.align
    max_signed = (1 << (8*align - 1)) - 1
    ctx = Length(context=1)
    msg = Length(message=1)
    frame_size = Length(2) + ctx + msg
    frame, out = Address('frame'), Address('result')
    regs = {'%ctx.0': Address('context'), '%m.0': Address('message'), '%_0': out,
            '%ctx.1': ctx, '%m.1': msg}
    fields = {}
    result = None
    writes = []
    current, previous = 'start', None
    local = None
    live = False
    allocated = False

    def get(token):
        if token == 'null':
            return None
        return regs[token] if token.startswith('%') else Length(int(token))

    def limits(value):
        return value.bounds(contexts, messages)

    def require(ok, reason):
        if not ok:
            raise ValueError('short SHA-2 framing ' + reason)

    def slot(pointer, kind, alignment):
        offset = pointer.offset.constant
        require(live and pointer.region == local.region and kind in (word, 'ptr') and int(alignment) == align
                and pointer.offset == Length(offset) and offset in (0, align, 2*align),
                'uses an invalid Vec field')
        return offset

    for _ in range(len(fn.blocks)):
        phi = {}
        for raw in fn.blocks[current].splitlines():
            line = raw.strip()
            if not line:
                continue
            if match := re.fullmatch(rf'({REG}) = phi (?:ptr|{word}) (.*)', line):
                value, = [value for value, label in re.findall(rf'\[ ({VAL}), %({LABEL}) \]', match[2])
                          if label == previous]
                phi[match[1]] = get(value)
                continue
            regs.update(phi)
            phi.clear()
            if match := re.fullmatch(rf'br i1 ({REG}), label %({LABEL}), label %({LABEL})', line):
                require(type(get(match[1])) is bool, 'branches on a non-boolean')
                previous, current = current, match[2 if get(match[1]) else 3]
                break
            if match := re.fullmatch(rf'br label %({LABEL})', line):
                previous, current = current, match[1]
                break
            if line == 'ret void':
                expected = [(Length(), Length()), (Length(1), ('context length byte', ctx))]
                if contexts != (0, 0):
                    expected.append((Length(2), ('context', ctx)))
                if messages != (0, 0):
                    expected.append((Length(2)+ctx, ('message', msg)))
                require(not live and writes == expected and result == (frame_size, frame, frame_size),
                        'must return all frame bytes and the initialized Vec')
                return
            if match := re.fullmatch(rf'({REG}) = (.+)', line):
                name, op = match.groups()
                if op == f'alloca [{3*align} x i8], align {align}':
                    require(local is None, 'has multiple temporary Vec allocations')
                    local = Address(name)
                    value = local
                elif match := re.fullmatch(rf'(add|sub)(?: (nsw|nuw))? {word} ({VAL}), ({VAL})', op):
                    left, right = get(match[3]), get(match[4])
                    value = left + right if match[1] == 'add' else left - right
                    low, high = limits(value)
                    require(low >= (-max_signed-1 if match[2] == 'nsw' else 0) and high <= max_signed,
                            'arithmetic is outside the projected range')
                elif match := re.fullmatch(rf'icmp (?:samesign )?(eq|slt|sgt|ugt) ({word}|ptr) ({VAL}), ({VAL})', op):
                    left, right = get(match[3]), get(match[4])
                    if match[2] == 'ptr':
                        require(match[1] == 'eq' and all(value is None or isinstance(value, Address)
                                                        for value in (left, right)),
                                'uses an unsupported pointer comparison')
                        value = left == right
                    else:
                        low, high = limits(left - right)
                        truth, falsity = {'eq': (low == high == 0, high < 0 or low > 0),
                                          'slt': (high < 0, low >= 0),
                                          'sgt': (low > 0, high <= 0),
                                          'ugt': (low > 0, high <= 0)}[match[1]]
                        require(truth or falsity, 'has a nonuniform branch in the length case')
                        if 'samesign' in op:
                            left_low, left_high = limits(left)
                            right_low, right_high = limits(right)
                            require(min(left_low, right_low) >= 0 or max(left_high, right_high) < 0,
                                    'violates the signedness premise of a comparison')
                        if match[1] == 'ugt':
                            require(limits(left)[0] >= 0 and limits(right)[0] >= 0,
                                    'compares out-of-range unsigned lengths')
                        value = truth
                elif match := re.fullmatch(rf'getelementptr inbounds nuw i8, ptr ({REG}), {word} ({VAL})', op):
                    base, offset = get(match[1]), get(match[2])
                    value = Address(base.region, base.offset + offset)
                    bound = frame_size if base == frame and allocated else Length(3*align) if base == local and live else None
                    require(bound is not None and limits(offset)[0] >= 0 and limits(bound-value.offset)[0] >= 0,
                            'forms an address outside its allocation')
                elif match := re.fullmatch(rf'load (ptr|{word}), ptr ({REG}), align (\d+)', op):
                    key = slot(get(match[2]), match[1], match[3])
                    value = fields[key]
                    require((match[1] == 'ptr') == isinstance(value, Address), 'loads a Vec field at the wrong type')
                elif match := re.fullmatch(rf'trunc(?: nuw)? {word} ({REG}) to i8', op):
                    source = get(match[1])
                    require(source == ctx and 0 <= contexts[0] <= contexts[1] <= 255, 'computes the wrong context byte')
                    value = ('context length byte', source)
                elif match := re.fullmatch(rf'(?:tail )?call [^@\n]*@\w*12___rust_alloc\({word} .* ({VAL}), '
                                           rf'{word} .* ({VAL})\)(?: #\d+)?', op):
                    require(not allocated and (get(match[1]), get(match[2])) == (frame_size, Length(1)),
                            'must allocate exactly the frame length at byte alignment')
                    allocated = True
                    value = frame
                else:
                    raise ValueError(f'unsupported short SHA-2 framing definition: {op}')
                regs[name] = value
            elif match := re.fullmatch(rf'store (ptr|i8|{word}) ({VAL}), ptr ({REG}), align (\d+)', line):
                value, destination = get(match[2]), get(match[3])
                if match[1] == 'i8':
                    require(allocated and destination.region == frame.region and match[4] == '1'
                            and limits(destination.offset)[0] >= 0
                            and limits(frame_size-destination.offset)[0] >= 1,
                            'stores a framing byte outside the frame allocation')
                    writes.append((destination.offset, value))
                else:
                    key = slot(destination, match[1], match[4])
                    require((match[1] == 'ptr') == isinstance(value, Address), 'stores an invalid Vec field value')
                    fields[key] = value
            elif match := re.fullmatch(rf'call void @llvm\.memcpy\.p0\.p0\.{word}\(ptr [^,]* ({REG}), '
                                       rf'ptr [^,]* ({REG}), {word} ({VAL}), i1 false\)', line):
                destination, source, count = map(get, match.groups())
                if destination == out:
                    require(result is None and live and source == local and count == Length(3*align),
                            'copies a different result vector')
                    result = tuple(fields[key] for key in (0, align, 2*align))
                else:
                    length = {'context': ctx, 'message': msg}.get(source.region)
                    require(allocated and destination.region == frame.region and source.offset == Length()
                            and length == count and limits(destination.offset)[0] >= 0
                            and limits(frame_size-destination.offset-count)[0] >= 0,
                            'copies outside its source slice or frame allocation')
                    writes.append((destination.offset, (source.region, count)))
            elif match := re.fullmatch(rf'call void @llvm\.lifetime\.(start|end)\.p0\(ptr nonnull ({REG})\)', line):
                require(get(match[2]) == local and (match[1] == 'end') == live, 'has an invalid vector lifetime')
                live = not live
            elif match := re.fullmatch(rf'call void @llvm\.assume\(i1 ({REG})\)', line):
                require(get(match[1]) is True, 'violates an LLVM assume on the normal path')
            elif not re.fullmatch(r'(?:tail )?call void @\w*35___rust_no_alloc_shim_is_unstable_v2\(\)(?: #\d+)?'
                                  r'|call void @llvm\.experimental\.noalias\.scope\.decl\(metadata !\d+\)', line):
                raise ValueError(f'unsupported short SHA-2 framing instruction: {line}')
        else:
            raise ValueError('short SHA-2 framing block has no modeled terminator')
    raise ValueError('short SHA-2 framing does not return on the modeled short-message path')
