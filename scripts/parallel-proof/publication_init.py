"""Check the bounded integer control flow of a compiled publication initializer."""

import re


SSA = r'%[\w.-]+'
VALUE = rf'(?:{SSA}|-?\d+|true|false)'


def phi_operands(instruction):
    return {pred: operand for operand, pred in re.findall(rf'\[ ({VALUE}), %([\w.-]+) \]', instruction)}


def branch(block):
    conditional = re.search(rf'(?m)^\s*br i1 ({VALUE}), label %([\w.-]+), label %([\w.-]+)', block)
    if conditional:
        return conditional.groups()
    direct = re.search(r'(?m)^\s*br label %([\w.-]+)', block)
    if direct:
        return ('true', direct[1], direct[1])
    raise ValueError('publication initializer does not reach an ordinary branch')


def binds_zero_guard(definitions, guard, count, xmss):
    """Follow the two zero-test simplifications; return true for a positive guard."""
    if re.fullmatch(rf'icmp eq i(?:32|64) {re.escape(count)}, 0', definitions[guard]):
        return False
    if xmss:
        active, height = re.fullmatch(rf'mul nuw i64 ({SSA}), ({SSA})', definitions[count]).groups()
        depth, cached = re.fullmatch(
            rf'(?:tail )?call i64 @llvm\.usub\.sat\.i64\(i64 ({SSA}), i64 ({SSA})\)', definitions[active]).groups()
        if (definitions[guard] != f'icmp samesign ult i64 {cached}, {depth}'
                or not re.fullmatch(rf'zext i32 {SSA} to i64', definitions[height])):
            raise ValueError('XMSS nonempty guard does not use the active-layer subtraction')
        # Under the valid-parameter height and nonwrapping product premises,
        # depth > cached is equivalent to a positive cell count.
        return True
    k, = re.fullmatch(rf'icmp eq i32 ({SSA}), 0', definitions[guard]).groups()
    factors = re.fullmatch(rf'mul i64 ({SSA}), ({SSA})', definitions[count]).groups()
    stride, = [b for a, b in (factors, factors[::-1]) if definitions[a] == f'zext i32 {k} to i64']
    if not re.fullmatch(rf'add nuw nsw i64 {SSA}, 1', definitions[stride]):
        raise ValueError('FORS zero test no longer uses a positive stride times k')
    return False


def check_coverage(blocks, definitions, entry, exit_block, count, stores, xmss):
    guard, when_true, when_false = branch(blocks[entry])
    positive_guard = binds_zero_guard(definitions, guard, count, xmss)
    parsed = {}

    def instructions(label):
        if label not in parsed:
            code = blocks[label]
            phis = {name: phi_operands(rhs) for name, rhs in re.findall(rf'(?m)^\s*({SSA}) = (phi i\d+ [^\n]+)', code)}
            try:
                test, yes, no = branch(code)
            except ValueError as error:
                raise ValueError(f'{label} does not reach publication exit {exit_block}') from error
            if len(re.findall(r'(?m)^\s*store ', code)) != stores.get(label, (None, 0))[1]:
                raise ValueError('unexpected store on the publication initialization path')
            parsed[label] = phis, test, yes, no
        return parsed[label]

    expression = re.compile(
        rf'(?:(add|and|sub|or|xor|shl|lshr)((?: (?:nuw|nsw|exact|disjoint))*)'
        rf'|icmp( samesign)? (eq|ne|ult|ule|ugt|uge))'
        rf' i(\d+) ({VALUE}), ({VALUE})')
    ops = {
        'add': lambda a, b: a + b, 'sub': lambda a, b: a - b,
        'and': lambda a, b: a & b, 'or': lambda a, b: a | b, 'xor': lambda a, b: a ^ b,
        'shl': lambda a, b: a << b, 'lshr': lambda a, b: a >> b,
        'eq': lambda a, b: a == b, 'ne': lambda a, b: a != b,
        'ult': lambda a, b: a < b, 'ule': lambda a, b: a <= b,
        'ugt': lambda a, b: a > b, 'uge': lambda a, b: a >= b,
    }

    def decode(reg):
        if reg not in expressions:
            match = expression.fullmatch(definitions[reg])
            if not match:
                raise ValueError(f'unsupported publication control operand {reg}: {definitions[reg]}')
            operation, integer_flags, compare_flag, compare, bits, a, b = match.groups()
            expressions[reg] = operation or compare, int(bits), a, b, (integer_flags or compare_flag or '').split()
        return expressions[reg]

    expressions = {}
    visited_stores = set()
    for length in range(724):
        written = 0
        prior = entry
        label = when_true if (length > 0) == positive_guard else when_false
        values = {count: length}
        seen = set()

        def value(operand):
            if operand in values:
                return values[operand]
            if operand in ('true', 'false'):
                return int(operand == 'true')
            if not operand.startswith('%'):
                return int(operand)
            op, bits, a, b, flags = decode(operand)
            modulus = 1 << bits
            sign = modulus >> 1
            a, b = value(a) % modulus, value(b) % modulus
            if op in ('shl', 'lshr') and b >= bits:
                raise ValueError(f'publication control uses an out-of-range shift at {operand}')
            result = ops[op](a, b)
            if 'nuw' in flags and not 0 <= result < modulus:
                raise ValueError(f'publication control wraps unsigned arithmetic at {operand}')
            if 'nsw' in flags:
                signed_a = a if a < sign else a - modulus
                signed_b = b if b < sign else b - modulus
                if not -sign <= ops[op](signed_a, signed_b) < sign:
                    raise ValueError(f'publication control wraps signed arithmetic at {operand}')
            if ('samesign' in flags and (a < sign) != (b < sign)
                    or 'disjoint' in flags and a & b
                    or 'exact' in flags and result << b != a):
                raise ValueError(f'publication control violates an LLVM operand flag at {operand}')
            return result % modulus

        while label != exit_block:
            if label in seen:
                raise ValueError('publication initializer contains an unverified cycle')
            seen.add(label)
            phis, test, yes, no = instructions(label)
            values.update({name: value(incoming[prior]) for name, incoming in phis.items()})
            if label in stores:
                visited_stores.add(label)
                index, lanes = stores[label]
                if value(index) != written or no != label:
                    raise ValueError('publication loop starts at the wrong row or has an unexpected backedge')
                pred, _, next_count, limit, _ = decode(test)
                if pred != 'eq':
                    raise ValueError('publication loop exit is not a count equality')
                steps = {}
                for counter, incoming in phis.items():
                    op, bits, src, stride, _ = decode(incoming[label])
                    if op != 'add' or src != counter or not stride.isdecimal() or int(stride) == 0:
                        raise ValueError('publication loop uses a nonconstant counter advance')
                    steps[counter] = int(stride), bits
                control, = [name for name, incoming in phis.items() if incoming[label] == next_count]
                step, _ = steps[control]
                if limit.startswith('%'):
                    # Resolve only before entering this loop; a bound must not
                    # depend on any of its changing induction variables.
                    changing = set(phis)
                    def fixed(reg):
                        if reg in changing:
                            return False
                        if not reg.startswith('%') or reg in values:
                            return True
                        _, _, a, b, _ = decode(reg)
                        return fixed(a) and fixed(b)
                    if not fixed(limit):
                        raise ValueError('publication bound changes during the loop')
                gap = value(limit) - value(control)
                repeats, remainder = divmod(gap, step)
                if repeats <= 0 or remainder or steps[index][0] != lanes or written + repeats * lanes > length:
                    raise ValueError(f'publication loop does not tile the prefix for count {length}')
                # Each parsed loop counter follows a fixed recurrence. The
                # outgoing edge reads the values from the final iteration.
                for name, (delta, bits) in steps.items():
                    if not 0 <= values[name] <= values[name] + repeats * delta < 1 << (bits - 1):
                        raise ValueError(f'publication loop counter can wrap or change sign at {name}')
                    values[name] += (repeats - 1) * delta
                written += repeats * lanes
            prior, label = label, yes if value(test) else no
        if written != length:
            raise ValueError(f'publication initializer finishes at row {written} for count {length}')
    if visited_stores != stores.keys():
        raise ValueError('some emitted publication store blocks fall outside the checked normal path')
