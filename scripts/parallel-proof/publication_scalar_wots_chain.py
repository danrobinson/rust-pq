"""Replay the native scalar SHAKE WOTS chains used for XMSS leaves."""

from pathlib import Path
import runpy


REPLAY = runpy.run_path(str(Path(__file__).with_name('publication_scalar_fors_node.py')))
Node, Pointer, OUTPUT, SEED, ADDRESS, RETURN, require = (
    REPLAY[name] for name in ('Node', 'Pointer', 'OUTPUT', 'SEED', 'ADDRESS', 'RETURN', 'require'))
VALUE = Pointer('mutable WOTS chain value')


class Chain(Node):
    algorithm = 'WOTS'
    instruction_budget = 4096

    def __init__(self, obj, width, start, end):
        super().__init__(obj, width, 0)
        self.frame = dict(zip((16, 24, 32), (624, 640, 640) if self.power else (364, 380, 380)))[width]
        self.start, self.end = start, end
        self.original = tuple(('WOTS chain input', i) for i in range(width))
        self.inputs[VALUE.region] = self.original
        self.hashes = {}
        if self.power:
            self.regs.update(zip(map(str, range(3,9)), (OUTPUT, VALUE, SEED, ADDRESS, start, end)))
        else:
            self.regs.update({'cx': OUTPUT, 'dx': VALUE})
            self.stack.update({4*i: (4, value) for i, value in enumerate((RETURN, SEED, ADDRESS, start, end))})

    def child(self):
        raise ValueError('native scalar WOTS chain makes an unexpected recursive call')

    def pstep(self, op, args):
        if op == 'not':
            self.regs[args[0]] = ~self.regs[args[1]]
        else:
            super().pstep(op, args)

    def xstep(self, op, args):
        if op == 'movaps' and '(' in args[0]:
            pointer = self.xaddr(args[0])
            require(isinstance(pointer, Pointer) and pointer.region == 'stack' and (pointer.offset+12)%16 == 0,
                    'loads a misaligned WOTS vector')
        super().xstep(op, args)

    def store(self, address, size, value):
        if not isinstance(address,Pointer) or address.region != VALUE.region:
            return super().store(address, size, value)
        at = address.offset
        require(0 <= at <= at+size <= self.width and isinstance(value,tuple) and len(value) == size,
                'writes outside the mutable WOTS chain value')
        before = self.inputs[VALUE.region]
        self.inputs[VALUE.region] = before[:at]+value+before[at+size:]

    def digest_of(self, data):
        # Intern digest transcripts so the chain can be checked without
        # recursively comparing an exponentially large expression.
        key = self.hashes.setdefault(data, len(self.hashes))
        return tuple(('SHAKE chain digest', key, i) for i in range(self.width))

    def returned(self):
        self.check_frame()
        raw = self.inputs[ADDRESS.region]

        def field(start, stop):
            value = raw[start:stop]
            return value if self.power else value[::-1]

        prefix = (self.inputs[SEED.region]+field(8,12)+(0,)*4+field(0,8)+field(12,16)
                  +field(16,20)+field(20,24))
        current = self.original
        expected = []
        for step in range(self.start, self.end):
            data = prefix+tuple(step.to_bytes(4, 'big'))+current
            expected.append(data)
            current = self.digest_of(data)
        require(self.messages == expected and self.result == list(current)
                and self.inputs[VALUE.region] == current and not self.spongebufs,
                'returns a different WOTS chain or hash transcript')


def check(objdump, path, obj, instruction_ends):
    REPLAY['check_nodes'](objdump, path, obj, instruction_ends, '5cache9shake_ops10wots_chain', Chain,
                          [(start, end) for start in range(16) for end in range(16)])
