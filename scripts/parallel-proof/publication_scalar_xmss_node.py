"""Replay the scalar SHAKE XMSS node and check its WOTS leaf call."""

from pathlib import Path
import runpy


REPLAY = runpy.run_path(str(Path(__file__).with_name('publication_scalar_fors_node.py')))
Node, Index, OUTPUT, SECRET, SEED, require = (
    REPLAY[name] for name in ('Node', 'Index', 'OUTPUT', 'SECRET', 'SEED', 'require'))


class XmssNode(Node):
    algorithm = 'XMSS'

    def __init__(self, obj, width, height):
        super().__init__(obj, width, height)
        self.frame = dict(zip((16, 24, 32), (496, 512, 528) if self.power else (332, 348, 364)))[width]
        self.tree = tuple(('tree', i) for i in range(8))
        self.layer = tuple(('layer', i) for i in range(4))
        self.wots_called = False
        self.leaf_result = tuple(('WOTS public key', i) for i in range(width))
        if self.power:
            self.address_arguments = self.tree, self.layer
            self.regs['8'], self.regs['9'] = self.address_arguments
        else:
            self.address_arguments = self.tree[:4], self.tree[4:], self.layer
            self.stack.update({16+4*i: (4, value) for i, value in enumerate(self.address_arguments)})

    def call_depth(self, operation):
        return self.frame if self.power or operation == 'child' else self.frame-16

    def child(self):
        if self.power:
            out, *arguments = [self.regs.get(str(r)) for r in range(3,10)]
        else:
            sp = self.regs['sp']
            out, sk = self.regs['cx'], self.regs['dx']
            arguments = [sk, *(self.read(sp+4*i, 4) for i in range(6))]
        self.child_result(out, tuple(arguments), self.address_arguments, 24)

    def pstep(self, op, args):
        if op == 'stw' and isinstance(self.regs[args[0]], Index):
            self.store(self.paddr(args[1]), 4, self.regs[args[0]])
        elif op == 'clrldi' and isinstance(self.regs[args[1]], tuple):
            layer = self.regs[args[1]]
            require(args[2] == '32' and len(layer) == 4,
                    'uses a different zero extension of the XMSS layer')
            self.regs[args[0]] = layer
        else:
            super().pstep(op, args)

    def wots_leaf(self):
        if self.power:
            out, sk, seed, address = [self.regs.get(str(r)) for r in range(3,7)]
        else:
            sp = self.regs['sp']
            out, sk = self.regs['cx'], self.regs['dx']
            seed, address = self.read(sp, 4), self.read(sp+4, 4)
        expected = self.tree+self.layer+(0,)*4+self.index.octets(self.order)+(0,)*8
        require(self.height == 0 and not self.wots_called and not self.children and not self.messages
                and (out, sk, seed) == (OUTPUT, SECRET, SEED)
                and self.local_buffer(address, len(expected), 112 if self.power else 8)
                and address.offset % self.word == 0
                and self.bytes_at(address, len(expected)) == expected,
                'calls WOTS with a different XMSS leaf address or operands')
        self.wots_called = True
        self.store(out, self.width, self.leaf_result)

    def returned(self):
        self.check_frame()
        if self.height == 0:
            require(self.wots_called and not self.messages and not self.children
                    and self.result == list(self.leaf_result), 'returns a different XMSS WOTS leaf')
        else:
            layer, tree = (self.layer, self.tree) if self.power else (self.layer[::-1], self.tree[::-1])
            address = (layer+(0,)*4+tree+(0,0,0,2)+(0,)*4
                       +tuple(self.height.to_bytes(4, 'big'))+self.index.octets('big'))
            payload = self.inputs[SEED.region]+address+tuple(
                ('child', child, i) for child in range(2) for i in range(self.width))
            require(not self.wots_called and len(self.children) == 2 and self.messages == [payload]
                    and self.result == list(self.digest_of(payload)),
                    'returns a different XMSS tree node or hash transcript')
        require(not self.spongebufs, 'returns with an unfinished XMSS Sponge')


def check(objdump, path, obj, instruction_ends):
    REPLAY['check_nodes'](objdump, path, obj, instruction_ends, '5cache9shake_ops9xmss_node',
                          XmssNode, [(height,) for height in range(10)],
                          leaf='5cache9shake_ops20wots_pk_gen_portable')
