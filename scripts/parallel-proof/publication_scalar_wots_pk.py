"""Check native scalar WOTS public-key generation through its chain calls."""

from pathlib import Path
import re
import runpy


REPLAY = runpy.run_path(str(Path(__file__).with_name('publication_scalar_fors_node.py')))
Node, Pointer, OUTPUT, SECRET, SEED, ADDRESS, RETURN, GOT, require, disjoint = (
    REPLAY[name] for name in ('Node', 'Pointer', 'OUTPUT', 'SECRET', 'SEED', 'ADDRESS',
                             'RETURN', 'GOT', 'require', 'disjoint'))


def little_bytes(value, size):
    if isinstance(value, int):
        return tuple((value % (1 << (8*size))).to_bytes(size, 'little'))
    require(isinstance(value, tuple) and len(value) == size, 'uses unresolved WOTS octets')
    return value


class I686Packing:
    def vector_read(self, operand, size, aligned=False):
        if '(' not in operand:
            require(operand.startswith('%xmm'), 'reads a non-SSE WOTS register')
            return little_bytes(self.regs[operand],16)[:size]
        pointer = self.xaddr(operand)
        require(not aligned or pointer.region == 'stack' and (pointer.offset+12)%16 == 0,
                'uses an unaligned WOTS SIMD load')
        return little_bytes(self.read(pointer,size),size)

    def vector_write(self, operand, data, aligned=False):
        if '(' not in operand:
            require(operand.startswith('%xmm') and len(data) == 16,
                    'writes a non-SSE WOTS register or width')
            self.regs[operand] = data
        else:
            pointer = self.xaddr(operand)
            require(not aligned or pointer.region == 'stack' and (pointer.offset+12)%16 == 0,
                    'uses an unaligned WOTS SIMD store')
            self.store(pointer,len(data),data)

    def xstep(self, op, args):
        if op == 'movb' and re.fullmatch(r'%[abcd][lh]', args[1]):
            data = little_bytes(self.xread(args[0],1),1)
            key = args[1][1]+'x'
            old = self.regs.get(key,(None,)*4)
            old = little_bytes(old,4)
            at = int(args[1][2] == 'h')
            self.regs[key] = old[:at]+data+old[at+1:]
        elif op in ('movaps','movdqa','movdqu'):
            aligned = op != 'movdqu'
            self.vector_write(args[1],self.vector_read(args[0],16,aligned),aligned)
        elif op in ('movss','movsd','movq','movd'):
            source, dest = args
            size = 4 if op in ('movss','movd') else 8
            if source.startswith('%xmm') or '(' in source:
                data = self.vector_read(source,size)
            else:
                data = little_bytes(self.xread(source,size),size)
            if dest.startswith('%xmm'):
                high = (self.vector_read(dest,16)[size:] if op in ('movss','movsd')
                        and source.startswith('%xmm') else (0,)*(16-size))
                self.vector_write(dest,data+high)
            else:
                self.vector_write(dest,data)
        elif op in ('psrld','psrlq'):
            width = 4 if op == 'psrld' else 8
            count = int(args[0][1:],0)
            require(count % 8 == 0, 'uses a non-byte shift on symbolic WOTS octets')
            amount = min(count//8,width)
            value = self.vector_read(args[1],16)
            shifted = tuple(byte for i in range(0,16,width)
                            for byte in value[i+amount:i+width]+(0,)*amount)
            self.vector_write(args[1],shifted)
        elif op in ('pshufd','shufps'):
            control = int(args[0][1:],0)
            source = self.vector_read(args[1],16)
            left = source if op == 'pshufd' else self.vector_read(args[2],16)
            shuffled = []
            for i, value in enumerate((left,left,source,source)):
                start = 4*((control >> (2*i)) & 3)
                shuffled.extend(value[start:start+4])
            self.vector_write(args[2],tuple(shuffled))
        elif op == 'punpckldq':
            source, dest = [self.vector_read(reg,16) for reg in args]
            self.vector_write(args[1],dest[:4]+source[:4]+dest[4:8]+source[4:8])
        elif op in ('punpcklqdq','punpckhqdq'):
            start = 0 if op == 'punpcklqdq' else 8
            source, dest = [self.vector_read(reg,16)[start:start+8] for reg in args]
            self.vector_write(args[1],dest+source)
        elif op in ('pand','andps','andpd'):
            mask, data = [self.vector_read(reg,16) for reg in args]
            require(all(m in (0,255) for m in mask), 'uses a non-byte WOTS mask')
            self.vector_write(args[1],tuple(byte if m else 0 for m,byte in zip(mask,data)))
        elif op == 'packuswb':
            source, dest = [self.vector_read(reg,16) for reg in args]
            result = []
            both = dest+source
            for low, high in zip(both[::2],both[1::2]):
                if high == 0:
                    result.append(low)
                else:
                    require(isinstance(low,int) and isinstance(high,int), 'saturates a symbolic WOTS halfword')
                    value = int.from_bytes(bytes((low,high)), 'little', signed=True)
                    result.append(max(0,min(255,value)))
            self.vector_write(args[1],tuple(result))
        else:
            super().xstep(op,args)


class WotsPublicKey(I686Packing, Node):
    algorithm = 'WOTS public key'
    instruction_budget = 20000

    def __init__(self, obj, width):
        super().__init__(obj, width, 0)
        self.frame = (832 if width == 16 else 848) if self.power else (636 if width == 16 else 652)
        self.hashes = {}
        self.blocks = {}
        self.endpoints = []
        if self.power:
            self.regs.update(zip(map(str, range(3,7)), (OUTPUT, SECRET, SEED, ADDRESS)))
        else:
            self.stack.update({4*i: (4, value) for i, value in enumerate((RETURN, SEED, ADDRESS))})

    def permits_absorb(self, size, payload):
        # The native absorber has been checked for every cursor and all
        # lengths through the tail immediately after the first crossing.
        return size in (self.width, 32)

    def image(self, payload):
        if len(payload) < 136:
            return super().image(payload)
        complete, cursor = divmod(len(payload), 136)
        boundary = complete*136
        prefix = payload[:boundary]
        block = self.blocks.setdefault(prefix, len(self.blocks))
        lanes = [('permuted WOTS state', block, i) for i in range(200)]
        for i, byte in enumerate(payload[boundary:]):
            lanes[i] = ('xor', lanes[i], byte)
        if self.power:
            lanes = [value for i in range(0, 200, 8) for value in lanes[i:i+8][::-1]]
        return tuple(lanes)+tuple(cursor.to_bytes(self.word, self.order))

    def digest_of(self, data):
        key = self.hashes.setdefault(data, len(self.hashes))
        return tuple(('SHAKE WOTS digest', key, i) for i in range(self.width))

    def serialized_address(self, domain, chain=0, step=0):
        raw = self.inputs[ADDRESS.region]
        layer, tree, keypair = raw[8:12], raw[:8], raw[16:20]
        if not self.power:
            layer, tree, keypair = layer[::-1], tree[::-1], keypair[::-1]
        return (layer+(0,)*4+tree+domain+keypair
                +tuple(chain.to_bytes(4, 'big'))+tuple(step.to_bytes(4, 'big')))

    def private_input(self, chain):
        return self.inputs[SEED.region]+self.serialized_address((0,0,0,5), chain)+self.inputs[SECRET.region]

    def endpoint(self, chain, value):
        raw = self.inputs[ADDRESS.region][12:16]
        domain = raw if self.power else raw[::-1]
        for step in range(15):
            value = self.digest_of(self.inputs[SEED.region]+self.serialized_address(domain, chain, step)+value)
        return value

    def wots_leaf(self):
        if self.power:
            out, value, seed, address, start, end = [self.regs.get(str(r)) for r in range(3,9)]
        else:
            sp = self.regs['sp']
            out, value = self.regs['cx'], self.regs['dx']
            seed, address, start, end = [self.read(sp+4*i, 4) for i in range(4)]
        outgoing = 112 if self.power else 16
        chain = len(self.endpoints)
        expected = self.private_input(chain)
        raw = self.inputs[ADDRESS.region]
        chain_address = raw[:20]+tuple(chain.to_bytes(4,self.order))+raw[24:28]
        require(chain < 2*self.width+3 and len(self.messages) == chain+1 and self.messages[-1] == expected,
                'calls a WOTS chain with a different PRF transcript')
        require((seed,start,end) == (SEED,0,15) and self.local_buffer(address,28,outgoing)
                and self.bytes_at(address,28) == chain_address,
                'calls the WOTS chain with a different address or interval')
        require(self.local_buffer(out,self.width,outgoing) and self.local_buffer(value,self.width,outgoing)
                and disjoint(out,self.width,value,self.width) and disjoint(out,self.width,address,28)
                and disjoint(value,self.width,address,28)
                and self.bytes_at(value,self.width) == self.digest_of(expected),
                'calls the WOTS chain with a different value or buffer')
        endpoint = self.endpoint(chain,self.digest_of(expected))
        self.endpoints.append(endpoint)
        self.store(out,self.width,endpoint)
        self.store(value,self.width,endpoint)

    def child(self):
        raise ValueError('native WOTS public-key generator makes an unexpected recursive call')

    def pstep(self, op, args):
        if op == 'sth':
            value = self.regs[args[0]]
            self.store(self.paddr(args[1]),2,value[-2:] if isinstance(value,tuple) else value)
        else:
            super().pstep(op,args)

    def relocated(self, obj, section, pc, end, op, args, refs):
        [(at, ref)] = refs
        require(not self.power and op in ('movaps','movdqa') and args[0] == '(%ebx)'
                and self.regs.get('bx') == GOT and ref.kind == 'R_386_GOTOFF'
                and at == end-4 and end-pc == (7 if op == 'movaps' else 8),
                'changes the relocated SIMD mask load')
        number, origin = obj.symbols[ref.symbol]
        start = origin+obj.word(section,at,4,signed=True)+ref.addend
        require(start % 16 == 0 and not any(start-7 <= offset < start+16 for offset in obj.relocations[number]),
                'uses an unaligned or relocated WOTS SIMD mask')
        data = tuple(obj.word(number,start+i,1) for i in range(16))
        self.vector_write(args[1],data)
        return True

    def returned(self):
        self.check_frame()
        count = 2*self.width+3
        payload = self.inputs[SEED.region]+self.serialized_address((0,0,0,1))+sum(self.endpoints,())
        expected = [self.private_input(i) for i in range(count)]+[payload]
        require(len(self.endpoints) == count and self.messages == expected
                and self.result == list(self.digest_of(payload)) and not self.spongebufs,
                'returns a different WOTS public key or hash transcript')


def check(objdump, path, obj, instruction_ends):
    REPLAY['check_nodes'](objdump, path, obj, instruction_ends, '5cache9shake_ops20wots_pk_gen_portable',
                          WotsPublicKey, [()], leaf='5cache9shake_ops10wots_chain')
