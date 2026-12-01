"""Replay the scalar SHAKE builder's level-contiguous reduction."""

from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
NATIVE = runpy.run_path(str(HERE / 'publication_scalar_fors_node.py'))
Machine, Node, Pointer, SEED, SECRET, RETURN, GOT, require, target_call = (
    NATIVE[name] for name in ('Machine', 'Node', 'Pointer', 'SEED', 'SECRET', 'RETURN', 'GOT', 'require', 'target_call'))
I686Packing = runpy.run_path(str(HERE / 'publication_scalar_wots_pk.py'))['I686Packing']
TREE = Pointer('builder tree')
RESULT = Pointer('builder Vec result')
CAPACITY = Pointer('opaque builder Vec capacity')
LAYER = tuple(('layer', i) for i in range(4))
TREE_ADDRESS = tuple(('tree address', i) for i in range(8))
SAVED_CR = tuple(('saved condition register byte', i) for i in range(4))
WORD_MASK = (1 << 64)-1


def cold_pool_stub(obj, code, ends, refs, initializer):
    (call,) = [pc for pc,relocs in refs.items() if any(
        ref.symbol in obj.symbols and
        (obj.symbols[ref.symbol][0],obj.symbols[ref.symbol][1]+ref.addend) == initializer.entry
        for _,ref in relocs)]
    jump = ends[call]
    require(code[jump][0] == ('b' if obj.order == 'big' else 'jmp'),
            'builder does not return from the cold pool stub to its worker-count load')
    stub = {call,jump}
    if obj.order != 'big':
        prior = max(pc for pc in code if pc < call)
        if code[prior] in (('movl',['%esi','%ebx']),('movl',['%edi','%ebx'])):
            stub.add(prior)
    return call,stub



class ParentReduction(Node):
    algorithm = 'SHAKE builder parent reduction'

    def __init__(self, obj, width, height):
        super().__init__(obj, width, height)
        self.frame = 816 if self.power else 444 if width == 16 else 460
        self.regs[self.sp] = self.base = Pointer('stack', -self.frame)
        leaves = 1 << height
        self.tree = [('unconstrained leaf byte', i) for i in range(leaves*width)]
        self.tree.extend([None]*((leaves-1)*width))
        self.vec = {}
        self.capacity = CAPACITY
        self.level = 1
        self.ordinal = 0
        self.writes = []
        self.feeds = []
        self.slot_flags = None

    def after_leaf_fill(self, leaf):
        require(leaf.regs[self.sp] == self.base and leaf.index == 1 << self.height
                and all(leaf.regs.get(reg) == self.regs[reg] for reg in self.live_registers)
                and all(leaf.stack.get(at) == item for at,item in self.stack.items()),
                'builder leaf fill does not establish the parent loop state')
        count = leaf.index*self.width
        require(len(leaf.completed) == count, 'builder loses the initialized leaf prefix')
        self.tree[:count] = leaf.completed
        self.regs = leaf.regs.copy()
        self.stack = leaf.stack.copy()
        self.byte_stack = leaf.byte_stack.copy()
        self.compare = leaf.compare.copy()

    def after_chunk_copy(self, state, prefix):
        count = (1 << self.height)*self.width
        require(state.regs[self.sp] == self.base and state.saved == self.saved
                and len(prefix) == count and state.heap == [0]*len(self.tree),
                'builder copy-out changes the parent frame or original zeroed allocation')
        self.tree[:count] = prefix
        self.regs = state.regs.copy()
        self.stack = state.stack.copy()
        self.byte_stack = state.byte_stack.copy()
        self.compare = state.compare.copy()
        if self.power:
            self.link = state.link
            self.carry = state.carry
            self.cr_bits = state.cr_bits.copy()
        else:
            self.flags = state.flags

    def level_offset(self, level):
        return (1 << (self.height+1))-(1 << (self.height+1-level))

    def tree_slice(self, at, size):
        require(0 <= at <= at+size <= len(self.tree), 'builder reads outside its tree Vec')
        data = tuple(self.tree[at:at+size])
        require(None not in data, 'builder reads an unwritten tree byte')
        return data

    def read_input(self, address, size, word):
        if address.region == TREE.region:
            return self.tree_slice(address.offset, size)
        return super().read_input(address,size,word)

    def store(self, address, size, value):
        if address.region == TREE.region:
            require(0 <= address.offset <= address.offset+size <= len(self.tree)
                    and isinstance(value, tuple) and len(value) == size,
                    'builder makes an invalid parent store')
            self.writes.extend(range(address.offset,address.offset+size))
            self.tree[address.offset:address.offset+size] = value
        elif address.region == RESULT.region:
            self.store_vec(address.offset,size,value)
        elif address.region == 'chunk slots':
            stride,flag = (32,24) if self.power else (16,0)
            require(self.slot_flags is not None and size == 4 and value == 3
                    and address.offset in self.slot_flags and address.offset % stride == flag,
                    'builder initializes a different chunk slot')
            self.slot_flags.remove(address.offset)
        else:
            super().store(address,size,value)

    def store_vec(self, offset, size, value):
        require(size == self.word and offset in (0,self.word,2*self.word) and offset not in self.vec,
                'builder makes an invalid Vec result store')
        self.vec[offset] = value

    def expected_feeds(self):
        left = (self.level_offset(self.level-1)+2*self.ordinal)*self.width
        address = (LAYER+(0,)*4+TREE_ADDRESS+(0,0,0,2)+(0,)*4
                   +tuple(self.level.to_bytes(4,'big'))+tuple(self.ordinal.to_bytes(4,'big')))
        return (self.inputs[SEED.region], address, self.tree_slice(left,self.width),
                self.tree_slice(left+self.width,self.width))

    def sponge(self, operation):
        sponge, input_pointer, size = self.call_args()
        feeds = self.expected_feeds()
        index = len(self.feeds)
        live = self.spongebufs.get(sponge, ())
        require(live == tuple(byte for feed in feeds[:index] for byte in feed),
                'builder loses the Sponge feed prefix')
        if operation == 'absorb':
            require(index < len(feeds) and self.bytes_at(input_pointer,size) == feeds[index],
                    'builder feeds a different address, seed or child slice')
            if index != 1:
                expected = SEED if index == 0 else TREE+(self.level_offset(self.level-1)
                           +2*self.ordinal+index-2)*self.width
                require(input_pointer == expected, 'builder uses a different seed or child pointer')
            self.feeds.append(size)
        else:
            require(index == len(feeds), 'builder finishes without all four parent feeds')
        super().sponge(operation)

    def digest_of(self, data):
        # The checked transcript determines this independent abstract digest.
        return tuple(('parent byte',self.level,self.ordinal,i) for i in range(self.width))

    def finish_parent(self):
        at = (self.level_offset(self.level)+self.ordinal)*self.width
        require(len(self.messages) == 1 and not self.spongebufs
                and sorted(self.writes) == list(range(at,at+self.width))
                and self.tree_slice(at,self.width) == self.digest_of(self.messages[0]),
                'builder does not store its exact parent digest')
        self.writes.clear()
        self.messages.clear()
        self.feeds.clear()
        self.ordinal += 1
        if self.ordinal == (1 << (self.height-self.level)):
            self.ordinal = 0
            self.level += 1
            return False
        return True

    def returned_vec(self):
        require(self.level == self.height+1 and self.ordinal == 0 and not self.feeds
                and self.vec == {0: self.capacity, self.word: TREE, 2*self.word: len(self.tree)//self.width},
                'builder reaches a different completed level or Vec result')
        self.check_frame()


class PowerPCParentReduction(ParentReduction):
    def __init__(self, obj, width, height, capacity=CAPACITY):
        super().__init__(obj,width,height)
        self.capacity = capacity
        leaves = 1 << height
        self.carry = None
        self.cr_bits = {}
        # Typed state immediately after the sequential leaf-loop branch.
        # The leaf prefix is initialized and the remaining tree is writable.
        if width == 16:
            registers = {'14': height, '15': (0,)*4+LAYER, '16': TREE_ADDRESS,
                         '17': RESULT, '18': leaves, '24': self.base+368, '31': 2*leaves}
            slots = {136: RESULT, 144: Pointer('panic metadata'), 204: height+1,
                     256: SEED, 264: self.capacity, 272: TREE, 280: 2*leaves-1}
        else:
            registers = {'15': 2*leaves, '17': self.capacity, '18': 2*leaves-1,
                         '22': self.base+368, '23': leaves}
            slots = {152: Pointer('panic metadata'), 160: TREE, 204: height+1, 208: height,
                     264: SEED, 272: (0,)*4+LAYER, 280: TREE_ADDRESS, 144: RESULT}
        self.regs.update(registers)
        preserved_vectors = {f'v{reg}': tuple(('preserved vector',reg,i) for i in range(16))
                             for reg in range(20,31)}
        self.regs.update(preserved_vectors)
        self.saved.update(preserved_vectors)
        self.live_registers = (*registers, '2', '13', *preserved_vectors)
        for reg in range(14,32):
            self.store(self.base+672+8*(reg-14),8,self.saved[str(reg)])
        self.store(self.base+656,16,self.saved['v31'])
        # ELFv1 linkage slots in the caller's frame.
        self.stack.update({8: (4,SAVED_CR), 16: (8,RETURN)})
        self.restored_cr = False
        for at, value in slots.items():
            self.store(self.base+at, 4 if at == 204 else 8, value)

    def comparison_bit(self, bit):
        left, right = self.compare[bit//4]
        return (left < right, left > right, left == right)[bit%4]

    def pstep(self, op, args):
        if op == 'srwi' and isinstance(self.regs[args[1]], tuple):
            # srwi uses only the low word even when its operand came from ld.
            self.regs[args[0]] = self.shift_octets(self.regs[args[1]][-4:],int(args[2]),4)
        elif op == 'not':
            self.regs[args[0]] = ~self.regs[args[1]] & WORD_MASK
        elif op == 'addc':
            total = self.regs[args[1]]+self.regs[args[2]]
            self.regs[args[0]] = total & WORD_MASK
            self.carry = int(total > WORD_MASK)
        elif op == 'addze.':
            require(self.carry in (0,1), 'builder reads an unresolved PowerPC carry')
            total = self.regs[args[1]]+self.carry
            self.regs[args[0]] = word = total & WORD_MASK
            self.carry = int(total > WORD_MASK)
            self.compare[0] = (word if word < 2**63 else word-2**64), 0
        elif op == 'crorc':
            bit, left, right = map(int,args)
            self.cr_bits[bit] = self.comparison_bit(left) or not self.comparison_bit(right)
        elif op == 'mtocrf':
            require(args[0] == '32' and self.regs[args[1]] == SAVED_CR,
                    'builder restores a different caller condition field')
            self.restored_cr = True
            self.compare[2] = self.saved_cr[2]
        else:
            super().pstep(op,args)
            if op in ('add','addi','sub') and isinstance(self.regs[args[0]], int):
                self.regs[args[0]] &= WORD_MASK

    def returned_vec(self):
        super().returned_vec()
        require(self.restored_cr, 'builder does not restore its caller condition field')

class PowerPCBuilderEntry(PowerPCParentReduction):
    """From the ABI entry through successful allocation and the ready-pool decision."""

    def __init__(self, obj, width, height, threads):
        require(0 < threads <= WORD_MASK, 'builder assumes an invalid ready pool count')
        self.total = (1 << (height+1))-1
        super().__init__(obj,width,height,CAPACITY if width == 16 else self.total)
        self.regs = self.saved.copy()
        self.regs['1'] = Pointer('stack')
        self.regs.update(zip(map(str,range(3,9)),(RESULT,height,(0,)*4+LAYER,TREE_ADDRESS,SECRET,SEED)))
        self.stack.clear()
        self.byte_stack.clear()
        self.heap = None
        self.threads = threads
        self.pool_reads = []
        self.cold = False
        self.state_load = None
        self.synced = False
        self.ctr = None
        self.calls = []

    def store(self, address, size, value):
        if address == Pointer('stack',8) and self.regs['1'] == Pointer('stack'):
            require((size,value) == (4,SAVED_CR), 'builder does not save its entry condition fields')
            self.stack[8] = (size,value)
        elif address.region == TREE.region:
            at = address.offset
            require(self.heap is not None and 0 <= at <= at+size <= len(self.heap)
                    and value == 0 and self.heap[at:at+size] == [None]*size,
                    'builder zeroes a different allocation span')
            self.heap[at:at+size] = [0]*size
        else:
            super().store(address,size,value)

    def pstep(self, op, args):
        if op == 'mfcr':
            self.regs[args[0]] = SAVED_CR
        elif op == 'mtctr':
            self.ctr = self.regs[args[0]]
        elif op == 'isync':
            require(self.pool_reads == ['state'] and not self.synced, 'builder uses a different pool acquire')
            self.synced = True
        elif op in ('mulhdu.','rldicl.'):
            if op == 'mulhdu.':
                self.regs[args[0]] = (self.regs[args[1]]*self.regs[args[2]]) >> 64
            else:
                super().pstep('rldicl',args)
            value = self.regs[args[0]]
            self.compare[0] = (value if value < 2**63 else value-2**64),0
        elif op == 'cmpldi' and self.regs[args[0]] == TREE:
            require(args[1] == '0' and self.heap is not None, 'builder tests a different allocation result')
            self.compare[0] = (1,0)
        else:
            super().pstep(op,args)

    def toc_instruction(self, obj, pc, op, args, reloc):
        ((at,ref),) = reloc
        require(at == pc+2 and self.regs['2'] == self.saved['2'], 'builder loses the input TOC')
        name, addend = ref.symbol,ref.addend
        if name.startswith('.data.rel.ro..L_MergedGlobals') and addend == 0:
            role = 'panic metadata'
        else:
            (pool,) = [name for name in obj.symbols if '4pool11PARALLELISM' in name]
            region,origin = obj.symbols[pool]
            section,symbol_offset = obj.symbols[name]
            field = symbol_offset+addend-origin
            require(section == region and field in (0,8), 'builder uses a different pool location')
            role = 'workers' if field == 0 else 'state'
        if ref.kind == 'R_PPC64_TOC16_HA':
            require(op == 'addis' and args[1:] == ['2','0'], 'builder changes a high TOC operand')
            self.regs[args[0]] = ('TOC high',name,addend)
            return
        expected_kind,expected_op = {
            'panic metadata': ('R_PPC64_TOC16_LO','addi'),
            'state': ('R_PPC64_TOC16_LO','lwz'),
            'workers': ('R_PPC64_TOC16_LO_DS','ld'),
        }[role]
        require((ref.kind,op) == (expected_kind,expected_op), 'builder changes a low TOC operand')
        if role == 'panic metadata':
            base = args[1]
            require(args[2] == '0', 'builder changes a low TOC immediate')
            value = Pointer(role)
        else:
            zero,base = args[1][:-1].split('(')
            require(zero == '0', 'builder changes a pool load displacement')
            if role == 'state':
                require(not self.pool_reads and not self.synced and args[0] == '3',
                        'builder changes the pool state load')
                self.state_load = pc
                value = 3 if self.cold else 0
            else:
                expected = ['state','init'] if self.cold else ['state']
                require(self.pool_reads == expected and self.synced, 'builder reads the pool worker value before acquire')
                value = self.threads
            self.pool_reads.append(role)
        require(self.regs[base] == ('TOC high',name,addend), 'builder uses different high and low TOC locations')
        self.regs[args[0]] = value

    def allocation(self, obj, section, pc, code, ends, refs, vec_helper):
        ((at,ref),) = refs
        require(code[pc] == ('bl',[hex(pc)]) and ends[pc] == pc+4 and at == pc
                and obj.word(section,pc,4) == 0x48000001 and ref.kind == 'R_PPC64_REL24'
                and self.regs['1'] == self.base and self.regs['2'] == self.saved['2'],
                'builder changes the allocation call or ELFv1 frame')
        first,second,third = (self.regs.get(str(r)) for r in (3,4,5))
        result = None
        if self.width == 16:
            require(vec_helper is not None and obj.symbols[ref.symbol][0] == vec_helper.entry[0]
                    and obj.symbols[ref.symbol][1]+ref.addend == vec_helper.entry[1]
                    and not self.calls and first == self.base+264 and second == self.base+448
                    and third == self.total and self.bytes_at(second,self.width) == (0,)*self.width,
                    'builder changes the zero Vec request')
            self.heap = [0]*(self.width*self.total)
            capacity,length = vec_helper.outcomes[third]
            for i,word in enumerate((capacity,TREE,length)):
                self.store(first+8*i,8,word)
            self.calls.append('from_elem')
        elif ref.symbol.endswith('35___rust_no_alloc_shim_is_unstable_v2'):
            require(ref.addend == 0 and not self.calls, 'builder changes the allocation shim call')
            self.calls.append('shim')
        else:
            require(ref.symbol.endswith('12___rust_alloc') and ref.addend == 0 and self.calls == ['shim']
                    and (first,second) == (self.width*self.total,1),
                    'builder allocates a different number of bytes or alignment')
            self.heap = [None]*(self.width*self.total)
            result = TREE
            self.calls.append('alloc')
        self.return_from_call(ends[pc],result)

    def return_from_call(self, return_pc, result=None):
        self.clear_volatile()
        self.cr_bits.clear()
        low,high = self.base.offset+8,self.base.offset+112
        self.stack = {at: item for at,item in self.stack.items() if at+item[0] <= low or high <= at}
        self.byte_stack = {at: byte for at,byte in self.byte_stack.items() if not low <= at < high}
        self.link = Pointer('local return',return_pc)
        if result is not None:
            self.regs['3'] = result

    def initialize_pool(self, obj, section, pc, end, op, args, refs, initializer):
        ((at,ref),) = refs
        number,offset = obj.symbols[ref.symbol]
        require(op == 'bl' and args == [hex(pc)] and end == pc+4 and at == pc
                and obj.word(section,pc,4) == 0x48000001 and ref.kind == 'R_PPC64_REL24'
                and (number,offset+ref.addend) == initializer.entry and self.threads in initializer.counts and self.regs['1'] == self.base
                and self.regs['2'] == self.saved['2'] and self.cold and self.synced
                and self.pool_reads == ['state'],
                'builder calls a different PowerPC64 cold-pool initializer')
        self.pool_reads.append('init')
        self.return_from_call(end)

    def ready(self, leaf):
        fallback = leaf is not None
        require(self.heap == [0]*(self.width*self.total), 'builder does not construct an exactly zeroed Vec')
        require(self.calls == (['from_elem'] if self.width == 16 else ['shim','alloc']),
                'builder does not use the expected allocation contract')
        leaves = 1 << self.height
        expected = ['state','init','workers'] if self.cold else ['state','workers']
        require(self.pool_reads == ([] if leaves < 16 else expected) and
                self.synced == (leaves >= 16) and fallback == (leaves < 16 or min(self.threads,leaves//4) < 2),
                'builder takes a different fallback or pool decision')
        if fallback:
            leaf.regs = self.regs.copy()
            leaf.stack = self.stack.copy()
            leaf.byte_stack = self.byte_stack.copy()
            leaf.compare = self.compare.copy()
        else:
            require(self.regs['30'] == min(self.threads,leaves//4),
                    'builder passes a different effective worker count')


def replay_power_entry(obj, section, code, ends, refs, cut, width, height, threads, vec_helper, leaf=None, *, initializer=None):
    state = PowerPCBuilderEntry(obj,width,height,threads)
    # First instruction of chunk planning computes four times the chosen count.
    (pool,) = [pc for pc in code if pc > cut and code[pc] == ('sldi',['4','30','2'])
               and code[ends[pc]][0] == 'divdu']
    cold_call,cold_stub = (None,set()) if initializer is None else cold_pool_stub(obj,code,ends,refs,initializer)
    state.cold = initializer is not None
    pc = 0
    for _ in range(256+8*state.total):
        if pc in (cut,pool):
            require((pc == cut) == (leaf is not None), 'builder reaches a different dispatch edge')
            state.ready(leaf)
            return (state,pool) if pc == pool else None
        require(0 <= pc < cut or pc in cold_stub, f'builder allocation path takes an unchecked edge at {pc:#x}')
        op,args = code[pc]
        nxt = ends[pc]
        try:
            if pc == cold_call:
                state.initialize_pool(obj,section,pc,nxt,op,args,refs[pc],initializer)
            elif op == 'bl':
                state.allocation(obj,section,pc,code,ends,refs[pc],vec_helper)
            elif refs[pc]:
                state.toc_instruction(obj,pc,op,args,refs[pc])
            elif op == 'b':
                nxt = int(args[0],16)
            elif op == 'bdnz':
                require(state.ctr is not None and state.ctr > 0, 'builder enters zeroing with an invalid CTR')
                state.ctr -= 1
                if state.ctr:
                    nxt = int(args[0],16)
            elif op in ('bt','bf','bf+','bf-'):
                bit = int(args[0])
                if bit in state.cr_bits:
                    taken = state.cr_bits.pop(bit) == (op == 'bt')
                else:
                    taken = state.comparison_bit(bit) == (op == 'bt')
                if taken:
                    nxt = int(args[1],16)
            else:
                if op == 'isync':
                    require(state.state_load == pc-16 and code[pc-12] == ('cmplwi',['3','0'])
                            and code[pc-8] == ('cmpd',['7','3','3'])
                            and code[pc-4] == ('bf-',['30',hex(pc)]),
                            'builder changes the dependent branch before the pool acquire')
                state.pstep(op,args)
        except (ValueError, KeyError, TypeError) as error:
            raise ValueError(f'PowerPC64 builder entry width {width}, height {height}, threads {threads}, pc {pc:#x}: {error}') from error
        pc = nxt
    raise ValueError('PowerPC64 builder entry replay did not reach a dispatch edge')


class I686ParentReduction(I686Packing, ParentReduction):
    def __init__(self, obj, width, height, capacity=CAPACITY):
        super().__init__(obj,width,height)
        self.capacity = capacity
        leaves = 1 << height
        nodes = 2*leaves-1
        self.regs['bx'] = GOT
        self.stack.clear()
        self.live_registers = ('bx',)
        self.flags = None,None  # ZF, CF
        if width == 16:
            slots = {0x24: leaves, 0x28: height, 0x34: self.capacity, 0x38: TREE, 0x3c: nodes,
                     0x7c: RESULT, 0x90: 2*leaves, 0x94: height+1}
        else:
            tree_at, leaves_at, got_at = (0x18,0x54,0xc) if width == 24 else (0x14,0x1c,8)
            slots = {tree_at: TREE, leaves_at: leaves, got_at: GOT, 0x4c: self.capacity, 0x50: nodes,
                     (0x84 if width == 24 else 0x54): 2*leaves, 0x88: height, 0xa0: RESULT,
                     0xac: height+1}
        arguments = 0x1c0 if width == 16 else 0x1d0
        slots.update({arguments: LAYER[::-1], arguments+4: TREE_ADDRESS[4:][::-1],
                      arguments+8: TREE_ADDRESS[:4][::-1], arguments+16: SEED})
        for at,value in slots.items():
            self.stack[self.base.offset+at] = (4,value)
        for index,reg in enumerate(('bp','bx','di','si'),1):
            self.stack[-4*index] = (4,self.saved[reg])
        self.stack[0] = (4,RETURN)

    def read(self, address, size):
        if self.width == 16 and address == self.base+0x34 and size == 8:
            words = (super().read(address,4), super().read(address+4,4))
            return tuple((word,byte) for word in words for byte in range(4))
        return super().read(address,size)

    def store_vec(self, offset, size, value):
        if size == 8:
            require(offset == 0 and value == tuple((word,byte) for word in (self.capacity,TREE) for byte in range(4)),
                    'builder packs the wrong i686 capacity or tree pointer')
            super().store_vec(0,4,self.capacity)
            super().store_vec(4,4,TREE)
        else:
            super().store_vec(offset,size,value)

    def call_depth(self, operation):
        return self.frame+16

    def branch_taken(self, op):
        zero, carry = self.flags
        if op in ('je','jne'):
            require(zero is not None, 'builder uses unresolved i686 ZF')
            return zero == (op == 'je')
        require(carry is not None and (op == 'jb' or op == 'ja' and zero is not None),
                'builder uses unresolved i686 unsigned flags')
        return carry if op == 'jb' else not carry and not zero

    def xstep(self, op, args):
        mask = (1 << 32)-1
        if op == 'xorl' and args[0] == args[1] and args[1].startswith('%e'):
            self.regs[args[1][2:]] = 0
            self.flags = True,False
        elif op in ('addl','subl','cmpl','testl','shll','shrl','xorl','andl','notl','incl'):
            dest = args[-1]
            left = self.xread(dest,4)
            right = self.xread(args[0],4) if len(args) == 2 else 1
            if isinstance(left, Pointer) or isinstance(right, Pointer):
                require(op in ('addl','subl'), 'builder treats an i686 pointer as an unrelated word')
                if isinstance(right,Pointer):
                    require(op == 'addl' and isinstance(left,int), 'builder adds two i686 pointers')
                    left,right = right,left
                delta = right if right < 2**31 else right-2**32
                value = left+(delta if op == 'addl' else -delta)
                self.flags = None,None
            elif op in ('shll','shrl'):
                shift = right & 31
                if not shift:
                    return
                if isinstance(left,tuple):
                    require(op == 'shrl', 'builder left-shifts an unresolved i686 word')
                    value = self.shift_octets(left,shift,4)
                    self.flags = None,None
                else:
                    value = ((left << shift) if op == 'shll' else (left >> shift)) & mask
                    bit = 32-shift if op == 'shll' else shift-1
                    self.flags = value == 0, bool((left >> bit) & 1)
            elif op == 'notl':
                value = ~left & mask
            elif op in ('addl','subl','cmpl','incl'):
                adding = op in ('addl','incl')
                value = ((left+right) if adding else (left-right)) & mask
                carry = left+right > mask if adding else left < right
                self.flags = value == 0, (self.flags[1] if op == 'incl' else carry)
            else:
                value = left ^ right if op == 'xorl' else left & right
                self.flags = value == 0,False
            if op in ('cmpl','testl'):
                return
            if '(' in dest:
                self.store(self.xaddr(dest),4,value)
            else:
                self.regs[dest[2:]] = value
        elif op == 'pxor':
            require(args[0] == args[1], 'builder uses a different i686 SIMD zeroing operation')
            self.vector_write(args[1],(0,)*16)
        else:
            super().xstep(op,args)
            if op == 'leal' and isinstance(self.regs[args[1][2:]],int):
                self.regs[args[1][2:]] &= mask

    def load_mask(self, obj, section, pc, end, op, args, refs):
        [(at,ref)] = refs
        require(op == 'movdqa' and args[0] in ('(%ebx)','(%ecx)') and self.xaddr(args[0]) == GOT
                and ref.kind == 'R_386_GOTOFF' and at == end-4 and end-pc == 8 and not ref.addend,
                'builder changes the relocated i686 SIMD mask load')
        number, origin = obj.symbols[ref.symbol]
        address = origin+obj.word(section,at,4,signed=True)
        require(address % 16 == 0 and not any(address-7 <= offset < address+16
                    for offset in obj.relocations[number]), 'builder uses an unaligned or relocated SIMD mask')
        self.vector_write(args[1],tuple(obj.word(number,address+i,1) for i in range(16)))

class I686BuilderEntry(I686ParentReduction):
    """From fast-call arguments through successful allocation and pool dispatch."""

    def __init__(self, obj, width, height, threads):
        super().__init__(obj,width,height)
        require(0 < threads < 2**32, 'builder assumes an invalid ready pool count')
        self.total = (1 << (height+1))-1
        self.threads = threads
        self.regs = self.saved | {'sp':Pointer('stack'), 'cx':RESULT, 'dx':height}
        arguments = (RETURN,LAYER[::-1],TREE_ADDRESS[4:][::-1],TREE_ADDRESS[:4][::-1],SECRET,SEED)
        self.stack = {4*i: (4,item) for i,item in enumerate(arguments)}
        self.byte_stack.clear()
        self.sign = self.overflow = None
        self.heap = None
        self.calls = []
        self.pool_reads = []
        self.cold = False

    def store(self, address, size, value):
        if address.region != TREE.region:
            super().store(address,size,value)
            return
        at = address.offset
        require(self.heap is not None and 0 <= at <= at+size <= len(self.heap)
                and value == (0,)*size and self.heap[at:at+size] == [None]*size,
                'builder zeroes a different i686 allocation span')
        self.heap[at:at+size] = [0]*size

    def branch_taken(self, op):
        if op == 'jae':
            require(self.flags[1] is not None, 'builder uses unresolved i686 carry')
            return not self.flags[1]
        return super().branch_taken(op)

    def xstep(self, op, args):
        if op == 'mull':
            result = self.regs['ax']*self.xread(args[0],4)
            self.regs['ax'],self.regs['dx'] = result % 2**32,result >> 32
            self.overflow = self.regs['dx'] != 0
            self.flags = None,self.overflow
            self.sign = None
        elif op in ('seto','sets','setae'):
            bit = {'seto': self.overflow, 'sets': self.sign,
                   'setae': None if self.flags[1] is None else not self.flags[1]}[op]
            require(bit is not None, 'builder uses an unresolved i686 setcc flag')
            super().xstep('movb',[f'${int(bit)}',args[0]])
        elif op == 'orb':
            source,dest = (self.xread(item,1) for item in args)
            left = source[0] if isinstance(source,tuple) else source
            right = dest[0] if isinstance(dest,tuple) else dest
            value = left | right
            self.flags = value == 0,False
            self.sign,self.overflow = bool(value&128),False
            super().xstep('movb',[f'${value}',args[1]])
        elif op == 'cmovbl':
            carry = self.flags[1]
            require(carry is not None, 'builder clamps the worker count with unresolved carry')
            if carry:
                super().xstep('movl',args)
        elif op == 'decl':
            super().xstep(op,args)
            value = self.xread(args[0],4)
            self.flags = value == 0,self.flags[1]
            self.sign,self.overflow = value >= 2**31,value == 2**31-1
        elif op == 'testl':
            left,right = (self.xread(item,4) for item in args)
            if isinstance(left,Pointer) or isinstance(right,Pointer):
                require(left == right == TREE and self.heap is not None,
                        'builder tests a different i686 allocation result')
                self.flags = False,False
                self.sign = None
            else:
                super().xstep(op,args)
                self.sign = bool((left&right) >> 31)
            self.overflow = False
        else:
            super().xstep(op,args)

    def pic_relocation(self, obj, section, pc, end, op, args, refs):
        ((at,ref),) = refs
        addend = obj.word(section,at,4,signed=True)
        require(ref.addend == 0 and at == end-4 and end == pc+6, 'builder changes the i686 GOT field')
        if ref.kind == 'R_386_GOTPC':
            dest = args[1][2:]
            require(op == 'addl' and ref.symbol == '_GLOBAL_OFFSET_TABLE_'
                    and self.regs[dest] == Pointer('local return',at-addend)
                    and int(args[0][1:],0) == addend,
                    'builder changes the i686 GOT thunk base')
            self.regs[dest] = GOT
            self.flags = None,None
        else:
            require(ref.kind == 'R_386_GOTOFF' and op == 'movl' and args[1] == '%eax'
                    and self.xaddr(args[0]) == GOT+addend,
                    'builder loads the i686 pool through a different GOT operand')
            (pool,) = [name for name in obj.symbols if name.startswith('_R') and '4pool11PARALLELISM' in name]
            region,origin = obj.symbols[pool]
            target,offset = obj.symbols[ref.symbol]
            field = offset+addend-origin
            require(target == region and field in (0,4), 'builder observes a different i686 OnceLock field')
            if field == 0:
                require(not self.pool_reads, 'builder reloads the i686 pool state')
                self.regs['ax'] = 3 if self.cold else 0
                self.pool_reads.append('state')
            else:
                expected = ['state','init'] if self.cold else ['state']
                require(self.pool_reads == expected, 'builder reads worker count before ready state')
                self.regs['ax'] = self.threads
                self.pool_reads.append('workers')

    def call(self, obj, section, pc, end, args, refs, vec_helper):
        require(obj.word(section,pc,1) == 0xe8 and end == pc+5, 'builder changes the i686 call encoding')
        if not refs:
            require(args == [hex(end)] and obj.word(section,pc+1,4) == 0 and not self.calls,
                    'builder changes its local i686 call-and-pop thunk')
            self.regs['sp'] += -4
            self.store(self.regs['sp'],4,Pointer('local return',end))
            return
        ((at,ref),) = refs
        stack = self.regs['sp']
        require(args == [hex(pc+1)] and at == pc+1 and obj.word(section,at,4,signed=True) == -4
                and ref.addend == 0 and stack.offset in (self.base.offset,self.base.offset-16)
                and (stack.offset+12)%16 == 0 and self.regs['bx'] == GOT,
                'builder changes its i686 call operands or frame')
        returned = None
        outgoing = self.base+(-16)
        if self.width == 16:
            out,zero = (self.regs[r] for r in ('cx','dx'))
            require(ref.kind == 'R_386_PC32' and obj.symbols.get(ref.symbol) == vec_helper.entry
                    and stack == outgoing and not self.calls
                    and out == self.base+0x34 and zero == self.base+0xc0
                    and self.read(stack,4) == self.total and self.bytes_at(zero,self.width) == (0,)*self.width,
                    'builder changes its i686 zero Vec request')
            self.heap = [0]*(self.width*self.total)
            capacity,length = vec_helper.outcomes[self.read(stack,4)]
            for i,word in enumerate((capacity,TREE,length)):
                self.store(out+4*i,4,word)
            self.calls.append('from_elem')
        else:
            require(ref.kind == 'R_386_PLT32', 'builder changes the i686 allocation import')
            if ref.symbol.endswith('35___rust_no_alloc_shim_is_unstable_v2'):
                require(not self.calls and stack == self.base, 'builder changes the i686 allocation shim')
                self.calls.append('shim')
            else:
                require(ref.symbol.endswith('12___rust_alloc') and self.calls == ['shim']
                        and stack == outgoing and self.read(stack,4) == self.width*self.total
                        and self.read(stack+4,4) == 1,
                        'builder allocates a different i686 span or alignment')
                self.heap = [None]*(self.width*self.total)
                self.calls.append('alloc')
                returned = TREE
        self.clear_volatile()
        self.flags = None,None
        self.sign = self.overflow = None
        if returned is not None:
            self.regs['ax'] = returned

    def initialize_pool(self, obj, section, pc, end, op, args, refs, initializer):
        ((at,ref),) = refs
        require(op == 'calll' and args == [hex(pc+1)] and end == pc+5 and at == pc+1
                and obj.word(section,pc,1) == 0xe8 and obj.word(section,at,4,signed=True) == -4
                and ref.kind == 'R_386_PC32' and not ref.addend and obj.symbols[ref.symbol] == initializer.entry
                and self.threads in initializer.counts
                and self.regs['sp'] == self.base and self.regs['bx'] == GOT
                and self.cold and self.pool_reads == ['state'],
                'builder calls a different i686 cold-pool initializer')
        self.pool_reads.append('init')
        self.clear_volatile()
        self.flags = None,None

    def ready(self, leaf):
        leaves = 1 << self.height
        fallback = leaf is not None
        require(self.regs['sp'] == self.base and self.heap == [0]*(self.width*self.total)
                and self.calls == (['from_elem'] if self.width == 16 else ['shim','alloc']),
                'builder does not establish the i686 zeroed Vec and stack frame')
        expected = ['state','init','workers'] if self.cold else ['state','workers']
        require(self.pool_reads == ([] if leaves < 16 else expected) and
                fallback == (leaves < 16 or min(self.threads,leaves//4) < 2),
                'builder chooses a different i686 fallback or pool path')
        if fallback:
            leaf.regs = self.regs.copy()
            leaf.stack = self.stack.copy()
            leaf.byte_stack = self.byte_stack.copy()
            leaf.compare = self.compare.copy()
        else:
            worker_reg = 'si' if self.width == 16 else 'bp'
            require(self.regs[worker_reg] == min(self.threads,leaves//4),
                    'builder passes a different i686 effective worker count')


def replay_i686_entry(obj, section, code, ends, refs, cut, width, height, threads, vec_helper, leaf=None, *, initializer=None):
    state = I686BuilderEntry(obj,width,height,threads)
    # The first block after the complete sequential return starts chunk planning.
    ret = next(pc for pc in sorted(code) if pc > cut and code[pc][0] == 'retl')
    pool = ends[ret]
    worker = '%esi' if width == 16 else '%ebp'
    require(code[pool][0] == 'leal' and code[pool][1][0] == f'(,{worker},4)',
            'builder changes the first i686 chunk planning operation')
    cold_call,cold_stub = (None,set()) if initializer is None else cold_pool_stub(obj,code,ends,refs,initializer)
    state.cold = initializer is not None
    pc = 0
    for _ in range(256+8*state.total):
        if pc in (cut,pool):
            require((pc == cut) == (leaf is not None), 'builder reaches a different i686 dispatch edge')
            state.ready(leaf)
            return (state,pool) if pc == pool else None
        require(0 <= pc < cut or pc in cold_stub, f'builder i686 entry takes an unchecked edge at {pc:#x}')
        op,args = code[pc]
        nxt = ends[pc]
        try:
            if pc == cold_call:
                state.initialize_pool(obj,section,pc,nxt,op,args,refs[pc],initializer)
            elif op == 'calll':
                state.call(obj,section,pc,nxt,args,refs[pc],vec_helper)
            elif refs[pc]:
                state.pic_relocation(obj,section,pc,nxt,op,args,refs[pc])
            elif op == 'jmp':
                nxt = int(args[0],16)
            elif op in ('je','jne','jb','ja','jae'):
                if state.branch_taken(op):
                    nxt = int(args[0],16)
            else:
                state.xstep(op,args)
        except (ValueError, KeyError, TypeError) as error:
            raise ValueError(f'i686 builder entry width {width}, height {height}, threads {threads}, pc {pc:#x}: {error}') from error
        pc = nxt
    raise ValueError('i686 builder entry replay did not reach a dispatch edge')


def replay(machine, obj, section, code, ends, calls, refs, start, inner_backedge, commit, stop, *, entry=None):
    pc = start if entry is None else entry
    executed = set()
    for _ in range(200*len(machine.tree)//machine.width):
        executed.add(pc)
        if pc == stop:
            require(code[pc] == (('blr' if machine.power else 'retl'),[]) and not refs[pc], 'builder changes its return instruction')
            machine.returned_vec()
            return executed
        require(start <= pc <= ends[inner_backedge] or commit <= pc < stop,
                f'builder parent path leaves its checked range at {pc:#x}')
        op, args = code[pc]
        nxt = ends[pc]
        if pc in calls:
            machine.invoke(calls[pc],nxt)
            if machine.power:
                machine.cr_bits.clear()
            else:
                machine.flags = None,None
        elif refs[pc]:
            require(not machine.power, 'builder parent path has an unexpected relocation')
            machine.load_mask(obj,section,pc,nxt,op,args,refs[pc])
        else:
            if op in ('b','jmp'):
                nxt = int(args[0],16)
            elif op in ('bt','bf'):
                bit = int(args[0])
                if bit in machine.cr_bits:
                    taken = machine.cr_bits.pop(bit) == (op == 'bt')
                else:
                    taken = machine.branch(op,args)
                if pc == inner_backedge:
                    require(taken == machine.finish_parent(), 'builder parent loop exits at a different ordinal')
                if taken:
                    nxt = int(args[1],16)
            elif op in ('ja','jb','je','jne'):
                taken = machine.branch_taken(op)
                if pc == inner_backedge:
                    require(taken == machine.finish_parent(), 'builder parent loop exits at a different ordinal')
                if taken:
                    nxt = int(args[0],16)
            else:
                try:
                    (machine.pstep if machine.power else machine.xstep)(op,args)
                except (ValueError, KeyError, TypeError) as error:
                    raise ValueError(f'parent instruction {pc:#x} {op} {args}: {error}') from error
        pc = nxt
    raise ValueError('native scalar SHAKE parent reduction did not terminate')


def check(obj, width, symbol, section, code, ends, refs, leaf_backedge, parent_cases, alternate=(), parallel=()):
    power = obj.order == 'big'
    names = {}
    for name in obj.symbols:
        if name.startswith('_R'):
            for op in ('absorb','finish'):
                if '6Sponge6'+op in name:
                    require(op not in names, 'builder Sponge entry is ambiguous')
                    names[op] = name
    sponge = {obj.symbols[name]: op for op,name in names.items()}
    calls = {}
    for pc, relocs in refs.items():
        if code[pc][0] == ('bl' if power else 'calll') and any(ref.symbol in (*names.values(),'memset') for _,ref in relocs):
            op,args = code[pc]
            calls[pc] = target_call(obj,section,pc,op,args,ends[pc],relocs,symbol,sponge)
    finish, = [pc for pc,op in calls.items() if op == 'finish']
    inner_backedge = next(pc for pc in sorted(code) if pc > finish and code[pc][0] == ('bf' if power else 'jne'))
    start = ends[leaf_backedge]
    guard = next(pc for pc in sorted(code) if pc >= start and code[pc][0] == ('bt' if power else 'je'))
    commit = int(code[guard][1][-1],16)
    stop = next(pc for pc in sorted(code) if pc >= commit and code[pc][0] == ('blr' if power else 'retl'))
    require(list(calls.values()) == (['memset'] if power else [])+['absorb']*4+['finish'],
            'builder uses a different parent call schedule')
    executed = set()
    cases = [(machine,start) for machine in [*parent_cases,*alternate]]+list(parallel)
    for machine,entry in cases:
        try:
            executed.update(replay(machine,obj,section,code,ends,calls,refs,start,inner_backedge,commit,stop,
                                   entry=entry))
        except (ValueError, KeyError, TypeError) as error:
            raise ValueError(f'{obj.order} endian parent reduction width {width}, height {machine.height}: {error}') from error
    parents = sum((1 << machine.height)-1 for machine in parent_cases)
    if power:
        index_write = next(pc for pc,(op,args) in code.items() if finish < pc < inner_backedge
                           and op == 'std' and args[1] in ('0(23)','0(30)'))
        type_pack = next(pc for pc,(op,args) in code.items() if start <= pc < finish
                         and op == 'rldic' and args[2:] == ['33','30'])
        opcode,args = code[type_pack]
        tests = ((inner_backedge, ('bt',code[inner_backedge][1])),
                 (type_pack, (opcode,[*args[:2],'32',args[3]])),
                 (index_write, ('std',[code[index_write][1][0],'1'+code[index_write][1][1][1:]])),
                 (stop-8, ('mtlr',['12'])))
    else:
        index_write = next(pc for pc,(op,args) in code.items() if finish < pc < inner_backedge
                           and op == 'movq' and not args[1].endswith('(%esp)') and '(' in args[1])
        op,(register,address) = code[index_write]
        disp,base = address.split('(',1)
        type_pack = next(pc for pc,(op,args) in code.items() if start <= pc < finish
                         and op == 'movl' and args[0] == '$0x2000000')
        tests = ((inner_backedge, ('je',code[inner_backedge][1])),
                 (type_pack, ('movl',['$0x1000000',code[type_pack][1][1]])),
                 (index_write, (op,[register,hex(int(disp or '0',0)+1)+'('+base])),
                 (stop-1, ('popl',['%edi'])))
    for pc,instruction in tests:
        mutated = dict(code)
        mutated[pc] = instruction
        try:
            machine = type(parent_cases[0])(obj,width,parent_cases[0].height)
            replay(machine,obj,section,mutated,ends,calls,refs,
                   start,inner_backedge,commit,stop)
        except ValueError:
            continue
        raise ValueError(f'native scalar SHAKE parent reduction accepted an altered instruction at {pc:#x}')
    return parents,len(tests),executed
