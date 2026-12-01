"""Follow the scalar chunk fill through its WOTS calls and byte stores."""

from pathlib import Path
import runpy


HERE = Path(__file__).parent
MODULE = runpy.run_path(str(HERE/'publication_scalar_chunk_alloc.py'))
SLOT = runpy.run_path(str(HERE/'publication_scalar_chunk_slot.py'))
slot_mutation = SLOT['mutation']
Allocation, require = (MODULE[name] for name in ('Allocation','require'))
MASK64 = (1<<64)-1
EXITS = {False:{16:0x163,24:0x1e0,32:0x1ee}, True:{16:0x160,24:0x210,32:0x1fc}}
FIRST_STORES = {False:{16:0x15d,24:0x1da,32:0x1e4}, True:{16:0x154,24:0x204,32:0x1f0}}


class Leaves(Allocation):
    def __init__(self,state,buffer,size):
        super().__init__(state,size)
        self.stack_store = type(state).store.__get__(state)
        self.buffer = buffer
        self.start = (state.ticket-1)*state.chunk
        self.length = size//state.width
        self.index = self.start
        self.output = {}
        self.prefix = state.captured_address

    def store(self,address,size,value):
        if address.region != self.buffer.region:
            self.stack_store(address,size,value)
            return
        width = self.state.width
        off = address.offset
        row,within = divmod(off,width)
        expected = tuple(('chunk WOTS leaf',self.start+row,i) for i in range(within,within+size))
        require(0 <= row < self.length and row == self.index-self.start-1 and within+size <= width
                and value == expected and all(i not in self.output for i in range(off,off+size)),
                'chunk leaf stores a different digest, row or byte range')
        self.output.update((off+i,byte) for i,byte in enumerate(value))

    def power(self,op,args):
        super().power(op,args)
        if op in ('addi','mulld','sub','sldi') and isinstance(self.state.regs[args[0]],int):
            self.state.regs[args[0]] &= MASK64

    def leaf_call(self,obj,section,pc,nxt,op,args,refs,callee):
        ((at,ref),) = refs
        state = self.state
        stack = state.regs[state.sp]
        number,offset = obj.symbols[ref.symbol]
        require((number,offset+ref.addend) == callee, 'chunk leaf calls a different WOTS body')
        if state.power:
            out,sk,pk,address = (state.regs[reg] for reg in ('3','4','5','6'))
            require(op == 'bl' and at == pc and nxt == pc+4 and args == [hex(pc)]
                    and ref.kind == 'R_PPC64_REL24' and obj.word(section,pc,4) == 0x48000001
                    and state.regs['2'] == state.saved['2'] and stack == self.frame and stack.offset%16 == 0,
                    'chunk leaf changes the ELFv1 WOTS call')
            order,extent,lower = 'big',32,112
        else:
            out,sk = state.regs['cx'],state.regs['dx']
            pk,address = state.read(stack,4),state.read(stack+4,4)
            require(op == 'calll' and at == pc+1 and nxt == pc+5 and args == [hex(pc+1)]
                    and ref.kind == 'R_386_PC32' and not ref.addend and obj.word(section,pc,1) == 0xe8
                    and obj.word(section,at,4,signed=True) == -4 and stack == self.frame+(-16)
                    and (stack.offset+12)%16 == 0 and state.regs['bx'] == self.pointer('GOT'),
                    'chunk leaf changes the i686 WOTS call')
            order,extent,lower = 'little',28,8
        require(sk == state.secret and pk == state.public and self.index < self.start+self.length
                and len(self.output) == (self.index-self.start)*state.width,
                'chunk leaf passes different seeds or visits a wrong element')
        require(address.region == out.region == 'stack'
                and stack.offset+lower <= min(address.offset,out.offset)
                and address.offset <= -extent and out.offset <= -state.width
                and address.offset%(8 if state.power else 4) == 0
                and (out.offset+state.width <= address.offset or address.offset+extent <= out.offset),
                'chunk leaf uses overlapping or out-of-frame WOTS arguments')
        expected = self.prefix+(0,)*4+tuple(self.index.to_bytes(4,order))+(0,)*8
        require(all(state.read(address+i,1) == (byte if isinstance(byte,int) else (byte,))
                    for i,byte in enumerate(expected)), 'chunk leaf passes a different WOTS address')
        state.clear_volatile()
        low,high = (stack.offset+8,stack.offset+112) if state.power else (stack.offset,stack.offset+8)
        state.stack = {at:item for at,item in state.stack.items() if at+item[0] <= low or high <= at}
        state.byte_stack = {at:byte for at,byte in state.byte_stack.items() if not low <= at < high}
        if state.power:
            state.link = self.pointer('local return',nxt)
        self.zero = self.carry = self.sign = self.overflow = None
        self.condition.clear()
        result = tuple(('chunk WOTS leaf',self.index,i) for i in range(state.width))
        self.stack_store(out,state.width,result)
        self.index += 1

    def finish(self):
        require(self.index == self.start+self.length and len(self.output) == self.size
                and self.state.regs[self.state.sp] == self.frame,
                'chunk leaf loop loses a digest or changes the frame')
        return self.length


def replay(state,obj,section,code,ends,refs,entry,buffer,initializer,recurrent):
    start = (state.ticket-1)*state.chunk
    size = (min(start+state.chunk,state.leaves)-start)*state.width
    (name,) = [n for n in obj.symbols if n.startswith('_RI')
               and f'9shake_ops20wots_pk_gen_portableKj{state.width:x}_' in n]
    stage = Leaves(state,buffer,size)
    if not state.power and state.width == 16:
        # A width-16 constructor returns before the caller pops its outgoing arguments.
        stage.frame += 16
    pc = entry
    for _ in range(64+72*stage.length):
        if pc == EXITS[state.power][state.width]:
            length = stage.finish()
            SLOT['replay'](stage,obj,section,code,ends,refs,pc,initializer,recurrent)
            return length
        op,args = code[pc]
        nxt = ends[pc]
        try:
            if refs[pc]:
                stage.leaf_call(obj,section,pc,nxt,op,args,refs[pc],obj.symbols[name])
            elif op in ('bt','bf'):
                if stage.bit(int(args[0])) == (op == 'bt'):
                    nxt = int(args[1],16)
            elif op in ('je','jne'):
                require(stage.zero is not None, 'chunk leaf branches on unresolved equality')
                if stage.zero == (op == 'je'):
                    nxt = int(args[0],16)
            else:
                (stage.power if state.power else stage.intel)(op,args)
        except (ValueError,KeyError,TypeError,AttributeError) as error:
            raise ValueError(f'chunk leaf width {state.width} at {pc:#x} {op} {args}: {error}') from error
        pc = nxt
    raise ValueError('chunk leaf does not reach publication')


def mutation(state,code):
    pc = FIRST_STORES[state.power][state.width]
    op,args = code[pc]
    require(op == ('std' if state.power else 'movsd') and args[1].startswith('0(' if state.power else '('),
            'chunk leaf does not expose its native result store')
    offset = '8'+args[1][1:] if state.power else '0x8'+args[1]
    return pc,(op,[args[0],offset])
