"""Replay the wide scalar chunk allocation guard and complete zero fill."""

from pathlib import Path
import runpy


require = runpy.run_path(str(Path(__file__).with_name('publication_scalar_xmss.py')))['require']
SHIM = '35___rust_no_alloc_shim_is_unstable_v2'
ALLOC = '12___rust_alloc'
ENDS = {False: {24:0x147,32:0x14f}, True: {24:0x1a4,32:0x180}}
MASK32 = (1<<32)-1
MASK64 = (1<<64)-1


class Allocation:
    def __init__(self,state,size):
        self.state = state
        self.pointer = type(state.entry_sp)
        self.frame = state.regs[state.sp]
        self.buffer = self.pointer(f'private chunk buffer {state.ticket-1}')
        self.size = size
        self.written = set()
        self.calls = []
        self.stack_store = state.store
        state.store = self.store
        self.zero = self.carry = self.sign = self.overflow = None
        self.condition = {}
        self.ctr = None

    def store(self,address,size,value):
        if address.region != self.buffer.region:
            self.stack_store(address,size,value)
            return
        indices = set(range(address.offset,address.offset+size))
        require(self.calls == ['shim','alloc'] and value in (0,(0,)*size)
                and 0 <= address.offset and address.offset+size <= self.size
                and not indices & self.written, 'chunk allocation writes nonzero, duplicate, or out-of-range bytes')
        self.written.update(indices)

    def word(self,value):
        if value == self.buffer:
            return 1
        require(isinstance(value,int), 'chunk allocation treats unrelated pointer as size or null flag')
        return value

    def intel_flags(self,result,carry=False,overflow=False):
        self.zero = (result & MASK32) == 0
        self.carry = carry
        self.sign = bool(result & (1<<31))
        self.overflow = overflow

    def intel_flag_byte(self,offset,value):
        state = self.state
        saved = state.regs.get('dx',(None,)*4)
        if isinstance(saved,int):
            shift = 8*offset
            state.regs['dx'] = (saved & ~(255<<shift)) | (value<<shift)
        else:
            octets = saved if isinstance(saved,tuple) else tuple((saved,i) for i in range(4))
            state.regs['dx'] = (*octets[:offset],value,*octets[offset+1:])

    def intel(self,op,args):
        state = self.state
        if op in ('cmpl','testl'):
            rhs,lhs = (self.word(state.xread(arg,4)) for arg in args)
            if op == 'cmpl':
                value = lhs-rhs
                self.intel_flags(value,lhs<rhs,bool((lhs^rhs)&(lhs^value)&(1<<31)))
            else:
                self.intel_flags(lhs&rhs)
        elif op == 'mull':
            value = state.regs['ax']*state.xread(args[0],4)
            state.regs['ax'],state.regs['dx'] = value&MASK32,value>>32
            self.zero = self.sign = None
            self.carry = self.overflow = value > MASK32
        elif op in ('seto','sets','setae'):
            flag = {'seto':self.overflow,'sets':self.sign,
                    'setae':None if self.carry is None else not self.carry}[op]
            require(flag is not None and args[0] in ('%dh','%dl'), 'chunk allocation reads an unresolved size flag')
            self.intel_flag_byte(int(args[0] == '%dh'),int(flag))
        elif op == 'orb':
            require(args == ['%dh','%dl'], 'chunk allocation combines different size flags')
            left,right = (part[0] if isinstance(part,tuple) else part
                          for part in (state.xread('%dh',1),state.xread('%dl',1)))
            value = left | right
            self.intel_flag_byte(0,value)
            self.zero = value == 0
            self.carry = self.overflow = False
            self.sign = bool(value & 128)
        elif op == 'notl':
            (dest,) = args
            state.regs[dest[2:]] = ~state.xread(dest,4)&MASK32
        elif op == 'decl':
            (dest,) = args
            value = (state.xread(dest,4)-1)&MASK32
            state.regs[dest[2:]] = value
            self.intel_flags(value,self.carry,value == (1<<31)-1)
        elif op == 'addl':
            state.xstep(op,args)
            reg = args[1][2:]
            if isinstance(state.regs[reg],int):
                state.regs[reg] &= MASK32
        else:
            state.xstep(op,args)
            if op not in ('movl','movsd','pushl','leal') and not op.startswith('nop'):
                self.zero = self.carry = self.sign = self.overflow = None

    def power(self,op,args):
        state = self.state
        if op in ('mulhdu.','rldicl.'):
            dest,*sources = args
            if op == 'mulhdu.':
                state.regs[dest] = (state.regs[sources[0]]*state.regs[sources[1]])>>64
            else:
                state.pstep('rldicl',args)
            value = state.regs[dest]
            state.compare[0] = (value if value < 1<<63 else value-2**64),0
        elif op in ('cmpdi','cmpldi'):
            field,lhs,rhs = args if len(args) == 3 else ('0',*args)
            value = self.word(state.regs[lhs])
            if op == 'cmpdi' and value >= 1<<63:
                value -= 2**64
            state.compare[int(field)] = value,int(rhs)
        elif op == 'crorc':
            dest,left,right = map(int,args)
            self.condition[dest] = self.bit(left) or not self.bit(right)
        elif op == 'not':
            dest,src = args
            state.regs[dest] = ~state.regs[src]&MASK64
        elif op == 'mtctr':
            self.ctr = state.regs[args[0]]
            require(0 < self.ctr <= 64, 'chunk allocation uses an invalid zero-fill count')
        else:
            state.pstep(op,args)
            if op == 'add' and isinstance(state.regs[args[0]],int):
                state.regs[args[0]] &= MASK64

    def bit(self,index):
        if index in self.condition:
            return self.condition[index]
        lhs,rhs = self.state.compare[index//4]
        return (lhs<rhs,lhs>rhs,lhs==rhs)[index%4]

    def call(self,obj,section,pc,nxt,op,args,refs,code):
        ((at,ref),) = refs
        state = self.state
        stack = state.regs[state.sp]
        if state.power:
            require(op == 'bl' and at == pc and nxt == pc+4 and args == [hex(pc)]
                    and ref.kind == 'R_PPC64_REL24' and obj.word(section,pc,4) == 0x48000001
                    and code[nxt] == ('nop',[]) and state.regs['2'] == state.saved['2']
                    and stack == self.frame and stack.offset%16 == 0,
                    'chunk allocation changes the ELFv1 call frame or relocation')
        else:
            require(op == 'calll' and at == pc+1 and nxt == pc+5 and args == [hex(pc+1)]
                    and ref.kind == 'R_386_PLT32' and obj.word(section,pc,1) == 0xe8
                    and obj.word(section,at,4,signed=True) == -4 and (stack.offset+12)%16 == 0
                    and state.regs['bx'] == self.pointer('GOT'),
                    'chunk allocation changes the i686 call frame or relocation')
        require(not ref.addend, 'chunk allocation changes an import addend')
        if not self.calls:
            require(ref.symbol.endswith(SHIM) and stack == self.frame, 'chunk allocation misses its shim')
            self.calls.append('shim')
        else:
            require(self.calls == ['shim'] and ref.symbol.endswith(ALLOC), 'chunk allocation calls a different allocator')
            if state.power:
                size,align = state.regs['3'],state.regs['4']
            else:
                require(stack == self.frame+(-16), 'chunk allocation misplaces the i686 outgoing arguments')
                size,align = state.read(stack,4),state.read(stack+4,4)
            require((size,align) == (self.size,1), 'chunk allocation requests a different size or alignment')
            self.calls.append('alloc')
        state.clear_volatile()
        self.zero = self.carry = self.sign = self.overflow = None
        self.condition.clear()
        if state.power:
            # The ELFv1 linkage and outgoing parameter save area belong to the call.
            low,high = stack.offset+8,stack.offset+112
            state.stack = {at:item for at,item in state.stack.items() if at+item[0] <= low or high <= at}
            state.byte_stack = {at:byte for at,byte in state.byte_stack.items() if not low <= at < high}
            state.link = self.pointer('local return',nxt)
        if self.calls[-1] == 'alloc':
            state.regs['3' if state.power else 'ax'] = self.buffer

    def finish(self):
        state = self.state
        original = (state.regs['21'] if state.power else
                    state.read(self.frame+(4 if state.width == 24 else 0),4))
        require(self.calls == ['shim','alloc'] and len(self.written) == self.size
                and state.regs[state.sp] == self.frame and original == self.buffer
                and state.regs['3' if state.power else 'ax'] == self.buffer+(self.size-state.width),
                'chunk allocation does not deliver the fully initialized buffer')


def replay(state,obj,section,code,ends,refs,entry):
    start = (state.ticket-1)*state.chunk
    size = (min(start+state.chunk,state.leaves)-start)*state.width
    stage = Allocation(state,size)
    pc = entry
    for _ in range(90+8*(size//state.width)):
        if pc == ENDS[state.power][state.width]:
            stage.finish()
            return stage.buffer
        op,args = code[pc]
        nxt = ends[pc]
        try:
            if refs[pc]:
                stage.call(obj,section,pc,nxt,op,args,refs[pc],code)
            elif op in ('b','jmp'):
                nxt = int(args[0],16)
            elif op == 'bdnz':
                require(stage.ctr is not None and stage.ctr > 0, 'chunk allocation reaches a bad CTR backedge')
                stage.ctr -= 1
                if stage.ctr:
                    nxt = int(args[0],16)
            elif op.startswith(('bt','bf')):
                if stage.bit(int(args[0])) == op.startswith('bt'):
                    nxt = int(args[1],16)
            elif op in ('je','jne','jb','jae'):
                flag = stage.zero if op in ('je','jne') else stage.carry
                require(flag is not None, 'chunk allocation branches on an unresolved flag')
                if flag == (op in ('je','jb')):
                    nxt = int(args[0],16)
            else:
                (stage.power if state.power else stage.intel)(op,args)
        except (ValueError,KeyError,TypeError,AttributeError) as error:
            raise ValueError(f'wide chunk allocation at {pc:#x} {op} {args}: {error}') from error
        pc = nxt
    raise ValueError('wide chunk allocation does not reach the initialized boundary')


def mutations(state,code,ends,refs):
    power = state.power
    (call,) = [pc for pc,entries in refs.items() if any(ref.symbol.endswith(ALLOC) for _,ref in entries)]
    same_alignment = ('li',['4','1']) if power else ('pushl',['$0x1'])
    alignment = max(pc for pc in code if pc < call and code[pc] == same_alignment)
    (last_store,) = [pc for pc,nxt in ends.items() if nxt == ENDS[power][state.width]]
    op,args = code[last_store]
    require((op,args[1]) == (('std','0(3)') if power else ('movsd','(%eax)')),
            'chunk allocation misses the final zeroing store')
    changed_alignment = ('li',['4','2']) if power else ('pushl',['$0x2'])
    changed_store = (op,[args[0],'8(3)' if power else '0x8(%eax)'])
    return ((alignment,changed_alignment,'different size or alignment'),
            (last_store,changed_store,'duplicate, or out-of-range bytes'))
