"""Check both ticket-claim sites and normal exhaustion in the scalar chunk body."""

from copy import deepcopy
from pathlib import Path
import runpy


HERE = Path(__file__).parent
MACHINE = runpy.run_path(str(HERE/'publication_scalar_xmss.py'))
WIDE_ALLOC = runpy.run_path(str(HERE/'publication_scalar_chunk_alloc.py'))
FILL_LEAVES = runpy.run_path(str(HERE/'publication_scalar_chunk_leaves.py'))
CHUNK_INIT = runpy.run_path(str(HERE/'publication_scalar_chunk_init.py'))
Machine, Pointer, require = (MACHINE[name] for name in ('Machine','Pointer','require'))
CAPTURE = Pointer('chunk closure')
TICKET = Pointer('shared chunk ticket')
VEC = Pointer('captured slot Vec')
CHUNK = Pointer('captured chunk size')
LEAVES = Pointer('captured leaf count')
ADDRESS = Pointer('captured address')
GOT = Pointer('GOT')
RETURN = Pointer('return address')

# First instruction of the recurrent claim, followed by the two productive
# successors. These are local boundaries in the pinned scalar object bodies.
CUTS = {
    False: {16:(0x60,0x2e,0x7a),24:(0x237,0x32,0x5a),32:(0x241,0x32,0x55)},
    True: {16:(0x1c0,0x80,0xac),24:(0x270,0x78,0xb8),32:(0x254,0x78,0x9c)},
}
RANGES = {
    False: {16:(0xa3,'di','ax'),24:(0x74,'di','si'),32:(0x73,'di','bp')},
    True: {16:(0xd0,'17','5'),24:(0xd8,'14','31'),32:(0xbc,'16','15')},
}


class Claim(Machine):
    def __init__(self,obj,width,count,chunk,leaves,ticket,retries):
        super().__init__(obj,width,{})
        self.word = obj.pointer
        self.count = count
        self.chunk = chunk
        self.leaves = leaves
        self.ticket = ticket
        self.retries = retries
        self.attempts = 0
        self.increments = 0
        self.reservation = None
        self.comparisons = 0
        self.entry_sp = Pointer('stack')
        names = (('2',*(str(i) for i in range(14,32)),'v31') if self.power else ('bp','bx','di','si'))
        self.saved = {name: Pointer(f'incoming {name}') for name in names}
        self.regs.update(self.saved)
        self.regs[self.sp] = self.entry_sp
        self.regs['3' if self.power else 'cx'] = CAPTURE
        self.link = RETURN
        self.pic = None
        self.secret,self.public = Pointer('secret seed'),Pointer('public seed')
        tree = tuple(('tree address',i) for i in range(8))
        layer = tuple(('layer',i) for i in range(4))
        self.captured_address = tree+layer if self.power else tree[::-1]+layer[::-1]
        if not self.power:
            self.stack[self.entry_sp.offset] = (4,RETURN)

    def read_input(self,address,size,word):
        if address.region == ADDRESS.region:
            require((address.offset,size) in (((0,8),(8,4)) if self.power else ((0,4),(4,4),(8,4))),
                    'chunk leaf reads outside the captured tree and layer')
            return self.captured_address[address.offset:address.offset+size]
        require(size == word, 'chunk claim reads a partial capture word')
        if address == CAPTURE:
            return TICKET
        if address == CAPTURE+word:
            return VEC
        if address == CAPTURE+2*word:
            return CHUNK
        if address == CAPTURE+3*word:
            return LEAVES
        if address.region == CAPTURE.region and address.offset in range(4*word,7*word,word):
            return (self.secret,self.public,ADDRESS)[address.offset//word-4]
        if address == CHUNK:
            return self.chunk
        if address == LEAVES:
            return self.leaves
        if address == VEC+word:
            return Pointer('chunk slot allocation')
        require(address == VEC+2*word and self.increments == 1,
                'chunk claim reads outside the captured slot count')
        return self.count

    def store(self,address,size,value):
        if self.power and address == self.entry_sp+16:
            require(size == 8 and value == RETURN, 'chunk claim changes the ELFv1 saved link')
            self.stack[address.offset] = (size,value)
        else:
            super().store(address,size,value)

    def compare_count(self,old,count):
        require(self.increments == 1 and count == self.count and old == self.ticket-1
                and isinstance(old,int) and type(count) is int,
                'chunk claim compares another result or count')
        self.comparisons += 1
        self.compare[0] = old,count

    def intel(self,obj,section,pc,nxt,op,args,refs):
        if refs:
            ((at,ref),) = refs
            src,dest = args
            require(op == 'addl' and ref.kind == 'R_386_GOTPC' and not ref.addend
                    and ref.symbol == '_GLOBAL_OFFSET_TABLE_' and at == pc+2 and nxt == pc+6
                    and self.pic is not None and self.regs[dest[2:]] == Pointer('instruction',self.pic)
                    and int(src[1:],0) == obj.word(section,at,4,signed=True) == at-self.pic,
                    'chunk claim uses a different PIC thunk')
            self.regs[dest[2:]] = GOT
        elif op == 'calll':
            require(self.pic is None and args == [hex(nxt)] and nxt == pc+5
                    and obj.word(section,pc,5) == 0xe8, 'chunk claim branches away from its local PIC thunk')
            self.pic = nxt
            self.regs['sp'] += -4
            self.store(self.regs['sp'],4,Pointer('instruction',nxt))
        elif op == 'popl':
            (dest,) = args
            self.regs[dest[2:]] = self.read(self.regs['sp'],4)
            self.regs['sp'] += 4
        elif op == 'lock':
            require(not self.locked and not self.increments, 'chunk claim repeats the lock prefix')
            self.locked = True
        elif op == 'xaddl':
            reg,mem = args
            require(self.locked and self.xaddr(mem) == TICKET and self.xread(reg,4) == 1,
                    'chunk claim exchanges a different ticket or increment')
            self.regs[reg[2:]] = self.ticket
            self.ticket += 1
            self.increments += 1
            self.locked = False
        elif op == 'cmpl':
            rhs,lhs = args
            require(self.xaddr(rhs) == VEC+8, 'chunk claim compares a different slot length')
            self.compare_count(self.xread(lhs,4),self.xread(rhs,4))
        else:
            self.xstep(op,args)

    def power_step(self,op,args):
        if op == 'mflr':
            self.regs[args[0]] = self.link
        elif op == 'mtlr':
            self.link = self.regs[args[0]]
        elif op == 'stdu':
            src,mem = args
            address = self.paddr(mem)
            require(src == '1' and mem.endswith('(1)') and self.regs['1'] == self.entry_sp
                    and address.offset < 0 and address.offset%16 == 0,
                    'chunk claim changes the ELFv1 frame allocation')
            self.regs['1'] = address
            self.store(address,8,self.entry_sp)
        elif op in ('ldarx','stdcx.'):
            reg,base,index = args
            require(base == '0' and self.regs[index] == TICKET and self.increments == 0,
                    'chunk claim reserves a different ticket')
            if op == 'ldarx':
                require(self.reservation is None, 'chunk claim replaces a live reservation')
                self.reservation = self.ticket
                self.regs[reg] = self.ticket
            else:
                self.attempts += 1
                require(self.reservation == self.ticket and self.regs[reg] == self.ticket+1,
                        'chunk claim conditionally stores a different increment')
                self.reservation = None
                success = self.attempts > self.retries
                self.ticket += int(success)
                self.increments += int(success)
                self.compare[0] = int(success),1
        elif op == 'cmpld':
            lhs,rhs = args
            self.compare_count(self.regs[lhs],self.regs[rhs])
        else:
            self.pstep(op,args)

    def next_claim(self,ticket,retries):
        self.ticket,self.retries = ticket,retries
        self.increments = self.comparisons = self.attempts = 0

    def finish(self,initial):
        require(self.ticket == initial+1 and self.increments == self.comparisons == 1
                and (not self.power or self.attempts == self.retries+1 and self.reservation is None)
                and (self.power or not self.locked), 'chunk claim does not consume exactly one ticket')

    def finish_return(self):
        require(self.regs[self.sp] == self.entry_sp and all(self.regs[name] == v for name,v in self.saved.items())
                and (self.link if self.power else self.read(self.entry_sp,4)) == RETURN,
                'chunk closure changes the exhaustion return frame')


def replay(state,obj,section,code,ends,refs,pc,work):
    initial = state.ticket
    for _ in range(96):
        op,args = code[pc]
        nxt = ends[pc]
        try:
            if pc == work:
                require(initial < state.count, 'exhausted chunk reaches its fill body')
                state.finish(initial)
                return True
            if op in ('blr','retl'):
                require(initial >= state.count, 'productive chunk returns as exhausted')
                require(not args and not refs[pc] and
                        (obj.word(section,pc,4) == 0x4e800020 if state.power else obj.word(section,pc,1) == 0xc3),
                        'chunk closure uses a different return instruction')
                state.finish(initial)
                state.finish_return()
                return False
            if op in ('b','jmp'):
                require(not refs[pc], 'chunk claim jumps outside its own body')
                nxt = int(args[0],16)
            elif op in ('bt','bf','bf-','jae','jb'):
                require(not refs[pc], 'chunk claim branches outside its own body')
                old,count = state.compare[0]
                if state.power:
                    bit,target = args
                    require(bit == ('2' if op == 'bf-' else '0'), 'chunk claim changes its branch condition')
                    taken = old != count if bit == '2' else ((old < count) == (op == 'bt'))
                else:
                    (target,) = args
                    taken = (old < count) == (op == 'jb')
                if taken:
                    nxt = int(target,16)
            elif state.power:
                require(not refs[pc], 'chunk claim uses an unexpected relocation')
                state.power_step(op,args)
            else:
                state.intel(obj,section,pc,nxt,op,args,refs[pc])
        except (ValueError,KeyError,TypeError) as error:
            raise ValueError(f'chunk claim width {state.width} at {pc:#x} {op} {args}: {error}') from error
        pc = nxt
    raise ValueError('chunk claim does not reach its fill or exhaustion boundary')


def replay_range(state,code,ends,refs,pc):
    final,start_reg,size_reg = RANGES[state.power][state.width]
    for _ in range(64):
        if pc == final:
            ticket = state.ticket-1
            start = ticket*state.chunk
            size = min(start+state.chunk,state.leaves)-start
            require(0 < size <= state.chunk and state.regs[start_reg] == start and state.regs[size_reg] == size,
                    'chunk fill computes a different start or clipped size')
            return
        op,args = code[pc]
        nxt = ends[pc]
        try:
            require(not refs[pc], 'chunk fill range unexpectedly calls out of line')
            if op == 'jmp':
                nxt = int(args[0],16)
            elif state.power:
                if op == 'bt':
                    bit,target = args
                    require(bit == '0', 'chunk fill uses a different clip condition')
                    lhs,rhs = state.compare[0]
                    if lhs < rhs:
                        nxt = int(target,16)
                elif op == 'lis':
                    dest,imm = args
                    state.regs[dest] = (int(imm)<<16) % 2**64
                elif op in ('ori','oris'):
                    dest,src,imm = args
                    state.regs[dest] = state.regs[src] | (int(imm) << (16 if op == 'oris' else 0))
                elif op == 'vxor':
                    dest,lhs,rhs = args
                    require(lhs == rhs and 'v'+lhs in state.regs, 'chunk fill uses a different vector initializer')
                    state.regs['v'+dest] = (0,)*16
                else:
                    state.pstep(op,args)
            elif op == 'cmovael':
                lhs,rhs = state.compare[0]
                if lhs >= rhs:
                    state.xstep('movl',args)
            else:
                state.xstep(op,args)
        except (ValueError,KeyError,TypeError) as error:
            raise ValueError(f'chunk range width {state.width} at {pc:#x} {op} {args}: {error}') from error
        pc = nxt
    raise ValueError('chunk fill does not reach its range boundary')


def replay_zero_alloc(state,obj,section,code,ends,refs,vec_helper):
    pc = RANGES[state.power][16][0]
    for _ in range(12):
        op,args = code[pc]
        nxt = ends[pc]
        if refs[pc]:
            ((at,ref),) = refs[pc]
            index,offset = obj.symbols[ref.symbol]
            require((index,offset+ref.addend) == vec_helper.entry,
                    'chunk allocation calls a different zero Vec constructor')
            stack = state.regs[state.sp]
            if state.power:
                out,element,length = (state.regs[reg] for reg in ('3','4','5'))
                require(op == 'bl' and at == pc and nxt == pc+4 and args == [hex(pc)]
                        and ref.kind == 'R_PPC64_REL24' and obj.word(section,pc,4) == 0x48000001
                        and state.regs['2'] == state.saved['2'] and stack.offset%16 == 0
                        and out == stack+136 and element == stack+176,
                        'chunk allocation changes the ELFv1 zero Vec arguments')
            else:
                out,element = state.regs['cx'],state.regs['dx']
                length = state.read(stack,4)
                require(op == 'calll' and at == pc+1 and nxt == pc+5 and args == [hex(pc+1)]
                        and ref.kind == 'R_386_PC32' and not ref.addend and obj.word(section,pc,1) == 0xe8
                        and obj.word(section,at,4,signed=True) == -4 and (stack.offset+12)%16 == 0
                        and out == stack+112 and element == stack+32,
                        'chunk allocation changes the i686 zero Vec arguments')
            start = (state.ticket-1)*state.chunk
            size = min(start+state.chunk,state.leaves)-start
            require(length == size and vec_helper.outcomes.get(length) == (size,size)
                    and state.read(element,16) in (0,(0,)*16),
                    'chunk allocation supplies a different zero element or count')
            buffer = Pointer(f'private chunk buffer {state.ticket-1}')
            if state.power:
                low,high = stack.offset+8,stack.offset+112
                state.stack = {at:item for at,item in state.stack.items() if at+item[0] <= low or high <= at}
                state.byte_stack = {at:byte for at,byte in state.byte_stack.items() if not low <= at < high}
                state.link = Pointer('local return',nxt)
            state.clear_volatile()
            for i,value in enumerate((size,buffer,size)):
                state.store(out+i*state.word,state.word,value)
            return nxt,buffer
        try:
            (state.pstep if state.power else state.xstep)(op,args)
        except (ValueError,KeyError,TypeError) as error:
            raise ValueError(f'chunk zero allocation at {pc:#x} {op} {args}: {error}') from error
        pc = nxt
    raise ValueError('chunk allocation does not reach the checked zero Vec constructor')


def prepare(objdump,path,obj,instruction_ends,width,vec_helper,backend,callbacks):
    power = obj.order == 'big'
    (name,) = [name for name in obj.symbols if name.startswith('_RNC')
               and f'9shake_ops21build_leaves_parallelKj{width:x}_Es_0' in name]
    section,entry = obj.symbols['.text.'+name]
    decode = runpy.run_path(str(HERE/('publication_powerpc.py' if power else 'publication_x86.py')))['decode']
    code,_ = decode(objdump,path,name,*(['.text.'] if power else []))
    ends = instruction_ends(objdump,path,obj.sections[section],obj)
    require(entry == min(code) == 0 and set(code) == set(ends), 'chunk claim has incomplete native decoding')
    refs = {pc: obj.code_relocations(section,pc,ends[pc]) for pc in code}
    recurrent,first_work,recurrent_work = CUTS[power][width]
    target = 'powerpc64-unknown-linux-gnu' if power else 'i686-unknown-linux-gnu'
    initializer = CHUNK_INIT['binding'](objdump,path,obj,target,width,backend,callbacks)

    def productive(state,work,mutation=None):
        replay_range(state,code,ends,refs,work)
        ready = deepcopy(state)
        if width == 16:
            entry,buffer = replay_zero_alloc(ready,obj,section,code,ends,refs,vec_helper)
        else:
            buffer = WIDE_ALLOC['replay'](ready,obj,section,code,ends,refs,RANGES[power][width][0])
            entry = WIDE_ALLOC['ENDS'][power][width]
        selected = code
        if mutation is not None:
            pc,instruction = FILL_LEAVES[mutation](state,code)
            selected = dict(code)
            selected[pc] = instruction
        length = FILL_LEAVES['replay'](ready,obj,section,selected,ends,refs,entry,buffer,initializer,recurrent)
        return length,ready

    def check(count,chunk=4,leaves=None,mutations=False):
        leaves = count*chunk if leaves is None else leaves
        require(1 < count <= 128 and 4 <= chunk and leaves <= 512 and count == (leaves+chunk-1)//chunk,
                'chunk claim receives invalid prepared geometry')
        live = Claim(obj,width,count,chunk,leaves,0,0)
        replay(live,obj,section,code,ends,refs,entry,first_work)
        leaves_checked,continued = productive(live,first_work)
        for ticket in (count-1,count,count+1):
            state = Claim(obj,width,count,chunk,leaves,ticket,int(power))
            if replay(state,obj,section,code,ends,refs,entry,first_work):
                leaves_checked += productive(state,first_work)[0]
        for ticket in (1,count-1,count,count+1):
            state = deepcopy(continued)
            state.next_claim(ticket,int(power))
            if replay(state,obj,section,code,ends,refs,recurrent,recurrent_work):
                leaves_checked += productive(state,recurrent_work)[0]
        if mutations:
            if power:
                first_atomic = min(pc for pc in code if code[pc][0] == 'ldarx')
                increment = ends[first_atomic]
                op,args = code[increment]
                require(op == 'addi' and args[-1] == '1', 'chunk claim lacks its native increment')
            else:
                (increment,) = [pc for pc,(op,args) in code.items()
                                if pc < first_work and op == 'movl' and args[0] == '$0x1']
                op,args = code[increment]
            changed = dict(code)
            changed[increment] = (op,[*args[:-1],'2'] if power else ['$0x2',args[1]])
            try:
                replay(Claim(obj,width,count,chunk,leaves,0,0),obj,section,changed,ends,refs,entry,first_work)
            except ValueError as error:
                require('different increment' in str(error) or 'different ticket or increment' in str(error),
                        'chunk claim rejects a mutated increment for an unrelated reason')
            else:
                raise ValueError('chunk claim accepts a mutated increment')
            range_end = RANGES[power][width][0]
            (subtract,) = [pc for pc,following in ends.items() if following == range_end]
            op,args = code[subtract]
            require(op == ('sub' if power else 'subl'), 'chunk range lacks its final subtraction')
            changed = dict(code)
            changed[subtract] = op,[args[0],args[1],args[1]] if power else [args[1],args[1]]
            state = Claim(obj,width,count,chunk,leaves,0,0)
            replay(state,obj,section,code,ends,refs,entry,first_work)
            try:
                replay_range(state,changed,ends,refs,first_work)
            except ValueError as error:
                require('different start or clipped size' in str(error),
                        'chunk range rejects a mutated size for an unrelated reason')
            else:
                raise ValueError('chunk range accepts a mutated size')
            if width != 16:
                for pc,instruction,failure in WIDE_ALLOC['mutations'](live,code,ends,refs):
                    changed = dict(code)
                    changed[pc] = instruction
                    try:
                        WIDE_ALLOC['replay'](deepcopy(live),obj,section,changed,ends,refs,range_end)
                    except ValueError as error:
                        require(failure in str(error), 'chunk allocation rejects a mutation for an unrelated reason')
                    else:
                        raise ValueError('chunk allocation accepts a mutated instruction')
            state = Claim(obj,width,count,chunk,leaves,0,0)
            replay(state,obj,section,code,ends,refs,entry,first_work)
            try:
                productive(state,first_work,mutation='mutation')
            except ValueError as error:
                require('different digest, row or byte range' in str(error),
                        'chunk leaf rejects a mutation for an unrelated reason')
            else:
                raise ValueError('chunk leaf accepts a mutated store')
            state = Claim(obj,width,count,chunk,leaves,1,0)
            replay(state,obj,section,code,ends,refs,entry,first_work)
            try:
                productive(state,first_work,mutation='slot_mutation')
            except ValueError as error:
                require('reads a different slot flag' in str(error),
                        'chunk slot rejects a mutation for an unrelated reason')
            else:
                raise ValueError('chunk slot accepts a mutated stride')
        return 7,4 if width == 16 else 0,4 if width != 16 else 0,leaves_checked

    return check


def captured_geometry(builder):
    word = builder.word
    offset = 448 if builder.power else 0xc0 if builder.width == 16 else 0xd0
    capture = builder.base+offset
    ticket,slots,chunk,leaves = (builder.read(capture+i*word,word) for i in range(4))
    require(ticket.region == slots.region == capture.region and ticket != slots
            and ticket.offset%word == slots.offset%word == 0
            and builder.read(ticket,word) == 0, 'chunk claim is detached from its prepared capture')
    return builder.read(slots+2*word,word),builder.read(chunk,word),builder.read(leaves,word)
