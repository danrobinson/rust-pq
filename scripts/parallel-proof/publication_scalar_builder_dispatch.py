"""Replay prepared SHAKE jobs through ready global-pool lookup and claim."""

from copy import deepcopy
import re
import runpy
from pathlib import Path


require = runpy.run_path(str(Path(__file__).with_name('publication_scalar_xmss.py')))['require']
check_descriptor = runpy.run_path(str(Path(__file__).with_name('publication_scalar_digest.py')))['check_descriptor']
notify = runpy.run_path(str(Path(__file__).with_name('publication_scalar_builder_notify.py')))['replay']
join_caller = runpy.run_path(str(Path(__file__).with_name('publication_scalar_builder_join.py')))['caller']


class Dispatch:
    def __init__(self,state,obj,spawned,busy,retries,after_copy,iterator_drop,copy_fault=None):
        self.state = state
        self.after_copy = after_copy
        self.iterator_drop = iterator_drop
        self.copy_fault = copy_fault
        self.pointer = type(state.base)
        self.pool = self.pointer('global pool',0x20 if state.power else 0)
        self.merged = self.pointer('global pool')
        self.callback = self.pointer('chunk trampoline')
        self.spawned,self.busy,self.retries = spawned,busy,retries
        self.worker_length = state.threads-1
        require(0 <= spawned <= self.worker_length, 'dispatch uses an impossible spawned count')
        self.effective = min(state.threads,(1 << state.height)//4)
        self.workers = min(self.effective-1,spawned)
        self.width = state.width
        self.closure = state.base+(448 if state.power else 0xc0 if state.width == 16 else 0xd0)
        self.claimed = self.barrier = self.reserved = self.locked = False
        self.attempts = 0
        self.output = {}
        self.reads = []
        self.acquire = []
        self.atomic_word = (int(busy)<<24)|0x01aabb
        self.initial_word = self.atomic_word
        self.local_read,self.local_store = state.read,state.store
        state.read,state.store = self.read,self.store
        self.pool_symbol = self.symbol(obj,'4pool4POOL')
        self.spawn_symbol = self.symbol(obj,'4pool15WORKERS_SPAWNED')
        self.par_symbol = self.symbol(obj,'4pool11PARALLELISM')
        (name,) = [name for name in obj.symbols if name.startswith('_RI') and '5claim10trampoline' in name
                   and f'9shake_ops21build_leaves_parallelKj{state.width:x}_' in name]
        self.trampoline_name = name
        self.trampoline = obj.symbols[name]
        (self.direct_name,) = [name for name in obj.symbols if name.startswith('_RNC')
                               and f'9shake_ops21build_leaves_parallelKj{state.width:x}_Es_0' in name]
        self.direct = obj.symbols[self.direct_name]

    def check_callback_entries(self,obj):
        for name in (self.trampoline_name,self.direct_name):
            if self.state.power:
                check_descriptor(obj,name)
            else:
                require(obj.symbols[name] == obj.symbols['.text.'+name] and obj.symbols[name][1] == 0,
                        'dispatch uses another i686 closure entry')
        section,entry = obj.symbols['.text.'+self.trampoline_name]
        span = obj.sections[section].size
        ((at,ref),) = obj.code_relocations(section,entry,span)
        destination,origin = obj.symbols[ref.symbol]
        require(entry == 0 and (destination,origin+ref.addend) == self.direct,
                'dispatch trampoline points to another chunk closure')
        if self.state.power:
            # Relative branch without link. The capture stays in r3.
            require(span == 20 and at == 0 and ref.kind == 'R_PPC64_REL24'
                    and obj.word(section,0,4) == 0x48000000 and obj.word(section,4,16) == 0,
                    'dispatch trampoline changes the ELFv1 tail branch')
        else:
            # Load the stack argument into the fast-call register, then tail jump.
            require(span == 9 and at == 5 and ref.kind == 'R_386_PC32' and not ref.addend
                    and obj.word(section,0,5) == 0xe904244c8b and obj.word(section,5,4,signed=True) == -4,
                    'dispatch trampoline changes the i686 capture or tail branch')

    @staticmethod
    def symbol(obj,suffix):
        (name,) = [name for name in obj.symbols if name.startswith('_R') and name.endswith(suffix)]
        return obj.symbols[name]

    def read(self,address,size):
        if address.region != self.pool.region:
            return self.local_read(address,size)
        offset = address.offset-self.pool.offset
        if self.state.power and (offset,size) == (-8,4):
            self.observe('spawn state')
            return 0
        if (offset,size) == ((16,8) if self.state.power else (8,4)):
            require(self.claimed and 'length' not in self.reads, 'dispatch reads a different worker Vec length')
            self.reads.append('length')
            return self.worker_length
        raise ValueError('dispatch reads outside the checked pool fields')

    def store(self,address,size,value):
        if address.region != self.pool.region:
            return self.local_store(address,size,value)
        offset = address.offset-self.pool.offset
        require(self.claimed and offset not in self.output
                and (not self.state.power or self.barrier), 'dispatch stores outside its acquired pool')
        self.output[offset] = (size,value)

    def observe(self,what):
        require(what not in self.reads, 'dispatch repeats a pool observation')
        self.reads.append(what)

    def relocated(self,obj,section,pc,op,args,refs):
        ((at,ref),) = refs
        number,offset = obj.symbols[ref.symbol]
        if self.state.power:
            require(at == pc+2 and self.state.regs['2'] == self.state.saved['2'], 'dispatch loses the ELFv1 TOC')
            location = number,offset+ref.addend
            if ref.kind == 'R_PPC64_TOC16_HA':
                require(op == 'addis' and args[1:] == ['2','0'], 'dispatch uses another high TOC operand')
                self.state.regs[args[0]] = ('TOC field',location)
                return
            dest = args[0]
            base = args[1] if op == 'addi' else args[1][2:-1]
            high = self.state.regs[base]
            if isinstance(high,tuple) and len(high) == 3 and high[0] == 'TOC high':
                source,addend = high[1:]
                region,origin = obj.symbols[source]
                high = ('TOC field',(region,origin+addend))
            require(high == ('TOC field',location) and
                    (args[2] == '0' if op == 'addi' else args[1] == f'0({base})'),
                    'dispatch uses inconsistent low TOC operand')
            if op == 'addi':
                require(ref.kind == 'R_PPC64_TOC16_LO' and location in (self.par_symbol,self.trampoline),
                        'dispatch uses another pool base or callback relocation')
                value = self.merged if location == self.par_symbol else self.callback
            elif op == 'lwz':
                index,origin = self.pool_symbol
                require(ref.kind == 'R_PPC64_TOC16_LO' and location == (index,origin+0x58),
                        'dispatch observes the wrong PowerPC64 pool state')
                self.observe('pool state')
                value = 0
            else:
                require(op == 'ld' and ref.kind == 'R_PPC64_TOC16_LO_DS' and location == self.spawn_symbol
                        and self.acquire == ['pool state','spawn state'],
                        'dispatch uses another PowerPC64 worker count or misses acquire')
                self.observe('workers')
                value = self.spawned
        else:
            dest = args[1][2:]
            disp = obj.word(section,at,4,signed=True)
            location = number,offset+disp
            require(ref.kind == 'R_386_GOTOFF' and not ref.addend and at == pc+2
                    and self.state.xaddr(args[0]) == self.pointer('GOT')+disp,
                    'dispatch uses another i686 GOT operand')
            if op == 'leal':
                require(location in (self.pool_symbol,self.trampoline), 'dispatch uses another pool base or callback')
                value = self.pool if location == self.pool_symbol else self.callback
            else:
                require(op == 'movl', 'dispatch changes an i686 pool load')
                p,pool = self.pool_symbol
                w,spawn = self.spawn_symbol
                if location == (p,pool+0x38):
                    self.observe('pool state')
                    value = 0
                elif location == self.spawn_symbol:
                    self.observe('spawn state')
                    value = 0
                else:
                    require(location == (w,spawn+4) and self.reads == ['pool state','spawn state'],
                            'dispatch uses another i686 worker count')
                    self.observe('workers')
                    value = self.spawned
        self.state.regs[dest] = value

    def power_step(self,op,args):
        state = self.state
        if op == 'isync':
            require(len(self.acquire) < 2 and self.reads == ['pool state','spawn state'][:len(self.acquire)+1],
                    'dispatch uses a different acquire observation')
            self.acquire.append(self.reads[-1])
        elif op == 'lwsync':
            require(self.claimed and not self.barrier, 'dispatch changes its acquired-job barrier')
            self.barrier = True
        elif op == 'not' and isinstance(state.regs[args[1]],self.pointer):
            require(state.regs[args[1]] == self.pool+80, 'dispatch masks the wrong busy address')
            # Pool starts at ABI alignment eight, so the low bits are known.
            state.regs[args[0]] = ~80 & (2**64-1)
        elif op == 'lwarx':
            require(args[1] == '0' and state.regs[args[2]] == self.pool+80 and not self.reserved and not self.claimed,
                    'dispatch reserves a different busy word')
            state.regs[args[0]] = self.atomic_word
            self.reserved = True
        elif op == 'srw':
            r,lhs,rhs = args
            state.regs[r] = (state.regs[lhs] & (2**32-1)) >> (state.regs[rhs]&63)
        elif op in ('and','or'):
            r,lhs,rhs = args
            a,b = state.regs[lhs],state.regs[rhs]
            state.regs[r] = a&b if op == 'and' else a|b
        elif op == 'stwcx.':
            require(self.reserved and not self.busy and args[1] == '0'
                    and state.regs[args[2]] == self.pool+80
                    and state.regs[args[0]] & (2**32-1) == self.initial_word | (1<<24),
                    'dispatch changes the busy-byte update or an adjacent byte')
            self.reserved = False
            self.attempts += 1
            self.claimed = self.attempts > self.retries
            state.compare[0] = int(self.claimed),1
            if self.claimed:
                self.atomic_word = self.initial_word | (1<<24)
        else:
            state.pstep(op,args)

    def intel_step(self,op,args):
        state = self.state
        if op == 'lock':
            require(not self.locked and not self.attempts, 'dispatch changes the busy lock prefix')
            self.locked = True
        elif op == 'cmpxchgb':
            observed = state.xread(args[0],1)
            desired = observed[0] if isinstance(observed,tuple) else observed
            require(self.locked and state.xaddr(args[1]) == self.pool+52 and desired == 1
                    and state.xread('%al',1) == 0, 'dispatch changes the locked busy-byte claim')
            self.locked = False
            self.attempts += 1
            self.claimed = not self.busy
            state.regs['ax'] = int(self.busy)
            state.flags = self.claimed,False
        elif op == 'cmovael':
            require(state.flags[1] is not None, 'dispatch uses unresolved worker comparison flags')
            if not state.flags[1]:
                state.xstep('movl',args)
        else:
            state.xstep(op,args)

    def direct_call(self,obj,section,pc,nxt,op,args,refs):
        ((at,ref),) = refs
        state = self.state
        number,offset = obj.symbols[ref.symbol]
        require(op == ('bl' if state.power else 'calll') and (number,offset+ref.addend) == self.direct
                and state.regs['3' if state.power else 'cx'] == self.closure,
                'dispatch calls another direct chunk closure or argument')
        if state.power:
            require(at == pc and nxt == pc+4 and args == [hex(pc)] and ref.kind == 'R_PPC64_REL24'
                    and obj.word(section,pc,4) == 0x48000001 and state.regs['1'] == state.base
                    and state.regs['2'] == state.saved['2'], 'dispatch changes the direct ELFv1 call')
        else:
            require(at == pc+1 and nxt == pc+5 and args == [hex(pc+1)] and ref.kind == 'R_386_PC32'
                    and not ref.addend and obj.word(section,pc,1) == 0xe8
                    and obj.word(section,at,4,signed=True) == -4
                    and state.regs['sp'] == state.base, 'dispatch changes the direct i686 call')

    def return_from_callback(self,obj,section,code,ends,refs,nxt):
        join_caller(self,obj,section,code,ends,refs,nxt)

    def finish(self,handed_off):
        require(self.reads[:3] == ['pool state','spawn state','workers'], 'dispatch omits a ready-pool observation')
        require(handed_off == (self.workers > 0 and not self.busy), 'dispatch takes a different claim route')
        if handed_off:
            word = self.state.word
            call,data,scrub,count,park = (24,32,40,56,81) if self.state.power else (12,16,20,36,53)
            require(self.claimed and self.reads == ['pool state','spawn state','workers','length']
                    and self.output == {call:(word,self.callback),data:(word,self.closure),scrub:(1,1),
                                        count:(word,2*self.workers),park:(1,0)}
                    and self.attempts == 1+(self.retries if self.state.power else 0),
                    'dispatch installs a different job or outstanding count')
        else:
            require(not self.output and not self.claimed and self.attempts == int(self.busy and self.workers > 0
                    and not self.state.power), 'dispatch modifies the pool on a direct-call path')


def replay(state,pc,obj,section,code,ends,refs,spawned,busy,retries,executed=None,pattern=None,notifications=None,
           after_copy=None,iterator_drop=None,copy_fault=None):
    dispatch = Dispatch(state,obj,spawned,busy,retries,after_copy,iterator_drop,copy_fault)
    if executed is not None:
        dispatch.check_callback_entries(obj)
    for _ in range(180+8*retries):
        op,args = code[pc]
        nxt = ends[pc]
        if executed is not None:
            executed.append(pc)
        try:
            if dispatch.reads[-1:] == ['length'] and (
                    op == 'ld' and state.paddr(args[1]) == dispatch.pool+8 if state.power else
                    op == 'movl' and '(' in args[0] and state.xaddr(args[0]) == dispatch.pool+4):
                dispatch.finish(True)
                if pattern is not None:
                    notify(dispatch,pc,obj,section,code,ends,refs,pattern,notifications)
                return
            if refs[pc] and op in ('bl','calll'):
                dispatch.direct_call(obj,section,pc,nxt,op,args,refs[pc])
                dispatch.finish(False)
                dispatch.return_from_callback(obj,section,code,ends,refs,nxt)
                return
            if refs[pc]:
                dispatch.relocated(obj,section,pc,op,args,refs[pc])
            elif op in ('b','jmp'):
                nxt = int(args[0],16)
            elif op.startswith(('bt','bf')):
                bit = int(args[0])
                if bit == 30:
                    require(op == 'bf-' and args[1] == hex(nxt) and code[pc-4] == ('cmpd',['7','3','3'])
                            and code[nxt] == ('isync',[]), 'dispatch changes the acquire dependency')
                if state.comparison_bit(bit) == op.startswith('bt'):
                    nxt = int(args[1],16)
            elif op.startswith('j'):
                if state.branch_taken(op):
                    nxt = int(args[0],16)
            else:
                (dispatch.power_step if state.power else dispatch.intel_step)(op,args)
        except (ValueError,KeyError,TypeError) as error:
            raise ValueError(f'pool dispatch width {state.width}, hp {state.height}, threads {state.threads} '
                             f'at {pc:#x} {op} {args}: {error}') from error
        pc = nxt
    raise ValueError('pool dispatch did not reach notification or direct callback')


def check(state,pc,obj,section,code,ends,refs,mutations=False,*,after_copy=None,iterator_drop=None,
          copy_cleanup=None):
    power = state.power
    claimed = []
    notifications = []
    parked = []
    capacity = state.threads-1
    replay(deepcopy(state),pc,obj,section,code,ends,refs,0,False,0,after_copy=after_copy,iterator_drop=iterator_drop)
    replay(deepcopy(state),pc,obj,section,code,ends,refs,1,False,int(power),pattern='spinning',after_copy=after_copy,iterator_drop=iterator_drop)
    replay(deepcopy(state),pc,obj,section,code,ends,refs,capacity,True,0,after_copy=after_copy,iterator_drop=iterator_drop)
    for pattern in ('spinning','first parked','last parked'):
        trace = claimed if mutations and pattern == 'spinning' else None
        wake_trace = (notifications if pattern == 'spinning' else parked if pattern == 'first parked' else None)
        replay(deepcopy(state),pc,obj,section,code,ends,refs,capacity,False,0,trace,pattern,
               wake_trace if mutations else None,after_copy=after_copy,iterator_drop=iterator_drop)
    if copy_cleanup is not None:
        for position in range(3):
            for flag in (0,1,2,3):
                replay(deepcopy(state),pc,obj,section,code,ends,refs,0,False,0,
                       iterator_drop=iterator_drop,copy_fault=(position,flag,copy_cleanup))
    if not mutations:
        return 6,0
    if copy_cleanup is not None:
        (expect,) = [at for at,relocations in refs.items()
                     if any(ref.symbol.endswith('6option13expect_failed') for _,ref in relocations)]
        if power:
            advance = expect-28
            require(code[advance] == ('addi',['3','3','1']), 'missing-slot mutation targets another instruction')
            changed = 'addi',['3','3','2']
        else:
            advance = max(at for at in code if expect-40 <= at < expect and code[at] == ('incl',['%edi']))
            changed = 'addl',['$0x2','%edi']
        try:
            replay(deepcopy(state),pc,obj,section,code | {advance:changed},ends,refs,0,False,0,
                   iterator_drop=iterator_drop,copy_fault=(0,3,copy_cleanup))
        except ValueError as error:
            require('does not advance past the extracted slot' in str(error),
                    'missing-slot mutation fails outside the iterator advance check')
        else:
            raise ValueError('copy-out accepts a changed index at the missing-slot call')
        bounds = max(at for at,relocations in refs.items()
                     if any(ref.symbol.endswith('5slice5index16slice_index_fail') for _,ref in relocations))
        operand = bounds-(4 if power else 2)
        if power:
            require(code[operand][0] == 'mr' and code[operand][1][0] == '5',
                    'bounds mutation targets a different argument')
            changed = 'mr',['5','4']
        else:
            require(code[operand] == ('pushl',['%ecx']), 'bounds mutation targets a different argument')
            changed = 'pushl',['%eax']
        try:
            replay(deepcopy(state),pc,obj,section,code | {operand:changed},ends,refs,0,False,0,
                   iterator_drop=iterator_drop,copy_fault=(0,0,copy_cleanup))
        except ValueError as error:
            require('raises a different chunk bounds error' in str(error),
                    'bounds mutation fails outside the panic operand check')
        else:
            raise ValueError('copy-out accepts a changed bound at the slice panic call')
        (panic,) = [at for at,relocations in refs.items()
                    if bounds < at < bounds+80 and any(ref.symbol.endswith('9panicking9panic_fmt')
                                                         for _,ref in relocations)]
        operand = panic-(4 if power else 3)
        original = ('li',['4','121']) if power else ('pushl',['$0x79'])
        changed = ('li',['4','120']) if power else ('pushl',['$0x78'])
        require(code[operand] == original, 'running-cell mutation targets another argument')
        try:
            replay(deepcopy(state),pc,obj,section,code | {operand:changed},ends,refs,0,False,0,
                   iterator_drop=iterator_drop,copy_fault=(0,1,copy_cleanup))
        except ValueError as error:
            require('passes a different running-cell panic' in str(error),
                    'running-cell mutation fails outside the panic operand check')
        else:
            raise ValueError('copy-out accepts a changed running-cell panic operand')
    if after_copy is not None:
        (memcpy,) = [at for at,relocations in refs.items()
                     if any(ref.symbol == 'memcpy' for _,ref in relocations)]
        if power:
            at = memcpy-12
            require(code[at][0] in ('sldi','mulli') and code[at][1][:2] == ['5','5'],
                    'copy-out mutation does not target byte count')
            changed = 'li',['5','1']
        else:
            before = {end: at for at,end in ends.items()}
            at = before[before[before[memcpy]]]
            require(code[at] == ('pushl',['%ecx' if state.width == 24 else '%edx']),
                    'copy-out mutation does not target byte count')
            changed = 'pushl',['$0x1']
        modified = code | {at: changed}
        try:
            replay(deepcopy(state),pc,obj,section,modified,ends,refs,0,False,0,after_copy=after_copy,iterator_drop=iterator_drop)
        except ValueError as error:
            require('different source, destination or byte count to memcpy' in str(error),
                    'copy-out rejects altered length for an unrelated reason')
        else:
            raise ValueError('copy-out accepts an altered memcpy length')
    if power:
        (count,) = [at for at in claimed if code[at] == ('sldi',['3','4','1'])]
        op,args = code[count]
        changed = op,[*args[:-1],'2']
    else:
        (count,) = [at for at in claimed if code[at][0] == 'leal' and code[at][1][1] == '%eax'
                    and re.fullmatch(r'\((%e\w+),\1\)',code[at][1][0])]
        operand,dest = code[count][1]
        changed = 'leal',[operand[:-1]+',2)',dest]
    modified = dict(code)
    modified[count] = changed
    try:
        replay(deepcopy(state),pc,obj,section,modified,ends,refs,capacity,False,0)
    except ValueError as error:
        require('installs a different job or outstanding count' in str(error),
                'dispatch rejects a mutated outstanding count for an unrelated reason')
    else:
        raise ValueError('dispatch accepts a mutated outstanding count')
    pending = (('li',['4','2']) if power else
               ('movl',['$0x2','%ebp' if state.width == 16 else '%edi']))
    (store_value,) = {at for at in notifications if code[at] == pending}
    modified = dict(code)
    modified[store_value] = ('li',['4','3']) if power else ('movl',['$0x3',pending[1][1]])
    try:
        replay(deepcopy(state),pc,obj,section,modified,ends,refs,capacity,False,0,pattern='spinning')
    except ValueError as error:
        require('modifies the wrong worker state or pending value' in str(error),
                'notification rejects a mutated pending value for an unrelated reason')
    else:
        raise ValueError('notification accepts a mutated pending value')
    if power:
        (address,) = {at for at in parked if code[at] == ('addi',['3','30','72'])}
        changed = 'addi',['3','30','76']
    else:
        (address,) = {at for at in parked if code[at][0] == 'leal'
                      and code[at][1][0].startswith('0x20(') and code[at][1][1] == '%eax'}
        operand,dest = code[address][1]
        changed = 'leal',['0x24'+operand[4:],dest]
    modified = dict(code)
    modified[address] = changed
    try:
        replay(deepcopy(state),pc,obj,section,modified,ends,refs,capacity,False,0,pattern='first parked')
    except ValueError as error:
        require('passes a different' in str(error) and 'notification call' in str(error),
                'park path rejects a mutated condition variable for an unrelated reason')
    else:
        raise ValueError('park path accepts a mutated condition variable')
    return 6,3+int(after_copy is not None)+3*int(copy_cleanup is not None)
