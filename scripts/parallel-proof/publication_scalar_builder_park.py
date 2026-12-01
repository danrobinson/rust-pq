"""Replay the uncontended park mutex around the compiled notification call."""

from pathlib import Path
import runpy


require = runpy.run_path(str(Path(__file__).with_name('publication_scalar_xmss.py')))['require']
PANIC_COUNT = '9panicking11panic_count18GLOBAL_PANIC_COUNT'


class Park:
    def __init__(self,notification,retries):
        self.notification = notification
        self.dispatch = notification.dispatch
        self.state = notification.state
        pool = self.dispatch.pool
        self.mutex = pool+(48 if self.state.power else 24)
        self.poison = pool+(52 if self.state.power else 28)
        self.condvar = pool+(72 if self.state.power else 32)
        self.panic_count = self.dispatch.pointer('global panic count')
        self.events = []
        self.reads = []
        self.locked = False
        self.reserved = False
        self.retries = retries
        self.attempts = [0,0]

    def require_events(self,*events):
        require(self.events == list(events), 'park path changes lock, notification, or unlock order')

    def read(self,address,size):
        if address == self.panic_count and size == self.state.word:
            require(self.locked and self.events[-1] in ('acquired','acquire barrier','notified'),
                    'park path reads panic state outside the mutex')
            self.reads.append(('panic count',self.events[-1] == 'notified'))
            return 0
        if address == self.poison and size == 1:
            require(self.locked and self.events[-1] in ('acquired','acquire barrier'),
                    'park path reads poison outside the mutex')
            self.reads.append(('poison',False))
            return 0
        return self.notification.read(address,size)

    def store(self,address,size,value):
        require(address.region != self.mutex.region, 'park path uses a non-atomic pool store')
        self.dispatch.store(address,size,value)

    def intel_step(self,op,args):
        state = self.state
        if op == 'lock':
            self.require_events()
            self.events.append('lock prefix')
        elif op == 'cmpxchgl':
            self.require_events('lock prefix')
            src,mem = args
            require(state.xaddr(mem) == self.mutex and state.xread(src,4) == 1 and state.regs['ax'] == 0,
                    'park path claims a different mutex or value')
            self.locked = True
            self.events.append('acquired')
            state.flags = True,False
        elif op == 'xchgl':
            self.require_events('lock prefix','acquired','notified')
            src,mem = args
            require(state.xaddr(mem) == self.mutex and state.xread(src,4) == 0,
                    'park path releases a different mutex or value')
            self.locked = False
            self.events.append('released')
            state.regs[src[2:]] = 1
        else:
            self.notification.intel_step(op,args)

    def power_step(self,op,args):
        state = self.state
        if op in ('lwarx','stwcx.'):
            reg,base,index = args
            require(base == '0' and state.regs[index] == self.mutex, 'park path reserves another mutex')
            if self.locked:
                self.require_events('acquired','acquire barrier','notified','release barrier')
            else:
                self.require_events()
            if op == 'lwarx':
                require(not self.reserved, 'park path replaces its mutex reservation')
                self.reserved = True
                state.regs[reg] = int(self.locked)
            else:
                require(self.reserved and state.regs[reg] == int(not self.locked),
                        'park path conditionally stores a different lock value')
                self.reserved = False
                phase = int(self.locked)
                self.attempts[phase] += 1
                success = self.attempts[phase] > self.retries
                if success:
                    self.locked = not self.locked
                    self.events.append('acquired' if self.locked else 'released')
                state.compare[0] = int(success),1
        elif op == 'lwsync':
            if self.events == ['acquired']:
                self.events.append('acquire barrier')
            else:
                self.require_events('acquired','acquire barrier','notified')
                self.events.append('release barrier')
        elif op == 'clrldi.':
            dest,src,amount = args
            require(amount == '1', 'park path masks a different panic-count field')
            value = state.regs[src] & ((1<<63)-1)
            state.regs[dest] = value
            state.compare[0] = value,0
        else:
            self.notification.power_step(op,args)

    def relocated(self,obj,section,pc,nxt,op,args,refs,code):
        ((at,ref),) = refs
        state = self.state
        if op in ('bl','calll'):
            require(ref.symbol.endswith('7Condvar10notify_all') and '4sync6poison7condvar' in ref.symbol
                    and not ref.addend and self.locked, 'park path calls a different notification')
            if state.power:
                self.require_events('acquired','acquire barrier')
                require(op == 'bl' and at == pc and nxt == pc+4 and args == [hex(pc)]
                        and ref.kind == 'R_PPC64_REL24' and obj.word(section,pc,4) == 0x48000001
                        and code[nxt] == ('nop',[]) and state.regs['3'] == self.condvar
                        and state.regs['1'] == state.base and state.regs['2'] == state.saved['2'],
                        'park path passes a different ELFv1 notification call')
            else:
                self.require_events('lock prefix','acquired')
                sp = state.base+(-16)
                require(op == 'calll' and at == pc+1 and nxt == pc+5 and args == [hex(pc+1)]
                        and ref.kind == 'R_386_PLT32' and obj.word(section,pc,1) == 0xe8
                        and obj.word(section,at,4,signed=True) == -4 and state.regs['sp'] == sp
                        and state.regs['bx'] == self.dispatch.pointer('GOT') and state.read(sp,4) == self.condvar,
                        'park path passes a different i686 notification call')
            # The imported wrapper preserves the mutex and returns by the target ABI.
            self.events.append('notified')
            state.clear_volatile()
            if not state.power:
                state.flags = None,None
        elif state.power:
            require(at == pc+2 and ref.symbol == '.toc' and state.regs['2'] == state.saved['2'],
                    'park path loses the ELFv1 TOC')
            toc,offset = obj.symbols[ref.symbol]
            offset += ref.addend
            source, = obj.relocations[toc][offset]
            require(source.kind == 'R_PPC64_ADDR64' and not source.addend and source.symbol.endswith(PANIC_COUNT)
                    and obj.word(toc,offset,8) == 0, 'park path refers to a different TOC panic-count slot')
            if ref.kind == 'R_PPC64_TOC16_HA':
                require(op == 'addis' and args[1:] == ['2','0'], 'park path uses a different high TOC operand')
                state.regs[args[0]] = ('panic-count TOC',offset)
            else:
                require(ref.kind == 'R_PPC64_TOC16_LO_DS' and op == 'ld'
                        and any(args[1] == f'0({reg})' and value == ('panic-count TOC',offset)
                                for reg,value in state.regs.items()),
                        'park path uses a different low TOC operand')
                state.regs[args[0]] = self.panic_count
        else:
            require(op == 'movl' and at == pc+2 and ref.kind == 'R_386_GOT32' and not ref.addend
                    and ref.symbol.endswith(PANIC_COUNT) and obj.word(section,at,4) == 0
                    and state.xaddr(args[0]) == self.dispatch.pointer('GOT'),
                    'park path reads a different i686 panic-count GOT slot')
            state.regs[args[1][2:]] = self.panic_count

    def finish(self):
        if self.state.power:
            self.require_events('acquired','acquire barrier','notified','release barrier','released')
            require(self.attempts == [self.retries+1]*2, 'park path loses a mutex retry')
        else:
            self.require_events('lock prefix','acquired','notified','released')
        require(not self.reserved and not self.locked, 'park path returns to the callback with the mutex held')
        require(self.reads == [('panic count',False),('poison',False),('panic count',True)],
                'park path changes the normal poison-state observations')


def replay(notification,entry,obj,section,code,ends,refs,executed=None,retries=0):
    stage = Park(notification,retries)
    state = stage.state
    state.read = stage.read
    state.store = stage.store
    pc = entry
    for _ in range(90):
        op,args = code[pc]
        nxt = ends[pc]
        if executed is not None:
            executed.append(pc)
        try:
            if refs[pc]:
                if op in ('bl','calll'):
                    ((_,ref),) = refs[pc]
                    if obj.symbols.get(ref.symbol,(-1,-1))[0] == stage.dispatch.direct[0]:
                        stage.dispatch.direct_call(obj,section,pc,nxt,op,args,refs[pc])
                        stage.finish()
                        stage.dispatch.return_from_callback(obj,section,code,ends,refs,nxt)
                        return
                stage.relocated(obj,section,pc,nxt,op,args,refs[pc],code)
            elif op.startswith(('bt','bf')):
                if notification.bit(int(args[0])) == op.startswith('bt'):
                    nxt = int(args[1],16)
            elif op.startswith('j'):
                if state.branch_taken(op):
                    nxt = int(args[0],16)
            else:
                (stage.power_step if state.power else stage.intel_step)(op,args)
        except (KeyError,ValueError,TypeError,IndexError) as error:
            raise ValueError(f'park mutex at {pc:#x} {op} {args}: {error}') from error
        pc = nxt
    raise ValueError('park mutex does not reach the caller closure')
