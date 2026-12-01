"""Replay dispatch's worker-slot exchanges through its wakeup decision."""

from pathlib import Path
import runpy


require = runpy.run_path(str(Path(__file__).with_name('publication_scalar_xmss.py')))['require']
park = runpy.run_path(str(Path(__file__).with_name('publication_scalar_builder_park.py')))['replay']


class Notification:
    def __init__(self,dispatch,pattern):
        self.dispatch = dispatch
        self.state = dispatch.state
        self.word = self.state.word
        self.slots = dispatch.pointer('worker Arc vector')
        self.workers = dispatch.pointer('worker allocations')
        count = dispatch.workers
        parked = {'spinning': (), 'first parked': (0,), 'last parked': (count-1,)}[pattern]
        self.before = [int(i in parked) for i in range(count)]
        self.values = self.before.copy()
        self.vector_loaded = False
        self.selected = []
        self.stores = []
        self.barriers = 0
        self.reservation = None

    def read(self,address,size):
        if address == self.dispatch.pool+self.word and size == self.word:
            require(not self.vector_loaded, 'notification re-reads the worker vector pointer')
            self.vector_loaded = True
            return self.slots
        if address.region == self.slots.region:
            index = len(self.selected)
            require(self.vector_loaded and index < len(self.values)
                    and address == self.slots+self.word*index and size == self.word,
                    'notification does not load the next selected Arc')
            worker = self.workers+128*index+64
            self.selected.append(worker)
            return worker + (-64)
        return self.dispatch.read(address,size)

    def exchange(self,address,value):
        index = len(self.stores)
        require(len(self.selected) == index+1
                and address == self.selected[-1] and value == 2,
                'notification modifies the wrong worker state or pending value')
        previous = self.values[index]
        self.values[index] = value
        self.stores.append(index)
        return previous

    def intel_step(self,op,args):
        state = self.state
        if op == 'xchgl':
            reg,mem = args
            require(reg.startswith('%e') and '(' in mem, 'notification loses the implicit exchange lock')
            state.regs[reg[2:]] = self.exchange(state.xaddr(mem),state.xread(reg,4))
        elif op == 'sete':
            (dest,) = args
            zero,_ = state.flags
            require(dest == '%dl' and zero is not None, 'notification uses a different saved equality')
            # The three untouched upper bytes of this pointer are dead on both paths.
            state.regs['dx'] = (int(zero),None,None,None)
        elif op == 'testb':
            operands = [state.xread(arg,1) for arg in args]
            a,b = [value[0] if isinstance(value,tuple) else value for value in operands]
            state.flags = a&b == 0,False
        else:
            state.xstep(op,args)

    def power_step(self,op,args):
        state = self.state
        if op == 'ldu':
            dest,mem = args
            addr = state.paddr(mem)
            base = mem[mem.index('(')+1:-1]
            require(base != dest, 'notification uses an invalid update load')
            state.regs[dest] = self.read(addr,8)
            state.regs[base] = addr
        elif op == 'lwsync':
            self.barriers += 1
        elif op == 'lwarx':
            dest,base,index = args
            worker = state.regs[index]
            require(base == '0' and self.selected and worker == self.selected[-1]
                    and self.reservation is None and self.barriers == 2*len(self.stores)+1,
                    'notification reserves the wrong worker state or omits the release barrier')
            self.reservation = worker
            state.regs[dest] = self.values[len(self.stores)]
        elif op == 'stwcx.':
            src,base,index = args
            worker = state.regs[index]
            require(base == '0' and self.reservation == worker, 'notification stores without its reservation')
            self.exchange(worker,state.regs[src])
            self.reservation = None
            state.compare[0] = 1,1
        elif op == 'crclr':
            (bit,) = args
            state.cr_bits[int(bit)] = False
        elif op == 'cror':
            dest,left,right = map(int,args)
            state.cr_bits[dest] = self.bit(left) or self.bit(right)
        else:
            state.pstep(op,args)

    def bit(self,index):
        if index in self.state.cr_bits:
            return self.state.cr_bits[index]
        return self.state.comparison_bit(index)

    def finish(self,wakeup):
        count = self.dispatch.workers
        require(self.vector_loaded and self.stores == list(range(count)) and self.values == [2]*count
                and wakeup == any(self.before)
                and (not self.state.power or self.barriers == 2*count and self.reservation is None),
                'notification reaches the wrong wakeup decision or misses selected workers')


def replay(dispatch,entry,obj,section,code,ends,refs,pattern,executed=None):
    state = dispatch.state
    stage = Notification(dispatch,pattern)
    state.read = stage.read
    pc = entry
    for _ in range(40+14*dispatch.workers):
        op,args = code[pc]
        nxt = ends[pc]
        if executed is not None:
            executed.append(pc)
        try:
            if state.power and op == 'lwarx' and state.regs[args[2]] == dispatch.pool+48:
                stage.finish(True)
                park(stage,pc,obj,section,code,ends,refs,executed,retries=int(pattern == 'last parked'))
                return
            if not state.power and op == 'lock':
                require(code[nxt][0] == 'cmpxchgl'
                        and state.xaddr(code[nxt][1][1]) == dispatch.pool+24,
                        'notification takes a different mutex edge')
                stage.finish(True)
                park(stage,pc,obj,section,code,ends,refs,executed)
                return
            if refs[pc]:
                dispatch.direct_call(obj,section,pc,nxt,op,args,refs[pc])
                stage.finish(False)
                dispatch.return_from_callback(obj,section,code,ends,refs,nxt)
                return
            if op == 'bdnz':
                require(state.ctr is not None and state.ctr > 0, 'notification uses an invalid CTR countdown')
                state.ctr -= 1
                if state.ctr:
                    nxt = int(args[0],16)
            elif op.startswith(('bt','bf')):
                if stage.bit(int(args[0])) == op.startswith('bt'):
                    nxt = int(args[1],16)
            elif op.startswith('j'):
                if state.branch_taken(op):
                    nxt = int(args[0],16)
            else:
                (stage.power_step if state.power else stage.intel_step)(op,args)
        except (KeyError,ValueError,TypeError,IndexError) as error:
            raise ValueError(f'notification {pattern} at {pc:#x} {op} {args}: {error}') from error
        pc = nxt
    raise ValueError('notification does not reach its caller edge')
