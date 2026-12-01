"""Replay native cleanup of consumed chunk iterators and live slot suffixes."""

from pathlib import Path
import re
import runpy


HERE = Path(__file__).parent
WORKER = runpy.run_path(str(HERE/'publication_scalar_worker_retirement.py'))
Body,require = (WORKER[name] for name in ('Body','require'))
INTEL = runpy.run_path(str(HERE/'publication_x86.py'))
POWER = runpy.run_path(str(HERE/'publication_powerpc.py'))
ITERATOR, ARRAY, BUFFER = 0x410000,0x480000,0x500000
DEALLOC = '7___rustc14___rust_dealloc'


class Memory:
    def setup(self,power,capacity,suffix,width,whole_vector):
        self.word = 8 if power else 4
        self.stride = 4*self.word
        self.array = ARRAY if capacity else self.word
        first = 0 if whole_vector else capacity-len(suffix)
        end = self.array+self.stride*capacity
        self.reads = []
        self.frees = []
        words = ((capacity,self.array,len(suffix)) if whole_vector else
                 (self.array,end-len(suffix)*self.stride,capacity,end,first))
        self.fields = dict(zip(range(ITERATOR,ITERATOR+len(words)*self.word,self.word),words))
        self.required_fields = (ITERATOR+self.word,ITERATOR+(2 if whole_vector else 3)*self.word)
        self.live_slots = {}
        self.expected = []
        for i,(flag,vec_capacity) in enumerate(suffix,first):
            slot = self.array+i*self.stride
            buffer = BUFFER+4096*i
            self.live_slots[slot+(24 if power else 0)] = (4,flag)
            if flag == 0:
                self.live_slots[slot+(0 if power else 4)] = (self.word,vec_capacity)
                self.live_slots[slot+8] = (self.word,buffer)
                if vec_capacity:
                    self.expected.append((buffer,width*vec_capacity,1))
        if capacity:
            self.expected.append((self.array,capacity*self.stride,self.word))

    def read_input(self,address,size):
        if address in self.fields:
            require(size == self.word, 'chunk drop changes the iterator field width')
            self.reads.append(address)
            return self.fields[address]
        at = self.live_slots.get(address)
        require(at is not None and at[0] == size and (not self.frees or self.frees[-1][0] != self.array),
                'chunk drop reads an already-consumed or unrelated slot')
        flag = address-address%self.stride+(24 if self.word == 8 else 0)
        require(address == flag or flag in self.reads, 'chunk drop accesses a Vec before its completed flag')
        self.reads.append(address)
        return at[1]

    def dealloc(self,args):
        index = len(self.frees)
        require(index < len(self.expected) and self.expected[index] == args,
                'chunk drop passes a different allocation, byte size or alignment to dealloc')
        self.frees.append(args)

    def finished(self):
        require(self.frees == self.expected and all(self.reads.count(at) == 1 for at in self.required_fields)
                and all(self.reads.count(at) == 1 for at in self.live_slots
                        if at%self.stride == (24 if self.word == 8 else 0)),
                'chunk drop changes its cleanup count or iterator traversal')


class IntelDrop(Memory,INTEL['Machine']):
    def load(self,address,size):
        if address >= ITERATOR:
            return self.read_input(address,size)
        return super().load(address,size)

    def address(self,operand):
        indexed = re.fullmatch(r'\((%e\w+),(%e\w+),([1248])\)',operand)
        if indexed:
            left,right,scale = indexed.groups()
            return (self.read(left,4)+int(scale)*self.read(right,4)) & 0xffffffff
        return super().address(operand)

    def step(self,op,args):
        if op in ('shll','shrl'):
            count = self.read(args[0],4)&31
            if count:
                old = self.read(args[1],4)
                left = op == 'shll'
                new = ((old<<count) if left else (old>>count)) & 0xffffffff
                self.write(args[1],4,new)
                self.flags = new == 0,bool((old>>(32-count if left else count-1))&1)
        else:
            return False
        return True


class PowerDrop(Memory,POWER['Machine']):
    def read(self,address,size):
        if address >= ITERATOR:
            return self.read_input(address,size)
        return super().read(address,size)

    def step(self,op,args):
        if op == 'nop' and not args:
            return True
        if op == 'cmpld':
            self.compare(self.get(args[0]),self.get(args[1]))
        elif op == 'sub':
            self.put(args[0],self.get(args[1])-self.get(args[2]))
        elif op == 'sldi':
            self.put(args[0],self.get(args[1])<<int(args[2]))
        elif op == 'mulli':
            self.put(args[0],self.get(args[1])*int(args[2]))
        elif op == 'rldicl':
            shift,clear = map(int,args[2:])
            value = self.get(args[1])
            self.put(args[0],((value<<shift)|(value>>(64-shift)))&((1<<(64-clear))-1))
        elif op == 'lwzu':
            address = self.address(args[1])
            self.put(args[0],self.read(address,4))
            self.put(args[1].split('(')[1][:-1],address)
        else:
            return False
        return True


def replay(body,target,width,capacity,suffix,*,whole_vector=False):
    power = body.power
    machine = PowerDrop(0) if power else IntelDrop(target)
    machine.setup(power,capacity,suffix,width,whole_vector)
    if power:
        machine.put('3',ITERATOR)
    else:
        machine.put('cx',4,ITERATOR)

    def step(pc,nxt,op,args):
        if not power and body.refs[pc] and op == 'addl':
            got_pc,return_pc = (0x14,0xf) if whole_vector else (0x17,0x12)
            ((at,got),) = body.refs[pc]
            require(pc == got_pc and at == pc+2 and args == ['$0x7','%ebx']
                    and (got.kind,got.symbol,got.addend) == ('R_386_GOTPC','_GLOBAL_OFFSET_TABLE_',0)
                    and body.obj.word(body.section,at,4,signed=True) == 7
                    and machine.read('%ebx',4) == return_pc,
                    'chunk drop changes the i686 call-and-pop GOT setup')
            machine.put('bx',4,tuple(f'got.{i}' for i in range(4)))
            return True
        if body.refs[pc] and op in ('calll','bl'):
            body.import_call(pc,DEALLOC)
            if power:
                require(machine.get('1')%16 == 0 and machine.get('2') == machine.saved[2],
                        'chunk drop changes the ELFv1 deallocation frame')
                machine.dealloc(tuple(machine.get(str(reg)) for reg in (3,4,5)))
                for register in (0,*range(3,13)):
                    machine.put(register,f'clobbered r{register}')
                machine.cr.clear()
                machine.link = nxt
            else:
                stack = machine.sp()
                require(stack%16 == 0 and machine.read('%ebx',4) == tuple(f'got.{i}' for i in range(4)),
                        'chunk drop changes the i686 deallocation frame')
                machine.dealloc(tuple(machine.load(stack+4*i,4) for i in range(3)))
                for reg in ('ax','cx','dx'):
                    machine.put(reg,4,tuple(f'clobbered {reg}.{i}' for i in range(4)))
                machine.flags = None
            return True
        require(not body.refs[pc], 'chunk drop has an unexpected relocation on its cleanup path')
        return machine.step(op,args)

    relocations = {at:(ref.kind,ref.symbol) for entries in body.refs.values() for at,ref in entries}
    machine.run((body.code,relocations),step,limit=60+32*len(suffix))
    registers = machine.regs if power else machine.registers
    require(all(registers[reg] == value for reg,value in machine.saved.items())
            and (not power or machine.link == 'return'), 'chunk drop changes its caller frame or return')
    machine.finished()


def check(objdump,path,obj,instruction_ends,width,target):
    big = obj.order == 'big'
    decode = (POWER if big else INTEL)['decode']
    (name,) = [symbol for symbol in obj.symbols if symbol.startswith('_R') and '9drop_glue' in symbol
               and '9Enumerate' in symbol and '8IntoIter' in symbol and '8OnceLock' in symbol
               and f'3VecAhj{width:x}_' in symbol]
    body = Body(objdump,path,obj,decode,instruction_ends,name)
    capacities = frozenset(range(129))
    for capacity in sorted(capacities):
        replay(body,target,width,capacity,())
    suffixes = (((0,1),),((3,0),(0,64)),((0,0),(2,0),(0,4)),((0,64),(0,1),(3,0)))
    for capacity in (4,128):
        for suffix in suffixes:
            replay(body,target,width,capacity,suffix)
    cycle = ((3,0),(0,64),(2,0),(0,0),(0,1))
    for length in range(1,129):
        replay(body,target,width,128,tuple(cycle[i%len(cycle)] for i in range(length)))

    alignment = ('li',['5','8']) if big else ('pushl',['$0x4'])
    (pc,) = [at for at,instruction in body.code.items() if instruction == alignment
             and (at == 0xbc if big else (0x70 <= at <= 0x79))]
    body.code[pc] = ('li',['5','1']) if big else ('pushl',['$0x1'])
    try:
        replay(body,target,width,128,())
    except ValueError as error:
        require('different allocation, byte size or alignment' in str(error),
                'chunk drop rejects altered alignment for an unrelated reason')
    else:
        raise ValueError('chunk drop accepts altered slot-array alignment')
    print(f'{target}: width-{width} chunk drop checked {len(capacities)} consumed iterators and '
          f'{2*len(suffixes)+128} live suffixes and rejected a changed alignment',flush=True)
    return name,capacities
