"""Replay the native scalar penultimate-cache policy and its memory operations."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import re
import runpy


HERE = Path(__file__).resolve().parent
NATIVE = runpy.run_path(str(HERE / 'publication_scalar_digest.py'))
Digest, Pointer, RETURN, require, replay, check_descriptor = (
    NATIVE[name] for name in ('Digest', 'Pointer', 'RETURN', 'require', 'replay', 'check_descriptor'))
CACHE, OLD, GROWN, KEY, SEED, NEW = map(Pointer, (
    'live cache', 'old resident allocation', 'grown resident allocation',
    'secret seed', 'public seed', 'built tree allocation'))
UNUSED_KEY = object()


@dataclass(frozen=True)
class Case:
    limit: int
    capacity: int
    keys: tuple[int, ...]
    target: int | None


@dataclass(frozen=True)
class ResidentScan:
    pc: int
    ordinal: str
    cursor: str
    base: str
    key: tuple[str, ...]
    count: str | None

    def observe(self, machine):
        registers = machine.regs
        i = registers[self.ordinal]
        length = len(machine.case.keys)
        require(i == machine.scan_steps and i < length, 'MRU scan uses a different in-range ordinal')
        if machine.power:
            require((registers[self.base], registers[self.cursor], registers[self.key[0]], machine.ctr) ==
                    (OLD+32*i, OLD+(32*i-8), machine.case.target, length-i),
                    'MRU scan changes its row pointer, key, or count')
        else:
            require((registers[self.base], registers[self.cursor], registers[self.count]) == (OLD, 20*i, length)
                    and tuple(machine.xread(key,4) for key in self.key) == (machine.case.target,0),
                    'MRU scan changes its row pointer, key, or count')
        machine.scan_steps += 1


def resident_scan(code, ends, power):
    expected = (('ldu','cmpld','bt','addi','addi','bdnz') if power else (
        'movl','movl','movl','xorl','xorl','orl','je','incl','addl','movl','cmpl','jne'))
    loops = []
    for end,(op,args) in code.items():
        if op == expected[-1] and (start := int(args[-1],16)) < end:
            block = sorted(pc for pc in code if start<=pc<=end)
            if tuple(code[pc][0] for pc in block) == expected:
                loops.append(block)
    block, = loops
    require(all(ends[a]==b for a,b in zip(block,block[1:])), 'MRU scan is not contiguous')
    operands = [code[pc][1] for pc in block]
    if power:
        ((tag, address), (resident, key), (bit, hit), (ordinal, old, inc),
         (base, original, stride), _) = operands
        displacement, cursor = address.removesuffix(')').split('(')
        require(displacement == '32' and resident == tag and bit == '2'
                and ordinal == old and inc == '1' and base == original and stride == '32'
                and len({tag,key,ordinal,base,cursor}) == 5 and '0' not in (tag,key,ordinal,base,cursor),
                'PowerPC64 MRU scan changes its compared key or advance')
        result = ResidentScan(block[0],ordinal,cursor,base,(key,),None)
    else:
        ((high,hi), (count,saved_count), (low,lo), (key_lo,bottom), (key_hi,top),
         (merge,flags), (hit,), (ordinal,), (stride,offset), (restore,restored),
         (tested,bound), _) = operands
        address = re.fullmatch(r'0x10\((%e\w+),(%e\w+)\)',high)
        require(address is not None, 'i686 MRU scan changes the key load address')
        base,index = address.groups()
        require(low == f'0xc({base},{index})' and lo == bottom == merge == count == restored
                and hi == top == flags and tested == ordinal and bound == saved_count == restore
                and stride == '$0x14' and offset == index
                and len({base,index,lo,hi,ordinal,saved_count}) == 6
                and all(re.fullmatch(r'0x[0-9a-f]+\(%esp\)', key) for key in (key_lo,key_hi))
                and int(key_hi.split('(')[0],16) == int(key_lo.split('(')[0],16)+4,
                'i686 MRU scan changes its compared key or advance')
        result = ResidentScan(block[0],ordinal[2:],offset[2:],base[2:],(key_lo,key_hi),count[2:])
    require(int(hit,16) > block[-1] and int(hit,16) in code, 'MRU scan does not leave by the hit edge')
    return result


class Update(Digest):
    def __init__(self, obj, width, params, case):
        super().__init__(obj, width, params['m'], False)
        self.case = case
        self.depth, self.height = params['d'], params['hp']
        self.stride = 3*self.word+8
        self.limit_offset = width+4*self.word+16
        require(case.limit >= 0 and len(case.keys) <= case.capacity
                and case.capacity*self.stride < 2**(8*self.word-1), 'MRU needs a live resident Vec')
        self.node_count = (2 << self.height)-1
        self.rows = {}
        self.header = {3*self.word: case.capacity, 4*self.word: OLD, 5*self.word: len(case.keys)}
        self.ctr = None
        self.scan_steps = 0
        self.regs = {self.sp: Pointer('stack'), **self.saved}
        self.stack.clear()
        self.allocations = {OLD.region: case.capacity*self.stride}
        self.old_records = []
        self.events = []
        for i, key in enumerate(case.keys):
            fields = self.record(self.node_count+i+1, Pointer(f'resident tree {i}'), self.node_count, key)
            self.old_records.append(fields)
            self.write_rows(OLD+i*self.stride, fields)
        target = case.target if case.target is not None else UNUSED_KEY
        args = (CACHE, self.depth, self.height, KEY, SEED)
        if self.power:
            self.regs.update(zip(map(str,range(3,9)), (*args,target)))
        else:
            self.regs.update(zip(('cx','dx'), args[:2]))
            self.stack.update({4*i: (4,value) for i,value in enumerate((RETURN, *args[2:], target,
                                                                       UNUSED_KEY if target is UNUSED_KEY else 0))})

    def bytes_of(self, value, size):
        if isinstance(value, Pointer):
            require(size == self.word, 'MRU copies a partial pointer')
            return tuple((value, i) for i in range(size))
        if isinstance(value, int):
            return tuple((value % 2**(8*size)).to_bytes(size, 'big' if self.power else 'little'))
        require(isinstance(value, tuple) and len(value) == size, 'MRU copies an unresolved row field')
        return value

    def decode_bytes(self, octets):
        first = octets[0]
        if len(octets) == self.word and isinstance(first, tuple) and isinstance(first[0], Pointer):
            require(octets == self.bytes_of(first[0], self.word), 'MRU reads a partially overwritten pointer')
            return first[0]
        if all(type(x) is int for x in octets):
            return int.from_bytes(bytes(octets), 'big' if self.power else 'little')
        return octets

    def record(self, capacity, ptr, count, tag):
        return (*self.bytes_of(capacity,self.word), *self.bytes_of(ptr,self.word),
                *self.bytes_of(count,self.word), *self.bytes_of(tag,8))

    def read_rows(self, addr, size):
        require(addr.region in self.allocations and size >= 0 and
                0 <= addr.offset <= self.allocations[addr.region]-size,
                'MRU reads outside the resident row allocation')
        values = tuple(self.rows.get(addr+i) for i in range(size))
        require(None not in values, 'MRU reads an uninitialized row field')
        return values

    def write_rows(self, addr, values):
        require(addr.region in self.allocations and 0 <= addr.offset <= self.allocations[addr.region]-len(values),
                'MRU writes outside the resident row allocation')
        self.rows.update({addr+i: value for i,value in enumerate(values)})

    def read(self, addr, size):
        require(isinstance(addr, Pointer), 'MRU loads through an unresolved pointer')
        if addr.region == 'stack' and addr.offset in self.stack:
            extent, val = self.stack[addr.offset]
            if extent == size:
                return val
        if addr.region == 'stack':
            octets = tuple(self.byte_stack.get(addr.offset+i) for i in range(size))
            if None not in octets:
                return self.decode_bytes(octets)
        return super().read(addr, size)

    def read_input(self, addr, size, word):
        if addr.region == CACHE.region:
            if size == word and addr.offset in self.header:
                if self.case.target is None:
                    require(addr.offset == 5*word, 'disabled MRU observes the empty Vec allocation')
                return self.header[addr.offset]
            if size == word and addr.offset == self.limit_offset:
                return self.case.limit
            if size == 1 and addr.offset == self.width+(64 if self.power else 36):
                return 1
            raise ValueError('native scalar SHAKE MRU reads a different cache field')
        return self.decode_bytes(self.read_rows(addr, size))

    def store(self, addr, size, value):
        if self.case.target is None:
            require(addr.region == 'stack', 'disabled MRU writes outside its stack frame')
        if addr.region == CACHE.region:
            require(size == self.word and addr.offset == 5*self.word and type(value) is int,
                    'MRU changes an unrelated cache field')
            require(0 <= value <= self.header[3*self.word], 'MRU commits an out-of-range row count')
            self.header[addr.offset] = value
        elif addr.region in (OLD.region,GROWN.region):
            self.write_rows(addr, self.bytes_of(value,size))
        else:
            super().store(addr,size,value)
            if addr.region == 'stack' and addr.offset < 0 and isinstance(value, Pointer):
                for i,byte in enumerate(self.bytes_of(value,size)):
                    self.byte_stack[addr.offset+i] = byte

    def args_fast(self, count):
        if self.power:
            return self.call_args(count)
        return (self.regs['cx'],self.regs['dx']) + self.call_args(count-2)

    def external(self, symbol, builder):
        word = self.word
        returned = None
        if symbol == builder:
            args = self.args_fast(6 if self.power else 7)
            frame, height, layer, *index, key, seed = args
            require((height,layer,key,seed) == (self.height,self.depth-2,KEY,SEED)
                    and index == ([self.case.target] if self.power else [self.case.target,0])
                    and self.call_local(frame,3*word) and frame.offset % word == 0
                    and (self.power or frame.offset >= self.regs['sp'].offset+word*(len(args)-2)),
                    'MRU calls the wrong tree builder inputs')
            for i,value in enumerate((self.node_count+1,NEW,self.node_count)):
                self.store(frame+i*word,word,value)
            self.events.append('build')
        elif symbol == 'memmove':
            dst,src,size = self.call_args(3)
            require(type(size) is int and size >= 0 and size % self.stride == 0 and dst.offset % self.stride == 0
                    and src.offset % self.stride == 0 and dst.region == src.region,
                    'MRU move does not use whole resident rows')
            self.write_rows(dst,self.read_rows(src,size))
            self.events.append(('move',dst.offset//self.stride,src.offset//self.stride,size//self.stride))
            returned = dst
        elif '8grow_oneB' in symbol:
            (vector,) = self.call_args(1)
            length = self.header[5*word]
            require(vector == CACHE+3*word and self.header[3*word] == length
                    and self.header[4*word] == OLD, 'MRU grows a different vector or wrong capacity')
            self.allocations[GROWN.region] = (length+3)*self.stride
            self.write_rows(GROWN,self.read_rows(OLD,length*self.stride))
            del self.allocations[OLD.region]
            self.header[3*word] = length+3
            self.header[4*word] = GROWN
            self.events.append('grow')
        elif symbol.endswith('14___rust_dealloc'):
            self.events.append(('free',*self.call_args(3)))
        else:
            raise ValueError(f'native scalar SHAKE MRU reaches an unmodeled call {symbol}')
        self.clear_volatile()
        if returned is not None:
            self.regs['3' if self.power else 'ax'] = returned

    def step(self, op, args):
        if self.power:
            require(op not in ('mfcr','mtocrf','vxor','lvx','stvx'), 'MRU uses an unchecked saved register')
            if op == 'ldu':
                dest, source = args
                address = self.paddr(source)
                base = source.split('(')[1][:-1]
                require(dest != base and 0 != int(base), 'MRU uses an invalid updating load')
                self.regs[dest] = self.read(address,8)
                self.regs[base] = address
                return
            if op == 'mtctr':
                self.ctr = self.regs[args[0]]
                require(type(self.ctr) is int and 0 < self.ctr <= len(self.case.keys), 'MRU has an invalid scan count')
                return
            if op in ('cmplw', 'cmplwi', 'cmpld', 'cmpldi'):
                field,left,right = args if len(args)==3 else ('0',*args)
                require(field in ('0','1'), 'MRU changes a preserved condition field')
                mod = 2**32 if op.startswith('cmplw') else 2**64
                self.compare[int(field)] = (self.regs[left] % mod,
                                            (int(right) if op.endswith('i') else self.regs[right]) % mod)
                return
            if op == 'cmpdi':
                require(len(args)==2, 'MRU compares into a preserved condition field')
            if op == 'srd.':
                self.pstep('srd',args)
                self.compare[0] = self.regs[args[0]], 0
                return
            if op == 'not':
                dest,source = args
                self.regs[dest] = ~self.regs[source]
                return
        else:
            if op in ('xorl','orl') and args[0]!=args[1]:
                left,right = [self.xread(arg,4) for arg in args]
                self.regs[args[1][2:]] = left^right if op=='xorl' else left|right
                self.compare[0] = self.regs[args[1][2:]],0
                return
            if op in ('sete','setb','orb'):
                a,b = self.compare[0]
                if op=='orb':
                    left,right = (self.xread(arg,1) for arg in args)
                    left = left[0] if isinstance(left,tuple) else left
                    right = right[0] if isinstance(right,tuple) else right
                    value = left | right
                    self.compare[0] = value,0
                else:
                    value = int(a==b) if op=='sete' else int(a%2**32 < b%2**32)
                dest = args[-1]
                require(dest in ('%al','%ah'), 'MRU sets a different condition byte')
                at = int(dest=='%ah')
                old = self.bytes_of(self.regs['ax'],4)
                self.regs['ax'] = self.decode_bytes((*old[:at],value,*old[at+1:]))
                return
        super().step(op,args)

    def xaddr(self, operand):
        if match := re.fullmatch(r'\(,%e(\w+),(\d+)\)',operand):
            return self.regs[match[1]]*int(match[2])
        return super().xaddr(operand)

    def taken(self, op, args):
        if self.power:
            if op == 'bdnz':
                require(type(self.ctr) is int and self.ctr > 0, 'MRU loses its scan count')
                self.ctr -= 1
                return self.ctr != 0
            require(op in ('bt','bt-','bf','bf-'), 'MRU takes an unsupported PowerPC64 branch')
            bit = int(args[0])
            a,b = self.compare[bit//4]
            require(bit%4 < 3 and type(a) is int and type(b) is int, 'MRU compares unresolved row values')
            result = (a < b, a > b, a == b)[bit%4]
            return result if op.startswith('bt') else not result
        a,b = self.compare[0]
        require(type(a) is int and type(b) is int, 'MRU branch reads unresolved i686 flags')
        a,b = a%2**32,b%2**32
        return {'je':a==b,'jne':a!=b,'ja':a>b,'jae':a>=b,'jb':a<b}[op]

    def returned(self):
        require(self.regs[self.sp] == Pointer('stack')
                and (self.link if self.power else self.read(self.regs['sp'],4)) == RETURN
                and all(self.regs[reg] == val for reg,val in self.saved.items()), 'MRU changes the return frame')
        rows = self.old_records.copy()
        key = self.case.target
        length,limit,capacity = len(rows),self.case.limit,self.case.capacity
        events = []
        result = 0
        if key in self.case.keys:
            pos = self.case.keys.index(key)
            result = Pointer(f'resident tree {pos}')
            if pos and length < 2**self.height:
                rows.insert(0,rows.pop(pos))
                events.extend([('move',pos,pos+1,length-pos-1),('move',1,0,length-1)])
        elif limit and self.depth >= 2:
            result = NEW
            events.append('build')
            if length>=limit:
                rows.pop()
                length -= 1
                events.append(('free',Pointer(f'resident tree {length}'),(self.node_count+length+1)*self.width,1))
            if length == capacity:
                events.append('grow')
                capacity = length+3
            if length:
                events.append(('move',1,0,length))
            rows.insert(0,self.record(self.node_count+1,NEW,self.node_count,key))
        base = GROWN if 'grow' in events else OLD
        visited = self.case.keys.index(key)+1 if key in self.case.keys else len(self.case.keys)
        require(self.scan_steps == visited, 'MRU search changes the number of examined rows')
        require(self.events == events, 'MRU changes the checked builder, grow, release or row moves')
        require(self.header == {3*self.word:capacity,4*self.word:base,5*self.word:len(rows)}
                and all(self.read_rows(base+i*self.stride,self.stride)==row for i,row in enumerate(rows)),
                'MRU returns a different resident vector')
        require(self.regs['3' if self.power else 'ax']==result, 'MRU returns the wrong row or absence')


def cases(params):
    full = 2**params['hp']
    return (
        Case(0,0,(),None),
        Case(0,3,(1,2,3),1),
        Case(0,3,(1,2,3),2),
        Case(0,3,(1,2,3),4),
        Case(0,3,(2**32+2,2,3),2),
        Case(3,3,(1,2,3),3),
        Case(1,full,tuple(range(full)),full-1),
        Case(2,0,(),1),
        Case(2,1,(1,),2),
        Case(3,4,(1,2),3),
        Case(2,2,(1,2),3),
        Case(2,4,(1,2,3,4),5),
    )


def check(objdump, path, obj, instruction_ends, callers, geometry):
    power = obj.order == 'big'
    decode = runpy.run_path(str(HERE / ('publication_powerpc.py' if power
                                         else 'publication_x86.py')))['decode']
    updates = {(width, entries[2]) for _,width,_,mutable,entries,_ in callers if mutable}
    require(len(updates) == 3, 'MRU replay needs all three cache update bodies')
    results = {}
    for width, symbol in sorted(updates):
        builder, = [name for name in obj.symbols if name.startswith('_R') and
                    f'9shake_ops15build_xmss_treeKj{width:x}_E' in name]
        section, first = obj.symbols['.text.'+symbol]
        if power:
            code,_ = decode(objdump,path,symbol,'.text.')
            for name in (symbol,builder):
                check_descriptor(obj,name)
        else:
            code,_ = decode(objdump,path,symbol)
            require(obj.symbols[symbol] == (section,0), 'MRU uses a different i686 entry')
        ends = instruction_ends(objdump,path,obj.sections[section],obj)
        require(first == min(code) == 0 and set(code)==set(ends), 'MRU has incomplete native coverage')
        scan = resident_scan(code,ends,power)
        runtime = {'memmove'}
        for refs in obj.relocations[section].values():
            for ref in refs:
                if '8grow_oneB' in ref.symbol or ref.symbol.endswith('14___rust_dealloc'):
                    # The three monomorphizations share this emitted grow body.
                    require(ref.symbol.endswith('14___rust_dealloc')
                            or '12LayerD2EntryKj10_' in ref.symbol,
                            'MRU grows a different Vec specialization')
                    runtime.add(ref.symbol)
        for params in geometry:
            if params['n'] != width:
                continue
            observed = results.setdefault((width, params['m']), [])
            for case in cases(params):
                try:
                    machine = Update(obj,width,params,case)
                    replay(obj,section,code,ends,machine,builder,
                           local_symbols={obj.symbols[builder]:builder},runtime_symbols=runtime,
                           i686_pop=0,scan_budget=12*len(case.keys),scan_entry=scan)
                    base = machine.header[4*machine.word]
                    count = machine.header[5*machine.word]
                    records = []
                    for i in range(count):
                        row = base + i*machine.stride
                        tag = machine.read(row + 3*machine.word, 8)
                        pointer = machine.read(row + machine.word, machine.word)
                        length = machine.read(row + 2*machine.word, machine.word)
                        require(isinstance(pointer, Pointer) and pointer.offset == 0,
                                'MRU row loses its node allocation base')
                        records.append((tag, pointer.region, length))
                    hit = machine.regs['3' if power else 'ax'] != 0
                    observed.append((case.target, hit, tuple(records)))
                except (ValueError, KeyError, TypeError) as error:
                    raise ValueError(f'{symbol} (m={params["m"]}, {case}): {error}') from error
    return results
