"""Replay the width-16 Vec::from_elem specialization on the builder's zero input."""

from dataclasses import dataclass
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
BUILDER = runpy.run_path(str(HERE / 'publication_scalar_builder_parent.py'))
Pointer, TREE, RESULT, RETURN, GOT, require, I686BuilderEntry, PowerPCBuilderEntry = (
    BUILDER[name] for name in ('Pointer','TREE','RESULT','RETURN','GOT','require',
                               'I686BuilderEntry','PowerPCBuilderEntry'))
ELEMENT = Pointer('zero input element')


@dataclass(frozen=True)
class ZeroVecBinding:
    entry: tuple
    outcomes: dict


class ZeroVec:
    def init_zero_vec(self, obj, count):
        self.count = count
        self.regs = self.saved.copy()
        self.regs[self.sp] = Pointer('stack')
        self.base = Pointer('stack',-self.frame)
        self.stack.clear()
        self.byte_stack.clear()
        self.calls = []
        self.vec = {}
        self.heap = None
        if obj.pointer == 8:
            self.regs.update({'3': RESULT, '4': ELEMENT, '5': count})
        else:
            self.regs.update({'cx': RESULT, 'dx': ELEMENT})
            self.stack.update({0: (4,RETURN), 4: (4,count)})

    def read_input(self, address, size, word):
        require(address.region == ELEMENT.region and 0 <= address.offset <= address.offset+size <= 16,
                'Vec constructor reads outside the zero element')
        return 0 if self.power else (0,)*size

    def store(self, address, size, value):
        require(address.region != TREE.region, 'zero Vec constructor writes to the runtime-zeroed allocation')
        super().store(address,size,value)

    def imports(self, obj, section, pc, end, args, refs):
        ((at,ref),) = refs
        stack = self.regs[self.sp]
        if self.power:
            require(at == pc and end == pc+4 and args == [hex(pc)]
                    and ref.kind == 'R_PPC64_REL24' and obj.word(section,pc,4) == 0x48000001
                    and stack == self.base and self.regs['2'] == self.saved['2'],
                    'Vec constructor changes its PowerPC64 call frame or relocation')
        else:
            require(at == pc+1 and end == pc+5 and args == [hex(pc+1)]
                    and ref.kind == 'R_386_PLT32' and obj.word(section,pc,1) == 0xe8
                    and obj.word(section,at,4,signed=True) == -4
                    and (stack.offset+12)%16 == 0 and self.regs['bx'] == GOT,
                    'Vec constructor changes its i686 call frame or relocation')
        require(ref.addend == 0, 'Vec constructor changes an allocation import addend')

        if ref.symbol.endswith('35___rust_no_alloc_shim_is_unstable_v2'):
            require(not self.calls and stack == self.base, 'Vec constructor changes the shim call')
            self.calls.append('shim')
        else:
            require(ref.symbol.endswith('19___rust_alloc_zeroed') and self.calls == ['shim'],
                    'Vec constructor fails to request a zeroed allocation')
            if self.power:
                size,align = self.regs['3'],self.regs['4']
            else:
                require(stack == self.base+(-16), 'Vec constructor misplaces the i686 outgoing arguments')
                size,align = self.read(stack,4),self.read(stack+4,4)
            require((size,align) == (16*self.count,1), 'Vec constructor requests another size or alignment')
            self.heap = TREE
            self.calls.append('alloc_zeroed')
        self.clear_volatile()
        if self.power:
            self.link = Pointer('local return',end)
            self.cr_bits.clear()
            low,high = stack.offset+8,stack.offset+112
            self.stack = {at: item for at,item in self.stack.items() if at+item[0] <= low or high <= at}
            self.byte_stack = {at: byte for at,byte in self.byte_stack.items() if not low <= at < high}
        else:
            self.flags = None,None
            self.sign = self.overflow = None
        if self.heap is not None:
            self.regs['3' if self.power else 'ax'] = self.heap

    def returned(self):
        self.check_frame()
        require(self.calls == ['shim','alloc_zeroed'] and self.heap == TREE and
                self.vec == {0: self.count, self.word: TREE, 2*self.word: self.count},
                'Vec constructor returns a different allocation, capacity or length')
        return self.count,self.count


class I686ZeroVec(ZeroVec, I686BuilderEntry):
    def __init__(self,obj,count):
        super().__init__(obj,16,0,1)
        self.frame = 28
        self.init_zero_vec(obj,count)

    def xstep(self, op, args):
        if op == 'pcmpeqb':
            source,dest = (self.vector_read(reg,16) for reg in args)
            self.vector_write(args[1],tuple(255 if x == y else 0 for x,y in zip(source,dest)))
        elif op == 'pmovmskb':
            self.regs[args[1][2:]] = sum((byte >> 7) << i for i,byte in enumerate(self.vector_read(args[0],16)))
        elif op == 'testb':
            operands = [self.xread(reg,1) for reg in args]
            left,right = (value[0] if isinstance(value,tuple) else value for value in operands)
            self.flags = left & right == 0,False
            self.sign,self.overflow = bool(left&right&128),False
        else:
            super().xstep(op,args)


class PowerPCZeroVec(ZeroVec, PowerPCBuilderEntry):
    def __init__(self,obj,count):
        super().__init__(obj,16,0,1)
        self.frame = 160
        self.init_zero_vec(obj,count)

    def pstep(self, op, args):
        if op == 'or':
            dest,left,right = args
            self.regs[dest] = self.regs[left] | self.regs[right]
        elif op == 'mcrf':
            dest,source = map(int,args)
            self.compare[dest] = self.compare[source]
        else:
            super().pstep(op,args)


def replay(machine,obj,section,code,ends,refs):
    pc = 0
    for _ in range(len(code)):
        op,args = code[pc]
        end = ends[pc]
        try:
            if op in ('blr','retl'):
                require(not args and not refs[pc], 'Vec constructor changes its return instruction')
                return machine.returned()
            if op in ('bl','calll'):
                if op == 'calll' and not refs[pc]:
                    machine.call(obj,section,pc,end,args,[],None)
                else:
                    machine.imports(obj,section,pc,end,args,refs[pc])
            elif refs[pc]:
                require(not machine.power, 'unexpected PowerPC Vec constructor relocation')
                machine.pic_relocation(obj,section,pc,end,op,args,refs[pc])
            elif op in ('jmp','b'):
                end = int(args[0],16)
            elif op in ('je','jne','jb','ja','jae'):
                if machine.branch_taken(op):
                    end = int(args[0],16)
            elif op.startswith(('bt','bf')):
                bit = int(args[0])
                outcome = machine.cr_bits.pop(bit) if bit in machine.cr_bits else machine.comparison_bit(bit)
                if outcome == op.startswith('bt'):
                    end = int(args[1],16)
            else:
                (machine.pstep if machine.power else machine.xstep)(op,args)
        except (ValueError, KeyError, TypeError) as error:
            raise ValueError(f'zero Vec constructor at {pc:#x} {op} {args}: {error}') from error
        pc = end
    raise ValueError('width-16 Vec constructor did not reach its zero-input return')


def check(objdump,path,obj,instruction_ends,symbol,counts):
    power = obj.order == 'big'
    decoder = runpy.run_path(str(HERE / ('publication_powerpc.py' if power else 'publication_x86.py')))['decode']
    code,_ = decoder(objdump,path,symbol,*(['.text.'] if power else []))
    section,entry = obj.symbols['.text.'+symbol]
    ends = instruction_ends(objdump,path,obj.sections[section],obj)
    require(entry == min(code) == 0 and set(code) == set(ends), 'Vec constructor has incomplete object decoding')
    refs = {pc: obj.code_relocations(section,pc,ends[pc]) for pc in code}
    machine = PowerPCZeroVec if power else I686ZeroVec
    outcomes = {count: replay(machine(obj,count),obj,section,code,ends,refs) for count in sorted(counts)}
    # Alter the alignment on the zeroed path and the final length store.
    alloc, = [pc for pc in code if any(ref.symbol.endswith('19___rust_alloc_zeroed') for _,ref in refs[pc])]
    align = max(pc for pc in code if pc < alloc and code[pc] == (
        ('li',['4','1']) if power else ('pushl',['$0x1'])))
    length, = [pc for pc in code if code[pc] == (
        ('std',['5','16(3)']) if power else ('movl',['%esi','0x8(%ecx)']))]
    tests = ((align, ('li',['4','2']) if power else ('pushl',['$0x2'])),
             (length, ('std',['6','16(3)']) if power else ('movl',['%eax','0x8(%ecx)'])))
    for pc,instruction in tests:
        changed = dict(code)
        changed[pc] = instruction
        try:
            replay(machine(obj,min(counts)),obj,section,changed,ends,refs)
        except ValueError:
            continue
        raise ValueError(f'width-16 Vec constructor accepted an altered instruction at {pc:#x}')
    return ZeroVecBinding(obj.symbols[symbol],outcomes),len(tests)
