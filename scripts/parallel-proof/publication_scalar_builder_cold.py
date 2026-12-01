"""Replay the native OnceLock initializer wrapper for pool::available_threads."""

from dataclasses import dataclass
from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
BUILDER = runpy.run_path(str(HERE/'publication_scalar_builder_parent.py'))
Pointer, RETURN, GOT, require, I686BuilderEntry, PowerPCBuilderEntry = (
    BUILDER[name] for name in ('Pointer','RETURN','GOT','require','I686BuilderEntry','PowerPCBuilderEntry'))
check_callbacks = runpy.run_path(str(HERE/'publication_scalar_pool_count.py'))['check']
POOL = Pointer('PARALLELISM OnceLock')
IMAGE = Pointer('object data')


@dataclass(frozen=True)
class ColdPoolBinding:
    entry: tuple
    counts: frozenset


class ColdInitializer:
    def configure(self,obj,state,threads):
        self.regs = self.saved.copy()
        self.regs[self.sp] = Pointer('stack')
        self.stack = {} if self.power else {0: (4,RETURN)}
        self.byte_stack.clear()
        self.calls = []
        self.read_state = False
        self.initial_state = self.state = state
        self.threads = threads
        self.worker_value = threads if state == 0 else None
        self.state_field = POOL+(8 if self.power else 0)
        self.value_field = POOL+(0 if self.power else 4)
        self.base = Pointer('stack',-self.frame)
        pool, = [name for name in obj.symbols if name.startswith('_R') and '4pool11PARALLELISM' in name]
        self.pool_address = obj.pointer_to(pool)

    def field(self,obj,ref,addend):
        address = obj.pointer_to(ref.symbol,addend)
        if self.pool_address <= address < self.pool_address+2*self.word:
            return POOL+(address-self.pool_address)
        return IMAGE+address

    def read_input(self,address,size,word):
        require(address == self.state_field and size == 4 and not self.read_state,
                'cold wrapper reads a different OnceLock state')
        self.read_state = True
        return self.state

    def invoke_once(self,obj,section,pc,end,op,args,refs,members):
        ((at,ref),) = refs
        require('4sync4once5futex' in ref.symbol and ref.symbol.endswith('4Once4call') and not ref.addend
                and self.initial_state == 3 and self.read_state and not self.calls,
                'cold wrapper calls a different Once backend')
        sp = self.regs[self.sp]
        if self.power:
            require(op == 'bl' and args == [hex(pc)] and at == pc and end == pc+4
                    and ref.kind == 'R_PPC64_REL24' and obj.word(section,pc,4) == 0x48000001
                    and sp == self.base and self.regs['2'] == self.saved['2'] and self.synced,
                    'cold wrapper changes the ELFv1 Once call')
            cell,force,data,table,location = (self.regs[str(r)] for r in range(3,8))
            capture,option = self.base+112,self.base+143
            expected_data = self.base+128
        else:
            require(op == 'calll' and args == [hex(pc+1)] and at == pc+1 and end == pc+5
                    and ref.kind == 'R_386_PLT32' and obj.word(section,pc,1) == 0xe8
                    and obj.word(section,at,4,signed=True) == -4
                    and sp == self.base+(-32) and self.regs['bx'] == GOT,
                    'cold wrapper changes the i686 Once call')
            cell,force,data,table,location = (self.read(sp+4*i,4) for i in range(5))
            capture,option = self.base+12,self.base+7
            expected_data = self.base+8
        require(cell == self.state_field and force == 1 and data == expected_data
                and self.read(data,self.word) == capture
                and self.read(capture,self.word) == self.value_field
                and self.read(capture+self.word,self.word) == option
                and table.region == location.region == IMAGE.region,
                'cold wrapper passes a different cell, vtable or capture')
        obj.check_table(table.offset,members)
        # Normal returning Once contract for this captured callback.
        self.worker_value = self.threads
        self.state = 0
        self.calls.append('once')
        self.clear_volatile()
        if self.power:
            self.link = Pointer('local return',end)
            low,high = sp.offset+8,sp.offset+112
            self.stack = {at:item for at,item in self.stack.items() if at+item[0] <= low or high <= at}
            self.byte_stack = {at:byte for at,byte in self.byte_stack.items() if not low <= at < high}

    def returned(self):
        self.check_frame()
        require(self.read_state and self.state == 0 and self.worker_value == self.threads
                and self.calls == (['once'] if self.initial_state == 3 else []),
                'cold wrapper does not preserve or publish the initialized count')
        return self.worker_value


class I686ColdInitializer(ColdInitializer,I686BuilderEntry):
    def __init__(self,obj,state,threads):
        super().__init__(obj,16,0,threads)
        self.frame = 28
        self.configure(obj,state,threads)

    def relocated(self,obj,section,pc,end,op,args,refs):
        ((at,ref),) = refs
        if ref.kind == 'R_386_GOTPC':
            self.pic_relocation(obj,section,pc,end,op,args,refs)
            return
        addend = obj.word(section,at,4,signed=True)
        require(ref.kind == 'R_386_GOTOFF' and not ref.addend and at == end-4 and end == pc+6
                and op in ('leal','movl') and self.xaddr(args[0]) == GOT+addend,
                'cold wrapper changes a GOT-relative operand')
        address = self.field(obj,ref,addend)
        self.regs[args[1][2:]] = self.read(address,4) if op == 'movl' else address


class PowerColdInitializer(ColdInitializer,PowerPCBuilderEntry):
    def __init__(self,obj,state,threads):
        super().__init__(obj,16,0,threads)
        self.frame = 144
        self.configure(obj,state,threads)

    def relocated(self,obj,section,pc,end,op,args,refs):
        ((at,ref),) = refs
        require(at == pc+2 and end == pc+4 and self.regs['2'] == self.saved['2'],
                'cold wrapper changes an ELFv1 TOC field')
        address = self.field(obj,ref,ref.addend)
        dest = args[0]
        if ref.kind == 'R_PPC64_TOC16_HA':
            require(op == 'addis' and args[1:] == ['2','0'], 'cold wrapper changes the high TOC operand')
            self.regs[dest] = ('high',address)
            return
        require(ref.kind == 'R_PPC64_TOC16_LO' and op in ('addi','lwz'),
                'cold wrapper changes the low TOC operand')
        base = args[1] if op == 'addi' else args[1][2:-1]
        require(self.regs[base] == ('high',address) and
                (args[2] == '0' if op == 'addi' else args[1] == f'0({base})'),
                'cold wrapper combines different TOC locations')
        self.regs[dest] = address if op == 'addi' else self.read(address,4)

    def pstep(self,op,args):
        if op == 'isync':
            require(self.read_state and not self.synced,'cold wrapper changes the acquire sequence')
            self.synced = True
        else:
            super().pstep(op,args)


def replay(machine,obj,section,code,ends,refs,members):
    pc = 0
    for _ in range(len(code)):
        op,args = code[pc]
        end = ends[pc]
        try:
            if op in ('blr','retl') or op == 'bclr' and machine.comparison_bit(2):
                require(not refs[pc] and (args == ['12','2'] if op == 'bclr' else not args)
                        and (not machine.power or machine.synced), 'cold wrapper changes the return')
                return machine.returned()
            if op == 'calll' and not refs[pc]:
                machine.call(obj,section,pc,end,args,[],None)
            elif op in ('bl','calll'):
                machine.invoke_once(obj,section,pc,end,op,args,refs[pc],members)
            elif refs[pc]:
                machine.relocated(obj,section,pc,end,op,args,refs[pc])
            elif op == 'jmp':
                end = int(args[0],16)
            elif op == 'jne':
                if machine.branch_taken(op):
                    end = int(args[0],16)
            elif op == 'bf-':
                require(args == ['30',hex(end)] and code[pc-4] == ('cmpd',['7','3','3'])
                        and code[end] == ('isync',[]) and machine.comparison_bit(30),
                        'cold wrapper changes its PowerPC64 acquire dependency')
            elif op != 'bclr':
                (machine.pstep if machine.power else machine.xstep)(op,args)
        except (ValueError, KeyError, TypeError) as error:
            raise ValueError(f'pool OnceLock wrapper at {pc:#x} {op} {args}: {error}') from error
        pc = end
    raise ValueError('pool OnceLock wrapper did not return')


def check(objdump,path,obj,instruction_ends,symbol):
    power = obj.order == 'big'
    decoder = runpy.run_path(str(HERE/('publication_powerpc.py' if power else 'publication_x86.py')))['decode']
    code,_ = decoder(objdump,path,symbol,*(['.text.unlikely.'] if power else []))
    section,entry = obj.symbols['.text.unlikely.'+symbol]
    ends = instruction_ends(objdump,path,obj.sections[section],obj)
    require(entry == min(code) == 0 and set(code) == set(ends), 'cold wrapper has incomplete native coverage')
    refs = {pc:obj.code_relocations(section,pc,ends[pc]) for pc in code}
    callbacks = [name for name in obj.symbols if '4pool17available_threads' in name]
    (shim,) = [name for name in callbacks if name.startswith('_RNS') and '6vtable' in name]
    (body,) = [name for name in callbacks if name.startswith('_RNC') and '15call_once_force' in name]
    members = (shim,body)
    outcomes,callback_mutations = check_callbacks(objdump,path,obj,instruction_ends,members)
    architecture = 'PowerPC64' if power else 'i686'
    print(f'{architecture}: checked {len(outcomes)*len(members)} worker-count callback cases '
          f'and rejected {callback_mutations} mutations', flush=True)
    machine = PowerColdInitializer if power else I686ColdInitializer
    published = frozenset(replay(machine(obj,state,count),obj,section,code,ends,refs,members)
                          for state in (0,3) for count in set(outcomes.values()))
    (force,) = [pc for pc in code if code[pc] == (('li',['4','1']) if power else ('pushl',['$0x1']))]
    changed = dict(code)
    changed[force] = ('li',['4','0']) if power else ('pushl',['$0x0'])
    try:
        replay(machine(obj,3,2),obj,section,changed,ends,refs,members)
    except ValueError:
        return ColdPoolBinding(obj.symbols[symbol],published),1
    raise ValueError('native OnceLock wrapper accepted a changed force argument')
