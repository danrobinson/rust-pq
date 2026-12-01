"""Replay the two native callbacks that populate pool::PARALLELISM."""

from pathlib import Path
import runpy


HERE = Path(__file__).resolve().parent
BUILDER = runpy.run_path(str(HERE/'publication_scalar_builder_parent.py'))
Pointer, RETURN, GOT, require, I686BuilderEntry, PowerPCBuilderEntry = (
    BUILDER[name] for name in ('Pointer','RETURN','GOT','require','I686BuilderEntry','PowerPCBuilderEntry'))
ARG, CAPTURE, WORKERS, COMPLETION, OWNER = (
    Pointer(name) for name in ('Once data','Once closure','worker count','Once state','custom error owner'))


class CountCallback:
    def configure(self,count,error):
        self.count,self.error = count,error
        self.regs = self.saved.copy()
        self.regs[self.sp] = Pointer('stack')
        self.stack = {}
        self.byte_stack.clear()
        self.calls = []
        self.capture = WORKERS
        self.written = None
        self.base = Pointer('stack',-self.frame)
        if self.power:
            self.regs.update({'3':ARG,'4':COMPLETION})
        else:
            self.stack.update({4*i: (4,pointer) for i,pointer in enumerate((RETURN,ARG,COMPLETION))})

    def read_input(self,address,size,word):
        require(size == word and address in (ARG,CAPTURE), 'pool callback reads outside its closure')
        return CAPTURE if address == ARG else self.capture

    def store(self,address,size,value):
        if address.region == CAPTURE.region:
            require(address == CAPTURE and size == self.word and value == 0 and self.capture == WORKERS,
                    'pool callback changes how the closure is consumed')
            self.capture = 0
        elif address.region == WORKERS.region:
            require(address == WORKERS and size == self.word and self.written is None and self.capture == 0,
                    'pool callback changes the destination or writes before consuming its closure')
            self.written = value
        else:
            super().store(address,size,value)

    def invoke(self,obj,section,pc,end,op,args,refs):
        ((at,ref),) = refs
        sp = self.regs[self.sp]
        if self.power:
            require(op == 'bl' and args == [hex(pc)] and at == pc and end == pc+4
                    and ref.kind == 'R_PPC64_REL24' and obj.word(section,pc,4) == 0x48000001
                    and sp == self.base and self.regs['2'] == self.saved['2'],
                    'pool callback changes the ELFv1 import call')
        else:
            require(op == 'calll' and args == [hex(pc+1)] and at == pc+1 and end == pc+5
                    and ref.kind == 'R_386_PLT32' and obj.word(section,pc,1) == 0xe8
                    and obj.word(section,at,4,signed=True) == -4
                    and sp == self.base and (sp.offset+12)%16 == 0 and self.regs['bx'] == GOT,
                    'pool callback changes the i686 import call')
        require(not ref.addend and self.capture == 0 and self.written is None,
                'pool callback calls the runtime out of order')
        if '6thread9functions21available_parallelism' in ref.symbol:
            require(not self.calls, 'pool callback probes parallelism more than once')
            self.calls.append('parallelism')
            self.probe_result(end)
        else:
            require('11CustomOwner' in ref.symbol and '4drop4Drop4drop' in ref.symbol
                    and self.calls == ['parallelism'] and self.error == (1 if self.power else 3),
                    'pool callback drops a different error')
            pointer = self.regs['3'] if self.power else self.read(sp,4)
            if self.power:
                require(pointer == self.base+120 and self.read(pointer,8) == self.error_value-1,
                        'pool callback passes a different PowerPC64 custom error owner')
            else:
                require(pointer == self.base+28 and self.read(pointer,4) == OWNER,
                        'pool callback passes a different i686 custom error owner')
            self.calls.append('drop')
            self.return_from_import(end)

    def returned(self):
        self.check_frame()
        expected = self.count if self.error is None else 1
        calls = ['parallelism']
        if self.error == (1 if self.power else 3):
            calls.append('drop')
        require(self.capture == 0 and self.calls == calls and self.written == expected,
                'pool callback publishes a different worker count')
        return self.written


class I686CountCallback(CountCallback,I686BuilderEntry):
    def __init__(self,obj,count,error):
        super().__init__(obj,16,0,1)
        self.frame = 44
        self.configure(count,error)

    def return_from_import(self,end):
        self.clear_volatile()
        self.flags = None,None
        self.sign = self.overflow = None

    def probe_result(self,end):
        result = self.read(self.regs['sp'],4)
        require(result == self.base+16, 'pool callback supplies a different i686 result area')
        tag = 255 if self.error is None else self.error
        payload = self.count if self.error is None else OWNER if self.error == 3 else 0x1024
        self.store(result,4,0x8a324b00|tag)
        self.store(result+4,4,payload)
        self.return_from_import(end)
        # The SysV hidden sret argument is popped by this callee.
        self.regs['sp'] += 4

    def xstep(self,op,args):
        if op == 'testl' and args[0] == args[1] and self.xread(args[0],4) == WORKERS:
            self.flags = False,False
        elif op == 'cmpb':
            right,left = (self.xread(arg,1) for arg in args)
            require(isinstance(left,int) and isinstance(right,int),'pool callback tests an unknown Result tag')
            self.flags = (left&255) == (right&255),(left&255) < (right&255)
        else:
            super().xstep(op,args)


class PowerCountCallback(CountCallback,PowerPCBuilderEntry):
    def __init__(self,obj,count,error):
        super().__init__(obj,16,0,1)
        self.frame = 144
        self.configure(count,error)
        self.error_value = None if error is None else 0x10400+error

    def return_from_import(self,end):
        self.return_from_call(end)

    def probe_result(self,end):
        self.return_from_import(end)
        self.regs['3'] = int(self.error is not None)
        self.regs['4'] = self.count if self.error is None else self.error_value

    def pstep(self,op,args):
        if op == 'cmpldi' and self.regs[args[0]] == WORKERS:
            require(args[1] == '0','pool callback compares a destination with something other than null')
            self.compare[0] = (1,0)
        else:
            super().pstep(op,args)


def replay(machine,obj,section,code,ends,refs):
    pc = 0
    for _ in range(len(code)):
        op,args = code[pc]
        end = ends[pc]
        try:
            if op in ('blr','retl'):
                require(not args and not refs[pc], 'pool callback changes its return')
                return machine.returned()
            if op == 'calll' and not refs[pc]:
                machine.call(obj,section,pc,end,args,[],None)
            elif op in ('bl','calll'):
                machine.invoke(obj,section,pc,end,op,args,refs[pc])
            elif refs[pc]:
                require(not machine.power and refs[pc][0][1].kind == 'R_386_GOTPC',
                        'pool callback takes an unexpected relocated path')
                machine.pic_relocation(obj,section,pc,end,op,args,refs[pc])
            elif op == 'jmp':
                end = int(args[0],16)
            elif op in ('je','jne'):
                if machine.branch_taken(op):
                    end = int(args[0],16)
            elif op in ('bt','bf'):
                if machine.comparison_bit(int(args[0])) == (op == 'bt'):
                    end = int(args[1],16)
            else:
                (machine.pstep if machine.power else machine.xstep)(op,args)
        except (ValueError, KeyError, TypeError) as error:
            raise ValueError(f'pool worker-count callback at {pc:#x} {op} {args}: {error}') from error
        pc = end
    raise ValueError('pool worker-count callback did not return')


def check(objdump,path,obj,instruction_ends,members):
    power = obj.order == 'big'
    decoder = runpy.run_path(str(HERE/('publication_powerpc.py' if power else 'publication_x86.py')))['decode']
    machine = PowerCountCallback if power else I686CountCallback
    cases = [(1,None),(2,None),(129,None),(2**(obj.pointer*8)-1,None),*((None,tag) for tag in range(4))]
    outcomes = []
    for symbol in members:
        section,entry = obj.symbols['.text.'+symbol]
        code,_ = decoder(objdump,path,symbol,*(['.text.'] if power else []))
        ends = instruction_ends(objdump,path,obj.sections[section],obj)
        require(entry == min(code) == 0 and set(code) == set(ends)
                and (power or obj.symbols[symbol] == (section,0)), 'pool callback has incomplete object coverage')
        refs = {pc:obj.code_relocations(section,pc,ends[pc]) for pc in code}
        outcomes.append({(count,tag): replay(machine(obj,count,tag),obj,section,code,ends,refs)
                         for count,tag in cases})
        store, = [pc for pc in code if code[pc] == (
            ('std',['4','0(30)']) if power else ('movl',['%eax','(%esi)']))]
        altered = dict(code)
        altered[store] = ('std',['4','8(30)']) if power else ('movl',['%eax','0x4(%esi)'])
        try:
            replay(machine(obj,2,None),obj,section,altered,ends,refs)
        except ValueError:
            continue
        raise ValueError('native worker-count callback accepted a different store')
    require(len(outcomes) == 2 and outcomes[0] == outcomes[1], 'the pool callback entries disagree')
    return outcomes[0],len(members)
