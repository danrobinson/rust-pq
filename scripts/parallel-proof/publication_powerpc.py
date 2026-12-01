"""Replay the native uncontended Once setter on big-endian ELFv1 PowerPC64."""

import re
import subprocess


FLAG, CLOSURE, VTABLE, DESCRIPTOR, CALLBACK, TOC, ENV, STACK = range(0x1000,0x9000,0x1000)


def decode(objdump,obj,symbol,section_prefix='.text.unlikely.'):
    def tool(*args):
        return subprocess.check_output([objdump,*args,obj],text=True)
    offset, = re.findall(rf'(?m)^([0-9a-f]+) [gl]\s+F \.opd\s+[0-9a-f]+ {re.escape(symbol)}$',tool('--syms'))
    section = section_prefix + symbol
    opd = tool('--reloc').split('RELOCATION RECORDS FOR [.opd]:\n',1)[1].split('\n\n',1)[0]
    if not re.search(rf'(?m)^{offset} R_PPC64_ADDR64\s+{re.escape(section)}$',opd):
        raise ValueError('PowerPC64 Once descriptor does not point to its native body')
    toc_offset = f'{int(offset,16)+8:016x}'
    if not re.search(rf'(?m)^{toc_offset} R_PPC64_TOC\s+(?:\*ABS\*|\.TOC\.)$',opd):
        raise ValueError('PowerPC64 Once descriptor lacks its TOC relocation')
    text = tool('--disassemble','--section',section,'--no-symbolize-operands','--no-show-raw-insn','--reloc')
    if not re.search(rf'(?m)^0+ <{re.escape(section)}>:',text):
        raise ValueError('missing descriptor-relative PowerPC64 entry')
    code = {}
    for addr,op,operands in re.findall(r'(?m)^\s*([0-9a-f]+):[ \t]+([a-z][a-z.\d+-]*)([^\n]*)$',text):
        args = re.split(r',\s*',re.split(r'\s*(?:<|#)',operands,1)[0].strip()) if operands.strip() else []
        code[int(addr,16)] = op,args
    reloc = {int(addr,16) for addr in re.findall(r'(?m)^\s*([0-9a-f]+):[ \t]+R_PPC64_',text)}
    return code,reloc


class Machine:
    def __init__(self,claim_failures,release_failures=0):
        self.regs = {i:f'incoming-r{i}' for i in range(32)}
        self.regs.update({1:STACK,3:FLAG,4:1,5:CLOSURE,6:VTABLE})
        self.saved = {i:self.regs[i] for i in (1,2,*range(13,32))}
        self.link = 'return'
        self.ctr = None
        self.cr = {}
        self.stack = {}
        self.state = 3
        self.events = []
        self.failures = {'claim':claim_failures,'release':release_failures}
        self.reservation = None
        self.attempts = {'claim':[],'release':[]}
        self.flag_load = None
        self.load_compare = None
        self.load_branch = None
        self.claim_synced = False
        self.release_synced = False

    @staticmethod
    def m(value,bits=64):
        return value % (1 << bits)

    def get(self,register):
        return self.regs[int(register)]

    def put(self,register,value):
        if register == self.flag_load:
            self.flag_load = None
        self.regs[int(register)] = self.m(value) if isinstance(value,int) else value

    def address(self,operand):
        disp,base = re.fullmatch(r'(-?\d+)\((\d+)\)',operand).groups()
        return self.get(base)+int(disp)

    def stack_address(self,at,size):
        # ELFv1 saves the frame pointer in the leaf save area before stdu.
        return self.regs[1]-224 <= at <= STACK+32-size and at % size == 0

    def read(self,at,size):
        descriptor = {VTABLE+32:DESCRIPTOR,DESCRIPTOR:CALLBACK,DESCRIPTOR+8:TOC,DESCRIPTOR+16:ENV}
        if at in descriptor and size==8:
            return descriptor[at]
        if not self.stack_address(at,size):
            raise ValueError('PowerPC64 load left its expected live frame')
        data = [self.stack[at+i] for i in range(size)]
        if size==8 and isinstance(data[0],str) and all(item==data[0] for item in data):
            return data[0]
        return int.from_bytes(bytes(data),'big')

    def write(self,at,size,value):
        if not self.stack_address(at,size):
            raise ValueError('PowerPC64 store left its expected live frame')
        if isinstance(value,str):
            if size!=8:
                raise ValueError('PowerPC64 used part of an unconstrained register')
            data = [value]*size
        else:
            data = self.m(value,size*8).to_bytes(size,'big')
        self.stack.update((at+i,b) for i,b in enumerate(data))

    def compare(self,a,b,field=0):
        self.cr.update({field*4:a<b,field*4+1:a>b,field*4+2:a==b})

    def indexed(self,ra,rb):
        return (0 if ra=='0' else self.get(ra)) + self.get(rb)

    def run(self,native,intercept=None,*,limit=160,entry=0):
        code,reloc = native
        pc = entry
        for _ in range(limit):
            op,args = code[pc]
            nxt = pc+4
            if intercept is not None and intercept(pc,nxt,op,args):
                pc = nxt
                continue
            if pc in reloc:
                raise ValueError('unexpected relocation on the uncontended PowerPC64 path')
            if op=='blr' and not args:
                return
            elif op=='bclr' and args==['12','2']:
                if self.cr[2]:
                    return
            elif op=='mflr':
                self.put(args[0],self.link)
            elif op=='mtlr':
                self.link = self.get(args[0])
            elif op=='mr':
                self.put(args[0],self.get(args[1]))
            elif op=='li':
                self.put(args[0],int(args[1]))
            elif op=='addi':
                self.put(args[0],self.get(args[1])+int(args[2]))
            elif op=='rldic' and args[2:]==['0','32']:
                self.put(args[0],self.m(self.get(args[1]),32))
            elif op=='clrlwi':
                self.put(args[0],self.m(self.get(args[1]),32-int(args[2])))
            elif op=='rlwinm' and args[2]=='0':
                start,end = map(int,args[3:])
                mask = ((1 << (end-start+1))-1) << (31-end)
                self.put(args[0],self.get(args[1]) & mask)
            elif op=='andi.':
                value = self.get(args[1]) & int(args[2])
                self.put(args[0],value)
                self.compare(value,0)
            elif op in ('std','stw','stb','stdu'):
                value,at = self.get(args[0]),self.address(args[1])
                self.write(at,{'std':8,'stdu':8,'stw':4,'stb':1}[op],value)
                if op=='stdu':
                    self.put(re.search(r'\((\d+)\)',args[1])[1],at)
            elif op in ('ld','lwz','lbz'):
                at = self.address(args[1])
                if op=='lwz' and at==FLAG:
                    self.put(args[0],self.state)
                    self.flag_load = args[0]
                else:
                    self.put(args[0],self.read(at,{'ld':8,'lwz':4,'lbz':1}[op]))
            elif op=='ldx':
                self.put(args[0],self.read(self.indexed(*args[1:]),8))
            elif op=='cmpldi':
                self.compare(self.get(args[0]),int(args[1]))
            elif op=='cmpd':
                self.compare(self.get(args[1]),self.get(args[2]),int(args[0]))
                if args == ['7',self.flag_load,self.flag_load]:
                    self.load_compare = pc
            elif op in ('cmplw','cmplwi','cmpwi'):
                a = self.m(self.get(args[0]),32)
                b = self.m(self.get(args[1]) if op=='cmplw' else int(args[1]),32)
                if op=='cmpwi':
                    a,b = ((v ^ 0x80000000)-0x80000000 for v in (a,b))
                self.compare(a,b)
            elif op=='b':
                nxt = int(args[0],16)
            elif op in ('bt','bf','bf-'):
                bit,target = int(args[0]),int(args[1],16)
                if self.load_compare == pc-4 and bit==30 and op=='bf-' and target==pc+4:
                    self.load_branch = pc
                if self.cr[bit] == (op=='bt'):
                    nxt = target
            elif op=='isync':
                if self.load_branch != pc-4:
                    raise ValueError('PowerPC64 initial read lacks the checked acquire dependency')
                self.events.append(('load',self.state))
            elif op=='lwsync':
                if self.state==1:
                    if ('copy',1) in self.events:
                        self.release_synced = True
                    else:
                        self.claim_synced = True
            elif op=='lwarx':
                if self.indexed(*args[1:]) != FLAG:
                    raise ValueError('PowerPC64 reservation names the wrong cell')
                self.reservation = self.state
                self.put(args[0],self.state)
            elif op=='stwcx.':
                kind = 'claim' if self.state==3 else 'release'
                before,value = {'claim':(3,1),'release':(1,0)}[kind]
                if (self.indexed(*args[1:]),self.reservation,self.state,self.get(args[0]))!=(FLAG,before,before,value):
                    raise ValueError('PowerPC64 exclusive store does not match the observed cell')
                if kind=='release' and not self.release_synced:
                    raise ValueError('PowerPC64 completion exchange lacks a release barrier')
                tries = self.attempts[kind]
                tries.append((pc,dict(self.regs),dict(self.cr),dict(self.stack),self.reservation,
                              self.link,self.ctr,self.flag_load,self.load_compare,self.load_branch,
                              self.claim_synced,self.release_synced,tuple(self.events),self.state))
                self.reservation = None
                success = len(tries) > self.failures[kind]
                self.cr.update({0:False,1:False,2:success})
                if success:
                    self.state = value
                    self.events.append((kind,value))
            elif op=='mtctr':
                self.ctr = self.get(args[0])
            elif op=='bctrl' and not args:
                frame = self.regs[4]
                if (self.ctr,self.regs[2],self.regs[3],self.regs[11],self.state)!=(CALLBACK,TOC,CLOSURE,ENV,1):
                    raise ValueError('PowerPC64 selected the wrong callback descriptor')
                if not self.claim_synced or self.read(frame,4) or self.read(frame+4,1) or self.regs[1]%16:
                    raise ValueError('PowerPC64 callback was not called with a normal acquired state')
                self.events.append(('copy',1))
                self.link = nxt
                for reg in (0,2,*range(3,13)):
                    self.regs[reg] = f'clobbered-r{reg}'
                self.cr.clear()
            else:
                raise ValueError(f'unsupported PowerPC64 instruction at {pc:#x}: {op} {args}')
            pc = nxt
        raise ValueError('PowerPC64 Once did not return on its uncontended path')


def check(objdump,symbol,obj):
    native = decode(objdump,obj,symbol)
    for claim in (0,2):
        for release in (0,2):
            machine = Machine(claim,release)
            machine.run(native)
            if (machine.events != [('load',3),('claim',1),('copy',1),('release',0)] or machine.link!='return'
                    or any(machine.regs[r]!=value for r,value in machine.saved.items())):
                raise ValueError('PowerPC64 Once did not publish and return as specified')
            for kind,steps in machine.attempts.items():
                failures = machine.failures[kind]
                if len(steps)!=failures+1 or (failures and steps[1]!=steps[2]):
                    raise ValueError('PowerPC64 exclusive retry state does not repeat')
