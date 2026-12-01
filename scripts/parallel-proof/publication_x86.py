"""Replay the native uncontended Once setter on the pinned Intel targets."""

import re
import subprocess


FLAG, CLOSURE, VTABLE, CALLBACK, RETURN, STACK = range(0x1000,0x7000,0x1000)
IMPORTS = {'syscall','__errno_location','__imp_WaitOnAddress','__imp_GetLastError'}


def decode(objdump, obj, symbol):
    text = subprocess.check_output([objdump,f'--disassemble-symbols={symbol}','--no-symbolize-operands',
                                    '--no-show-raw-insn','--reloc',obj],text=True)
    code = {}
    for pc, op, operands in re.findall(r'(?m)^\s*([0-9a-f]+):[ \t]+([a-z][a-z.\d]*)([^\n]*)$',text):
        source = re.split(r'\s*(?:<|#)', operands, 1)[0].strip()
        code[int(pc,16)] = op, re.split(r',\s*(?![^()]*\))',source) if source else []
    reloc = {int(pc,16):(kind,name) for pc,kind,name in re.findall(
        r'(?m)^\s*([0-9a-f]+):[ \t]+((?:R_386|R_X86_64|IMAGE_REL_AMD64)_\w+)\s+(\w+)(?:-0x4)?$',text)}
    if not code:
        raise ValueError(f'cannot disassemble {symbol}')
    return code,reloc


class Machine:
    def __init__(self, target):
        self.apple = target.endswith('apple-darwin')
        self.windows = target.endswith('windows-msvc')
        self.word = 4 if target.startswith('i686-') else 8
        self.width = 8 if self.apple else 4
        regs = ('ax','bx','cx','dx','sp','bp','si','di')
        self.registers = {r: tuple(f'{r}.{i}' for i in range(self.word))
                          for r in (*regs, *(f'r{i}' for i in range(8,16)))}
        self.saved = {r:self.registers[r] for r in ('bx','bp','r12','r13','r14','r15')}
        if self.windows or self.word==4:
            self.saved.update(si=self.registers['si'],di=self.registers['di'])
        self.stack = {}
        self.flags = None
        self.state = 3
        self.events = []
        self.put('sp',self.word,STACK-self.word)
        self.store(STACK-self.word,self.word,RETURN)
        args = [FLAG,1,CLOSURE,VTABLE]
        if self.word==4:
            for i,val in enumerate(args):
                for j,b in enumerate(val.to_bytes(4,'little')):
                    self.stack[STACK+4*i+j] = b
        else:
            regs = ('cx','dx','r8','r9') if self.windows else ('di','si','dx','cx')
            for reg,val in zip(regs,args):
                self.put(reg,8,val)

    def put(self, reg, width, value):
        data = self.bytes(value,width)
        tail = (0,)*4 if width==4 and self.word==8 else self.registers.get(reg,())[width:]
        self.registers[reg] = data+tail

    @staticmethod
    def bytes(value,width):
        return tuple((value % (1 << (8*width))).to_bytes(width,'little')) if isinstance(value,int) else value

    @staticmethod
    def value(data):
        return int.from_bytes(bytes(data),'little') if all(isinstance(byte,int) for byte in data) else data

    def reg(self, name, width):
        spelling = name.removeprefix('%')
        if spelling.startswith('xmm'):
            if width not in (8,16):
                raise ValueError('unsupported Intel vector move size')
            return spelling
        if spelling in ('al','cl','dl'):
            base,size = spelling[0]+'x',1
        elif spelling.startswith('r') and spelling[1:2].isdigit():
            size = 4 if spelling.endswith('d') else 8
            base = spelling[:-1] if size==4 else spelling
        else:
            size,base = {'e':4,'r':8}[spelling[0]],spelling[1:]
        if width != size:
            raise ValueError(f'wrong native operand width for {name}')
        return base

    def sp(self):
        return self.value(self.registers['sp'])

    def address(self, operand):
        displacement,base = re.fullmatch(r'(-?0x[0-9a-f]+)?\((%\w+)\)',operand).groups()
        return self.read(base,self.word) + (int(displacement,0) if displacement else 0)

    def load(self, address, width):
        if (address,width)==(FLAG,self.width):
            self.events.append(('load',self.state))
            return self.state
        if (address,width)==(VTABLE+4*self.word,self.word):
            return CALLBACK
        if not self.sp() <= address or address+width > STACK+(16 if self.word==4 else 0):
            raise ValueError('Intel load escaped the live stack and known inputs')
        return self.value(tuple(self.stack[address+i] for i in range(width)))

    def store(self, address, width, value):
        if not self.sp() <= address or address+width > STACK:
            raise ValueError('Intel store escaped the active stack')
        self.stack.update((address+i,byte) for i,byte in enumerate(self.bytes(value,width)))

    def read(self, operand, width):
        if operand.startswith('$'):
            return int(operand[1:],0) % (1 << (8*width))
        if operand.startswith('%'):
            return self.value(self.registers[self.reg(operand,width)][:width])
        return self.load(self.address(operand),width)

    def write(self, operand, width, value):
        if operand.startswith('%'):
            self.put(self.reg(operand,width),width,value)
        else:
            self.store(self.address(operand),width,value)

    def push(self,value):
        address = self.sp()-self.word
        self.put('sp',self.word,address)
        self.store(address,self.word,value)

    def callback(self, operand):
        if self.word==4:
            closure, frame = self.load(self.sp(),4), self.load(self.sp()+4,4)
            volatile = ('ax','cx','dx')
        else:
            pair = ('%rcx','%rdx') if self.windows else ('%rdi','%rsi')
            closure,frame = (self.read(reg,8) for reg in pair)
            volatile = ('ax','cx','dx','r8','r9','r10','r11') + (() if self.windows else ('si','di'))
        if (self.read(operand,self.word),closure,self.state) != (CALLBACK,CLOSURE,1) or self.sp() % 16:
            raise ValueError('Intel setter callback ABI or publication state changed')
        if self.windows and frame < self.sp()+32:
            raise ValueError('Once completion state overlaps the Microsoft ABI shadow space')
        if self.load(frame,self.width) or self.load(frame+self.width,1):
            raise ValueError('Intel Once callback did not receive a normal completion state')
        if self.windows:
            for byte in range(self.sp(),self.sp()+32):
                self.stack.pop(byte,None)
        self.events.append(('copy',1))
        for name in volatile:
            self.registers[name] = tuple(f'clobbered-{name}.{i}' for i in range(self.word))
        self.flags = None

    def run(self,native,intercept=None,*,limit=120):
        code, reloc = native
        pcs = sorted(code)
        following = dict(zip(pcs,pcs[1:]))
        pc, locked = pcs[0], False
        for _ in range(limit):
            op,args = code[pc]
            nxt = following.get(pc)
            if intercept is not None and intercept(pc,nxt,op,args):
                pc = nxt
                continue
            width = {'b':1,'l':4,'q':8}.get(op[-1])
            if locked and not op.startswith('cmpxchg'):
                raise ValueError('Intel LOCK prefix detached from the claim instruction')
            if op in ('retq','retl'):
                if self.sp()!=STACK-self.word or self.load(self.sp(),self.word)!=RETURN:
                    raise ValueError('Intel return address or stack pointer changed')
                return
            if op == 'nop' and not args:
                pass
            elif op.startswith('push'):
                self.push(self.read(args[0],width))
            elif op.startswith('pop'):
                self.write(args[0],width,self.load(self.sp(),width))
                self.put('sp',self.word,self.sp()+width)
            elif op in ('movsd','movups'):
                width = 8 if op=='movsd' else 16
                value = self.read(args[0],width)
                if op=='movsd' and args[1].startswith('%xmm'):
                    if args[0].startswith('%'):
                        raise ValueError('unsupported Intel register-to-register MOVSD')
                    self.write(args[1],16,self.bytes(value,8)+(0,)*8)
                else:
                    self.write(args[1],width,value)
            elif op.startswith(('mov','lea','add','sub','and','xor','inc','cmp','test')) and not op.startswith('cmpxchg'):
                family = op[:-1]
                if family=='mov' and args[0]=='(%rip)':
                    [(kind,name)] = [v for p,v in reloc.items() if pc < p < nxt]
                    if kind not in ('R_X86_64_GOTPCREL','IMAGE_REL_AMD64_REL32') or name not in IMPORTS:
                        raise ValueError('unexpected native import on the uncontended Once path')
                    self.write(args[1],width,tuple(f'{name}.{i}' for i in range(width)))
                elif family=='mov':
                    self.write(args[1],width,self.read(args[0],width))
                elif family=='lea':
                    self.write(args[1],width,self.address(args[0]))
                elif family=='add' and self.word==4 and any(pc<p<nxt for p in reloc):
                    [(kind,name)] = [v for p,v in reloc.items() if pc<p<nxt]
                    if (kind,name,args[1],self.read(args[1],4)) != ('R_386_GOTPC','_GLOBAL_OFFSET_TABLE_','%ebx',pc-1):
                        raise ValueError('unexpected i686 GOT setup')
                    self.write('%ebx',4,tuple(f'got.{i}' for i in range(4)))
                elif family=='inc':
                    value = (self.read(args[0],width)+1) % (1 << (8*width))
                    self.write(args[0],width,value)
                    self.flags = value==0,self.flags[1]
                else:
                    a,b = (self.read(opnd,width) for opnd in args)
                    value = {'add':lambda:b+a,'sub':lambda:b-a,'and':lambda:a&b,'xor':lambda:a^b,
                             'cmp':lambda:b-a,'test':lambda:a&b}[family]() % (1 << (8*width))
                    self.flags = value==0,(b<a if family in ('sub','cmp') else b+a >= 1 << (8*width) if family=='add' else False)
                    if family not in ('cmp','test'):
                        self.write(args[1],width,value)
            elif op == 'sete':
                self.write(args[0],1,int(self.flags[0]))
            elif op == 'lock':
                if args or nxt!=pc+1:
                    raise ValueError('bad Intel LOCK prefix encoding')
                locked = True
            elif op.startswith('cmpxchg'):
                acc = '%rax' if width==8 else '%eax'
                if (locked,width,self.address(args[1]),self.read(acc,width),self.read(args[0],width),self.state) != (
                        True,self.width,FLAG,3,1,3):
                    raise ValueError('Intel claim is not a locked INCOMPLETE-to-RUNNING transition')
                self.flags = True,False
                locked = False
                self.state = 1
                self.events.append(('claim',1))
            elif op.startswith('xchg'):
                if (width,self.address(args[1]),self.read(args[0],width),self.state)!=(self.width,FLAG,0,1):
                    raise ValueError('Intel publication did not exchange COMPLETE into the claimed cell')
                self.write(args[0],width,1)
                self.state = 0
                self.events.append(('release',0))
            elif op in ('je','jne','jb','jae','jmp'):
                equal,below = self.flags or (None,None)
                if op!='jmp' and equal is None:
                    raise ValueError('Intel condition flags are unspecified')
                if {'je':equal,'jne':not equal,'jb':below,'jae':not below,'jmp':True}[op]:
                    nxt = int(args[0],0)
            elif op.startswith('call'):
                if args[0].startswith('*') and not any(pc < p < nxt for p in reloc):
                    self.callback(args[0][1:])
                elif self.word==4 and int(args[0],0)==nxt and not any(pc<p<nxt for p in reloc):
                    self.push(nxt)
                else:
                    raise ValueError('unexpected call on the native Intel Once path')
            else:
                raise ValueError(f'unsupported Intel instruction at {pc:#x}: {op} {args}')
            pc = nxt
        raise ValueError('Intel Once did not return within its expected path')


def check(objdump,target,symbol,obj):
    native = decode(objdump,obj,('_' if target.endswith('apple-darwin') else '')+symbol)
    machine = Machine(target)
    machine.run(native)
    if (machine.events != [('load',3),('claim',1),('copy',1),('release',0)] or machine.state != 0
            or any(machine.registers[name]!=value for name,value in machine.saved.items())):
        raise ValueError('Intel Once did not publish or preserve its caller state')
