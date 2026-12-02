"""Replay each native Once initializer across its checked backend call."""

import re
import runpy
from pathlib import Path


HERE = Path(__file__).resolve().parent
OBJECT = runpy.run_path(str(HERE / 'publication_object.py'))['Object']
ARM = runpy.run_path(str(HERE / 'publication_aarch64.py'))
INTEL = runpy.run_path(str(HERE / 'publication_x86.py'))
POWER = runpy.run_path(str(HERE / 'publication_powerpc.py'))
CALLER = runpy.run_path(str(HERE / 'publication_caller.py'))
SPONGE = runpy.run_path(str(HERE / 'publication_scalar_absorb.py'))
ABSORB_LOOP = runpy.run_path(str(HERE / 'publication_scalar_absorb_loop.py'))
KECCAK = runpy.run_path(str(HERE / 'publication_scalar_keccak.py'))
FORS_NODE = runpy.run_path(str(HERE / 'publication_scalar_fors_node.py'))
XMSS_NODE = runpy.run_path(str(HERE / 'publication_scalar_xmss_node.py'))
WOTS_CHAIN = runpy.run_path(str(HERE / 'publication_scalar_wots_chain.py'))
WOTS_PUBLIC_KEY = runpy.run_path(str(HERE / 'publication_scalar_wots_pk.py'))
SCALAR_DIGEST = runpy.run_path(str(HERE / 'publication_scalar_digest.py'))['check']
SCALAR_DIGEST_CALLER = runpy.run_path(str(HERE / 'publication_scalar_digest_caller.py'))['check']
SCALAR_MRU = runpy.run_path(str(HERE / 'publication_scalar_mru.py'))['check']
OPTION = 0x21000


class Publication:
    def __init__(self,obj,flag,payload,members):
        self.obj = obj
        self.flag = flag
        self.payload = payload
        self.members = members
        self.calls = 0

    def publish(self,machine,args,floor,ceiling,read,write):
        if self.calls or machine.state!=3 or machine.events!=[('load',3)]:
            raise ValueError('native initializer entered the backend without its initial acquire')
        flag,force,closure,table = args
        word = self.obj.pointer
        if (flag,force)!=(self.flag,1) or closure%word or not floor <= closure <= ceiling-word:
            raise ValueError('native initializer passed the wrong flag, force tag or closure slot')
        capture = read(closure,word)
        if (capture%word or not floor <= capture <= ceiling-3*word
                or capture-word < closure < capture+3*word):
            raise ValueError('native initializer closure and capture must occupy separate live stack slots')
        if (read(capture,word),read(capture+word,word))!=(OPTION,self.payload):
            raise ValueError('native initializer captured the wrong input or cell payload pointer')
        scratch = read(capture+2*word,word)
        if not floor <= scratch < ceiling or capture <= scratch < capture+3*word or closure <= scratch < closure+word:
            raise ValueError('native initializer result byte lies outside its separate live slot')
        self.obj.check_table(table,self.members)

        # Compose the separately checked native backend and FnMut callback.
        self.calls += 1
        write(capture,word,0)
        machine.state = 0
        machine.events.extend((('claim',1),('copy',1),('release',0)))


def intel(objdump, path, target, obj, setter, backend, cell, state, publication):
    number, offset = obj.symbols[setter]
    machine = INTEL['Machine'](target)
    width = machine.word
    machine.state = state
    if width==4:
        for at in range(INTEL['STACK'],INTEL['STACK']+16):
            del machine.stack[at]
    first,second = ('cx','dx') if machine.windows or width==4 else ('di','si')
    volatile = ('ax','cx','dx') if width==4 else ('ax','cx','dx','r8','r9','r10','r11')
    if width==8 and not machine.windows:
        volatile += ('di','si')
    if width==8:
        volatile += tuple(f'xmm{i}' for i in range(6 if machine.windows else 16))
    if machine.windows:
        for i in range(6,16):
            name = f'xmm{i}'
            machine.registers[name] = tuple(f'{name}.{j}' for j in range(16))
            machine.saved[name] = machine.registers[name]
    for register in volatile:
        machine.registers[register] = tuple(f'incoming-{register}.{i}' for i in range(16 if register.startswith('xmm') else width))
    machine.put(first,width,cell)
    machine.put(second,width,OPTION)

    def step(pc, nxt, op, args):
        relocations = obj.code_relocations(number,pc,nxt or pc+1)
        if not relocations:
            return False
        [(at, reference)] = relocations
        kind, name = reference.kind, reference.symbol
        if at + obj.sections[number].address != nxt-4:
            raise ValueError('native Intel relocation does not occupy the final instruction word')
        if obj.apple and reference.mach_attributes != (1,2,1,0):
            raise ValueError('unexpected Mach-O Intel relocation attributes')
        if kind == 'R_386_GOTPC' and op == 'addl':
            return False  # The Intel interpreter checks the GOT setup instruction.
        if kind in ('R_X86_64_PC32','R_X86_64_GOTPCREL'):
            if reference.addend != -4 or obj.word(number,at,4) != 0:
                raise ValueError('unexpected ELF x86-64 PC-relative addend')
        elif reference.addend or obj.word(number,at,4,signed=True) != (-4 if kind=='R_386_PLT32' else 0):
            raise ValueError('unexpected native Intel relocation addend')
        if op in ('leaq','leal'):
            operand = '(%ebx)' if width==4 else '(%rip)'
            expected_kind = ('R_386_GOTOFF' if width==4 else 'X86_64_RELOC_SIGNED' if obj.apple
                             else 'IMAGE_REL_AMD64_REL32' if obj.windows else 'R_X86_64_PC32')
            if args[0]!=operand or kind!=expected_kind or (width==4 and
                    machine.read('%ebx',4)!=tuple(f'got.{i}' for i in range(4))):
                raise ValueError('unsupported native Intel address relocation')
            machine.write(args[1],width,obj.pointer_to(name))
            return True
        expected_kind = ('R_386_PLT32' if width==4 else 'X86_64_RELOC_BRANCH' if obj.apple
                         else 'IMAGE_REL_AMD64_REL32' if obj.windows else 'R_X86_64_GOTPCREL')
        operand = ['*(%rip)'] if kind=='R_X86_64_GOTPCREL' else [hex(at+obj.sections[number].address) if width==4 else hex(nxt)]
        stack = machine.sp()
        if (op!=('calll' if width==4 else 'callq') or name!=backend or kind!=expected_kind or stack%16
                or args!=operand):
            raise ValueError('unexpected native Intel call relocation')
        if width==4:
            abi = tuple(machine.load(stack+i*width,width) for i in range(4))
            capture_floor = stack+5*width
        elif machine.windows:
            abi = (machine.read('%rcx',8),machine.read('%dl',1),machine.read('%r8',8),machine.read('%r9',8))
            capture_floor = stack+40
        else:
            abi = (machine.read('%rdi',8),machine.read('%rsi',8)&255,
                   machine.read('%rdx',8),machine.read('%rcx',8))
            capture_floor = stack
        publication.publish(machine,abi,capture_floor,INTEL['STACK']-width,machine.load,machine.store)
        for at in range(stack,stack+(32 if machine.windows else 5*width if width==4 else 0)):
            machine.stack.pop(at,None)
        for reg in volatile:
            del machine.registers[reg]
        machine.flags = None
        return True

    native = INTEL['decode'](objdump,path,setter)
    if min(native[0]) != obj.sections[number].address+offset:
        raise ValueError('Intel initializer does not start at its object symbol')
    machine.run(native,step)
    if any(machine.registers[reg]!=value for reg,value in machine.saved.items()):
        raise ValueError('Intel initializer did not restore its nonvolatile registers')
    return machine


def arm(objdump, path, obj, setter, backend, cell, flag, state, publication):
    machine = ARM['Machine'](obj.apple,1,0)
    machine.registers.update(x0=cell,x1=OPTION, x2='incoming-x2', x3='incoming-x3')
    machine.state = state
    if obj.apple:
        machine.saved['x18'] = machine.read('x18')
    vector_low = {f'q{i}': 0x4932894312123450+i for i in range(8,16)}
    machine.registers.update(vector_low)
    active = set()

    def body(symbol):
        number, offset = obj.symbols[symbol]
        if symbol in active:
            raise ValueError('recursive native Arm initializer outline')
        active.add(symbol)
        label = symbol.removeprefix('.text.') if not obj.apple else symbol
        native = ARM['decode'](objdump,path,label)
        code, _ = native
        if min(code) != obj.sections[number].address+offset:
            raise ValueError('Arm initializer does not start at its object symbol')
        pending_page = None

        def step(pc, nxt, op, args):
            nonlocal pending_page
            relocations = obj.code_relocations(number,pc,nxt)
            if not relocations:
                if op not in ('ldar','ldapr','ldapur'):
                    return False
                if (machine.address(args[1]) != flag or args[0][0]!=('x' if obj.apple else 'w')
                        or (op=='ldar')==obj.apple or machine.events):
                    raise ValueError('Arm initializer acquire did not read its flag')
                machine.write(args[0],machine.state)
                machine.events.append(('load',machine.state))
                return True
            [(at, reference)] = relocations
            if at != pc-obj.sections[number].address:
                raise ValueError('Arm relocation does not name the instruction word')
            kind, name, addend = reference.kind,reference.symbol,reference.addend
            page = 'ARM64_RELOC_PAGE21' if obj.apple else 'R_AARCH64_ADR_PREL_PG_HI21'
            low = 'ARM64_RELOC_PAGEOFF12' if obj.apple else 'R_AARCH64_ADD_ABS_LO12_NC'
            if obj.apple and reference.mach_attributes != (int(kind!=low),2,1,0):
                raise ValueError('unexpected Mach-O Arm relocation attributes')
            if kind == page and op == 'adrp':
                if int(args[1],0) != pc&~4095:
                    raise ValueError('unexpected Arm page addend in the instruction')
                pending_page = nxt,args[0],name,addend
                machine.write(args[0],obj.pointer_to(name,addend)&~4095)
                return True
            if (kind == low and op == 'add' and args[2]=='#0x0'
                    and pending_page == (pc,args[1],name,addend)):
                ptr = obj.pointer_to(name,addend)
                machine.write(args[0],machine.read(args[1])+(ptr&4095))
                return True
            branch = 'ARM64_RELOC_BRANCH26' if obj.apple else {'bl':'R_AARCH64_CALL26','b':'R_AARCH64_JUMP26'}.get(op)
            if op not in ('bl','b') or kind!=branch or addend or int(args[0],0)!=pc or machine.read('sp')%16:
                raise ValueError(f'unsupported native Arm relocation {reference}')
            if name == backend:
                abi = tuple(machine.read(reg) for reg in ('x0','w1','x2','x3'))
                publication.publish(machine,abi,machine.read('sp'),ARM['STACK'],machine.load,machine.store)
                for i in range(18 if obj.apple else 19):
                    del machine.registers[f'x{i}']
                for i in range(32):
                    reg = f'q{i}'
                    if reg in vector_low:
                        machine.write(reg,(machine.read(reg)&((1<<64)-1)) | (0xb38d59c06b4b0dd1<<64))
                    else:
                        machine.registers.pop(reg,None)
                machine.flags = None
                if op=='bl':
                    machine.write('x30',nxt)
                return 'return' if op=='b' else True
            if not re.fullmatch(r'(?:_|\.text\.)OUTLINED_FUNCTION_\d+',name):
                raise ValueError(f'unexpected native initializer outline {name}')
            link = nxt if op=='bl' else machine.read('x30')
            machine.write('x30',link)
            body(name)
            if machine.read('x30') != link:
                raise ValueError('Arm initializer outline returned to the wrong instruction')
            return 'return' if op=='b' else True

        machine.run(native,{},intercept=step)
        active.remove(symbol)

    body(setter)
    if any(machine.read(reg)!=value for reg,value in machine.saved.items()):
        raise ValueError('Arm initializer did not restore its stack, link and nonvolatile registers')
    if any(machine.read(reg)&((1<<64)-1)!=value for reg,value in vector_low.items()):
        raise ValueError('Arm initializer did not preserve its nonvolatile SIMD register halves')
    return machine


def power(objdump, path, obj, setter, backend, cell, state, publication):
    machine = POWER['Machine'](0)
    machine.regs.update({2:0,3:cell,4:OPTION})
    machine.saved[2] = machine.regs[2]
    machine.state = state
    saved_cr = {bit: bool(bit%2) for bit in range(8,20)}
    machine.cr.update(saved_cr)
    section = '.text.unlikely.'+setter
    number, _ = obj.symbols[section]
    pending_toc = None
    restore_toc = None

    def step(pc, nxt, op, args):
        nonlocal pending_toc, restore_toc
        relocations = obj.code_relocations(number,pc,nxt)
        if restore_toc is not None:
            resume, toc = restore_toc
            if pc!=resume or op!='nop' or args or relocations:
                raise ValueError('PowerPC64 initializer lacks its ELFv1 TOC restore slot')
            machine.regs[2] = toc
            restore_toc = None
            return True
        if not relocations:
            return False
        [(at, reference)] = relocations
        kind, name, addend = reference.kind,reference.symbol,reference.addend
        if kind in ('R_PPC64_TOC16_HA','R_PPC64_TOC16_LO') and at==pc+2 and args[2]=='0':
            address = obj.pointer_to(name,addend)
            low = ((address+32768)%65536)-32768
            if kind=='R_PPC64_TOC16_HA' and op=='addis' and args[1]=='2':
                pending_toc = nxt,args[0],name,addend
                machine.put(args[0],machine.get(args[1])+address-low)
                return True
            if kind=='R_PPC64_TOC16_LO' and op=='addi' and pending_toc==(pc,args[1],name,addend):
                machine.put(args[0],machine.get(args[1])+low)
                return True
        if (op!='bl' or kind!='R_PPC64_REL24' or name!=backend or addend or at!=pc or
                int(args[0],0)!=pc or machine.regs[1]%16):
            raise ValueError(f'unsupported native PowerPC64 relocation {reference}')
        abi = tuple(machine.regs[reg] for reg in range(3,7))
        stack = machine.regs[1]
        publication.publish(machine,abi,stack+112,POWER['STACK'],machine.read,machine.write)
        for at in range(stack+8,stack+112):
            machine.stack.pop(at,None)
        restore_toc = nxt,machine.regs[2]
        for reg in (0,2,*range(3,13)):
            machine.regs[reg] = f'clobbered-r{reg}'
        machine.cr = {bit:value for bit,value in machine.cr.items() if 8<=bit<20}
        machine.link = nxt
        machine.ctr = 'clobbered-ctr'
        return True

    machine.run(POWER['decode'](objdump,path,setter),step)
    if (restore_toc is not None or machine.link!='return'
            or any(machine.regs[reg]!=value for reg,value in machine.saved.items())
            or any(machine.cr.get(bit)!=value for bit,value in saved_cr.items())):
        raise ValueError('PowerPC64 initializer did not restore its stack, link and nonvolatile registers')
    return machine


def check_calls(objdump,path,obj,initializers,callers):
    entries = {obj.symbols[obj.spelling(name)]: name for name in initializers}
    if len(entries)!=len(initializers):
        raise ValueError('cached native initializers must have distinct entries')
    for caller,(setter,expected_count) in callers.items():
        symbol = obj.spelling(caller)
        if obj.order=='big':
            number, offset = obj.symbols['.text.'+symbol]
            code, _ = POWER['decode'](objdump,path,symbol,'.text.')
        else:
            number, offset = obj.symbols[symbol]
            decoder = ARM if obj.arm else INTEL
            code, _ = decoder['decode'](objdump,path,symbol)
        section = obj.sections[number]
        if min(code)!=section.address+offset:
            raise ValueError('cached native caller does not start at its LLVM symbol')
        found = 0
        sites = []
        pcs = sorted(code)
        for pc,nxt in zip(pcs,pcs[1:]+[None]):
            op,args = code[pc]
            if op not in ('bl','b','callq','calll','jmp'):
                continue
            stop = pc+4 if obj.arm or obj.order=='big' else nxt or pc+5
            refs = obj.code_relocations(number,pc,stop)
            if not refs:
                if args and args[0].startswith('0x') and (number,int(args[0],0)-section.address) in entries:
                    raise ValueError('cached caller has an unrelocated branch to a native initializer')
                continue
            for at,reference in refs:
                if reference.symbol not in obj.symbols:
                    continue
                destination, base = obj.symbols[reference.symbol]
                bias = 4 if reference.kind=='R_X86_64_PLT32' else 0
                resolved = destination,base+reference.addend+bias
                if resolved not in entries:
                    continue
                native_pc = section.address+at
                if obj.arm or obj.order=='big':
                    kind = ('R_PPC64_REL24' if obj.order=='big' else
                            'ARM64_RELOC_BRANCH26' if obj.apple else 'R_AARCH64_CALL26')
                    if (op!='bl' or native_pc!=pc or args!=[hex(pc)] or reference.kind!=kind
                            or obj.apple and reference.mach_attributes!=(1,2,1,0)):
                        raise ValueError('cached caller does not link its Arm or PowerPC64 initializer call')
                else:
                    i686 = obj.pointer==4
                    kind = ('R_386_PC32' if i686 else 'X86_64_RELOC_BRANCH' if obj.apple else
                            'IMAGE_REL_AMD64_REL32' if obj.windows else 'R_X86_64_PLT32')
                    if (op!=('calll' if i686 else 'callq') or native_pc!=pc+1 or stop!=pc+5 or reference.kind!=kind
                            or args!=[hex(pc+1 if i686 else pc+5)] or reference.addend!=-bias
                            or obj.word(number,at,4,signed=True)!=(-4 if i686 else 0)
                            or obj.apple and reference.mach_attributes!=(1,2,1,0)):
                        raise ValueError('cached caller does not link its Intel initializer call')
                if len(refs)!=1 or entries[resolved]!=setter:
                    raise ValueError('cached caller links the wrong native initializer')
                found += 1
                sites.append(pc)
        if found!=expected_count:
            raise ValueError(f'{caller}: found {found} native initializer calls for {expected_count} LLVM calls')
        scalar_worker = (obj.pointer==4 or obj.order=='big') and caller.startswith('_RNC') and (
            '9shake_ops13sign_parallel' in caller or '8sha2_ops13sign_parallel' in caller)
        wide_sha2 = (not scalar_worker and caller.startswith('_RNC') and '8sha2_ops13sign_parallel' in caller)
        CALLER['check'](obj,number,code,sites,initializers[setter][0],scalar_worker=scalar_worker,
                        shake='9shake_ops13sign_parallel' in caller,
                        wide_sha2=wide_sha2)
        if wide_sha2 and obj.arm and obj.apple and initializers[setter][0] == 16:
            # A widened SHA-256 scratch index loses the bound that protects the saved pointers.
            indexed = {args[1].split(', ')[1] for op,args in code.values()
                       if op == 'str' and re.fullmatch(r'\[x\d+, x\d+, lsl #4\]', args[1])}
            mutated = {pc: (op, [*args[:2], '#0x7fffffffffffffff'])
                       if op == 'and' and args[0] in indexed and args[2] == '#0x3' else (op,args)
                       for pc,(op,args) in code.items()}
            if mutated != code:
                try:
                    CALLER['check'](obj,number,mutated,sites,16,wide_sha2=True)
                except ValueError as error:
                    if 'changes the counter, increment, or queue bound' not in str(error):
                        raise
                else:
                    raise ValueError('SHA-2 claim checker accepted an unbounded scratch index')


def check(objdump,readobj,target,path,initializers,callers=None,*,digest_binding=None,geometry=()):
    obj = OBJECT(readobj,path,target)
    if callers is not None:
        check_calls(objdump,path,obj,initializers,callers)
        if (obj.pointer == 4 or obj.order == 'big') and any(
                name.startswith('_RNC') and '9shake_ops13sign_parallel' in name for name in callers):
            KECCAK['check'](objdump, path, obj)
            SPONGE['check'](objdump, path, obj, KECCAK['instruction_ends'])
            ABSORB_LOOP['check'](objdump, path, obj, KECCAK['instruction_ends'])
            SPONGE['check_finish'](objdump, path, obj, KECCAK['instruction_ends'])
            if digest_binding is not None:
                digests, sponge, digest_callers = digest_binding
                SCALAR_DIGEST(objdump, path, obj, KECCAK['instruction_ends'], SPONGE['sponge_body'],
                              digests, sponge, [(params['n'], params['m']) for params in geometry])
                policy = SCALAR_MRU(objdump, path, obj, KECCAK['instruction_ends'], digest_callers, geometry)
                SCALAR_DIGEST_CALLER(objdump, path, obj, KECCAK['instruction_ends'], digest_callers, geometry, policy)
            FORS_NODE['check'](objdump, path, obj, KECCAK['instruction_ends'])
            XMSS_NODE['check'](objdump, path, obj, KECCAK['instruction_ends'])
            WOTS_CHAIN['check'](objdump, path, obj, KECCAK['instruction_ends'])
            WOTS_PUBLIC_KEY['check'](objdump, path, obj, KECCAK['instruction_ends'])
            if geometry:
                (builder_backend,) = {obj.spelling(backend) for _,backend,_ in initializers.values()}
                worker = runpy.run_path(str(HERE / 'publication_scalar_worker_retirement.py'))['check']
                worker(objdump,path,obj,KECCAK['instruction_ends'],target)
                panic = runpy.run_path(str(HERE / 'publication_scalar_panic.py'))['check']
                panic(objdump,path,obj,KECCAK['instruction_ends'],target)
                builder = runpy.run_path(str(HERE / 'publication_scalar_builder.py'))['check']
                builder(objdump,path,obj,KECCAK['instruction_ends'],geometry,backend=builder_backend)
    for setter,(width,backend,members) in initializers.items():
        projection = ARM if obj.arm else POWER if obj.order=='big' else INTEL
        flag = projection['FLAG']
        cell = flag if obj.apple and width==24 else flag-width
        payload = cell+8 if obj.apple and width==24 else cell
        setter,backend = obj.spelling(setter),obj.spelling(backend)
        for state in (3,0):
            publication = Publication(obj,flag,payload,members)
            if obj.arm:
                machine = arm(objdump,path,obj,setter,backend,cell,flag,state,publication)
            elif obj.order=='big':
                machine = power(objdump,path,obj,setter,backend,cell,state,publication)
            else:
                machine = intel(objdump,path,target,obj,setter,backend,cell,state,publication)
            expected = [('load',state)]
            if state==3:
                expected.extend((('claim',1),('copy',1),('release',0)))
            if machine.events!=expected or machine.state!=0 or publication.calls!=int(state==3):
                raise ValueError(f'{target}: native Once initializer did not return with the expected publication trace')
