"""Check the normal spinning worker from pending acquire to retirement."""

from pathlib import Path
import runpy


HERE = Path(__file__).parent
require = runpy.run_path(str(HERE/'publication_scalar_xmss.py'))['require']
check_descriptor = runpy.run_path(str(HERE/'publication_scalar_digest.py'))['check_descriptor']
WORKER = '28___rust_begin_short_backtraceNCNCNv'


class Body:
    def __init__(self,objdump,path,obj,decode,instruction_ends,name):
        self.obj = obj
        self.name = name
        self.power = obj.order == 'big'
        self.section,entry = obj.symbols['.text.'+name]
        if self.power:
            check_descriptor(obj,name)
        else:
            require(obj.symbols[name] == (self.section,0), 'worker changes an i686 function entry')
        self.code,_ = decode(objdump,path,name,*(['.text.'] if self.power else []))
        self.ends = instruction_ends(objdump,path,obj.sections[self.section],obj)
        require(entry == 0 and 0 in self.code and self.code.keys() == self.ends.keys(),
                'worker has incomplete instruction coverage')
        self.refs = {pc:obj.code_relocations(self.section,pc,nxt) for pc,nxt in self.ends.items()}

    def span(self,start,stop,assembly,relocations=None):
        pc = start
        relocations = relocations or {}
        for line in assembly.strip().splitlines():
            op,*args = line.split()
            require(self.code.get(pc) == (op,args) and self.refs[pc] == relocations.get(pc,[]),
                    f'worker instruction or relocation changed at {pc:#x} in {self.name}')
            pc = self.ends[pc]
        require(pc == stop, 'worker branch window ends at a different instruction')

    def local_call(self,pc,symbol):
        ((at,ref),) = self.refs[pc]
        opcode,args = self.code[pc]
        require(ref.symbol in self.obj.symbols, 'worker calls an undefined local target')
        section,offset = self.obj.symbols[ref.symbol]
        require((section,offset+ref.addend) == self.obj.symbols[symbol],
                'worker calls a different local target')
        if self.power:
            require(opcode == 'bl' and args == [hex(pc)] and at == pc and self.ends[pc] == pc+4
                    and ref.kind == 'R_PPC64_REL24' and self.obj.word(self.section,pc,4) == 0x48000001,
                    'worker changes the ELFv1 call')
        else:
            require(opcode == 'calll' and args == [hex(pc+1)] and at == pc+1 and self.ends[pc] == pc+5
                    and ref.kind == 'R_386_PC32' and not ref.addend
                    and self.obj.word(self.section,pc,1) == 0xe8
                    and self.obj.word(self.section,at,4,signed=True) == -4,
                    'worker changes the i686 call')

    def import_call(self,pc,suffix):
        ((at,ref),) = self.refs[pc]
        matches = ref.symbol == suffix if suffix in ('syscall','__errno_location') else ref.symbol.endswith(suffix)
        require(matches and not ref.addend, 'worker changes a runtime call target')
        if self.power:
            require(at == pc and ref.kind == 'R_PPC64_REL24' and self.code[pc] == ('bl',[hex(pc)])
                    and self.obj.word(self.section,pc,4) == 0x48000001
                    and self.ends[pc] == pc+4 and self.code[pc+4] == ('nop',[]),
                    'worker changes the ELFv1 import call or TOC restore')
        else:
            require(at == pc+1 and ref.kind == 'R_386_PLT32' and self.code[pc] == ('calll',[hex(pc+1)])
                    and self.obj.word(self.section,pc,1) == 0xe8 and self.ends[pc] == pc+5
                    and self.obj.word(self.section,at,4,signed=True) == -4,
                    'worker changes the i686 import call')


def intel(worker,runner):
    ((at,got),) = worker.refs[0x1a]
    require(at == 0x1c and (got.kind,got.symbol,got.addend) == ('R_386_GOTPC','_GLOBAL_OFFSET_TABLE_',0)
            and worker.obj.word(worker.section,at,4) == 8,
            'worker changes the i686 PIC adjustment')
    worker.span(0,0x34,'''
        pushl %ebp
        pushl %ebx
        pushl %edi
        pushl %esi
        subl $0x2c %esp
        movl 0x40(%esp) %edi
        movl 0x44(%esp) %ebp
        calll 0x14
        popl %ebx
        movl $0x1 %esi
        addl $0x8 %ebx
        leal 0x18(%edi) %eax
        leal 0x28(%edi) %ecx
        movl %ebp 0x28(%esp)
        movl %eax 0x24(%esp)
        movl %ecx 0x20(%esp)
        jmp 0x50
    ''',{0x1a:worker.refs[0x1a]})
    worker.span(0x50,0x5c,'''
        movl 0x40(%ebp) %eax
        cmpl $0x2 %eax
        je 0x110
    ''')
    worker.span(0x110,0x126,'''
        movzbl 0x14(%edi) %eax
        cmpb $0x2 %al
        movb %al 0x14(%esp)
        je 0x2b7
        movl 0x10(%edi) %edx
        movl 0xc(%edi) %ecx
    ''')
    worker.span(0x12b,0x132,'''
        testb $0x1 0x14(%esp)
        je 0x137
    ''')
    require(worker.ends[0x126] == 0x12b and worker.ends[0x132] == 0x137,
            'worker changes the callback or scrub return locations')
    worker.span(0x137,0x15d,'''
        movl $0x0 0x40(%ebp)
        movl $0xfffffffe %eax
        lock
        xaddl %eax 0x24(%edi)
        cmpl $0x4 %eax
        jae 0x50
        movzbl 0x35(%edi) %eax
        testb %al %al
        je 0x50
    ''')
    require(worker.obj.word(worker.section,0x143,5) == 0x2447c10ff0,
            'worker decrement is not locked at the counted word')
    for pc in (0x168,0x197):
        ((at,panic_count),) = worker.refs[pc]
        require(at == pc+2 and panic_count.kind == 'R_386_GOT32' and not panic_count.addend
                and panic_count.symbol.endswith('11panic_count18GLOBAL_PANIC_COUNT')
                and worker.obj.word(worker.section,at,4) == 0,
                'worker changes a done-lock panic count read')
    worker.span(0x15d,0x1aa,'''
        xorl %eax %eax
        leal 0x28(%edi) %ecx
        lock
        cmpxchgl %esi (%ecx)
        jne 0x1c0
        movl (%ebx) %eax
        movl (%eax) %eax
        testl $0x7fffffff %eax
        jne 0x1cd
        xorl %esi %esi
        movzbl 0x2c(%edi) %eax
        leal 0x30(%edi) %eax
        movl %eax (%esp)
        calll 0x184
        movl %esi %eax
        movl $0x1 %esi
        testb %al %al
        jne 0x40
        movl (%ebx) %eax
        movl (%eax) %eax
        testl $0x7fffffff %eax
        je 0x40
    ''',{pc:worker.refs[pc] for pc in (0x168,0x183,0x197)})
    worker.import_call(0x183,'7Condvar10notify_one')
    worker.span(0x40,0x50,'''
        xorl %eax %eax
        leal 0x28(%edi) %ecx
        xchgl %eax (%ecx)
        cmpl $0x2 %eax
        je 0x1d8
    ''')
    runner.span(0,12,'''
        subl $0xc %esp
        movl %edx (%esp)
        calll *%ecx
        addl $0xc %esp
        retl
    ''')
    return 0x126,0x132,0x137,0x13e,0x148


def power(worker,runner):
    hi,lo = (worker.refs[pc] for pc in (0x4c,0x54))
    require(len(hi) == len(lo) == 1 and hi[0][0] == 0x4e and lo[0][0] == 0x56
            and (hi[0][1].kind,lo[0][1].kind) == ('R_PPC64_TOC16_HA','R_PPC64_TOC16_LO_DS')
            and hi[0][1].symbol == lo[0][1].symbol == '.toc'
            and hi[0][1].addend == lo[0][1].addend,
            'worker changes the prologue TOC load')
    section,offset = worker.obj.symbols['.toc']
    ((_,panic_count),) = worker.obj.code_relocations(
        section,offset+hi[0][1].addend,offset+hi[0][1].addend+8)
    require(panic_count.kind == 'R_PPC64_ADDR64' and not panic_count.addend
            and panic_count.symbol.endswith('11panic_count18GLOBAL_PANIC_COUNT'),
            'worker uses a different panic count through the TOC')
    worker.span(0,0x98,'''
        mfcr 12
        stw 12 8(1)
        mflr 0
        stdu 1 -256(1)
        std 0 272(1)
        std 18 144(1)
        addi 18 3 56
        crset 8
        std 25 200(1)
        addi 25 3 76
        crclr 9
        std 26 208(1)
        addi 26 3 72
        std 27 216(1)
        addi 27 3 64
        std 28 224(1)
        addi 28 3 48
        std 29 232(1)
        mr 29 3
        addis 3 2 0
        std 19 152(1)
        ld 19 0(3)
        std 16 128(1)
        li 16 1
        std 17 136(1)
        li 17 2
        std 20 160(1)
        addi 20 4 64
        std 21 168(1)
        li 21 0
        std 30 240(1)
        mr 30 4
        std 15 120(1)
        std 22 176(1)
        std 23 184(1)
        std 24 192(1)
        std 4 112(1)
        std 2 40(1)
    ''',{0x4c:hi,0x54:lo})
    worker.span(0x98,0xb0,'''
        lwz 3 64(30)
        cmplwi 3 2
        cmpd 7 3 3
        bf- 30 0xa8
        isync
        bt 2 0x1a0
    ''')
    worker.span(0x1a0,0x1b4,'''
        lbz 15 40(29)
        cmplwi 15 2
        bt 2 0x398
        ld 4 32(29)
        ld 3 24(29)
    ''')
    worker.span(0x1b8,0x1c0,'''
        andi. 3 15 1
        bf 1 0x1c4
    ''')
    worker.span(0x1c4,0x208,'''
        lwsync
        stw 21 64(30)
        sync
        ldarx 3 0 18
        sub 4 3 17
        stdcx. 4 0 18
        bf- 2 0x1d0
        cmpldi 3 4
        lwsync
        bf 0 0x98
        sync
        lbz 3 81(29)
        cmplwi 3 0
        cmpd 7 3 3
        bf- 30 0x200
        isync
        bt 2 0x98
    ''')
    worker.span(0x208,0x268,'''
        lwarx 3 0 27
        cmplwi 3 0
        bf- 2 0x2e0
        stwcx. 16 0 27
        bf- 2 0x208
        lwsync
        ld 3 0(19)
        crclr 10
        clrldi. 3 3 1
        bf 2 0x278
        lbz 3 68(29)
        mr 3 25
        bl 0x238
        nop
        bt 10 0x250
        ld 3 0(19)
        clrldi. 3 3 1
        bf 2 0x28c
        lwsync
        lwarx 3 0 27
        stwcx. 21 0 27
        bf- 2 0x254
        cmplwi 3 2
        bf 2 0x98
    ''',{0x238:worker.refs[0x238]})
    worker.import_call(0x238,'7Condvar10notify_one')
    runner.span(0,0x3c,'''
        mflr 0
        stdu 1 -112(1)
        std 0 128(1)
        ld 5 0(3)
        std 2 40(1)
        mtctr 5
        ld 11 16(3)
        ld 2 8(3)
        mr 3 4
        bctrl
        ld 2 40(1)
        addi 1 1 112
        ld 0 16(1)
        mtlr 0
        blr
    ''')
    return 0x1b4,0x1c0,0x1c4,0x1d4,0x1e0


def check(objdump,path,obj,instruction_ends,target):
    big = obj.order == 'big'
    decode = runpy.run_path(str(HERE/('publication_powerpc.py' if big else 'publication_x86.py')))['decode']
    (worker,) = [name for name in obj.symbols if name.startswith('_RI') and WORKER in name
                 and '4pool14ensure_workers00uE' in name]
    (runner,),(scrub,) = ([name for name in obj.symbols if name.startswith('_RNv') and name.endswith(suffix)]
                          for suffix in ('4pool14run_worker_job','4pool18scrub_worker_stack'))
    body,callback = (Body(objdump,path,obj,decode,instruction_ends,name) for name in (worker,runner))
    projection = power if big else intel
    on_success,on_scrub,release,decrement,threshold = projection(body,callback)
    body.local_call(on_success,runner)
    body.local_call(on_scrub,scrub)
    if big:
        check_descriptor(obj,scrub)
    else:
        require(obj.symbols[scrub] == obj.symbols['.text.'+scrub] and obj.symbols[scrub][1] == 0,
                'worker changes the i686 scrub entry')

    change_decrement = ('addi',['4','3','-1']) if big else ('movl',['$0xffffffff','%eax'])
    change_threshold = ('cmpldi',['3','3']) if big else ('cmpl',['$0x3','%eax'])
    for pc,changed in ((release,('nop',[])),(decrement,change_decrement),(threshold,change_threshold)):
        old = body.code[pc]
        body.code[pc] = changed
        try:
            projection(body,callback)
        except ValueError as error:
            require(f'at {pc:#x}' in str(error), 'worker mutation fails outside the changed edge')
        else:
            raise ValueError(f'worker projection accepts altered instruction at {pc:#x}')
        finally:
            body.code[pc] = old
    print(f'{target}: checked spinning worker admission, normal retirement and final-worker wake selection, '
          'and rejected three mutations',flush=True)
    return worker,runner
