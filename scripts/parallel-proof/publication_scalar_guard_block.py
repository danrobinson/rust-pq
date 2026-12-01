"""Bind caller and worker parking to the scalar Linux futex wait."""

from pathlib import Path
import runpy


HERE = Path(__file__).parent
Worker = runpy.run_path(str(HERE/'publication_scalar_worker_retirement.py'))
Body = Worker['Body']
Join = runpy.run_path(str(HERE/'publication_scalar_builder_join.py'))
require = Join['require']
Object = runpy.run_path(str(HERE/'publication_object.py'))['Object']
instruction_ends = runpy.run_path(str(HERE/'publication_scalar_keccak.py'))['instruction_ends']
WAIT = '7condvar5futexNtB2_7Condvar4wait'
LOCK = '5Mutex14lock_contended'
WAKE = '5Mutex4wake'
PANIC = '11panic_count18GLOBAL_PANIC_COUNT'
SLOW = '11panic_count17is_zero_slow_path'


def check_i686_got(body,pc,suffix,kind,addend=0):
    ((at,ref),) = body.refs[pc]
    require(at == pc+2 and ref.kind == kind and ref.symbol.endswith(suffix) and not ref.addend
            and body.obj.word(body.section,at,4,signed=True) == addend,
            'join changes a GOT relocation')


def check_panic_toc(body):
    ((hi,high),),((lo,low),) = (body.refs[pc] for pc in (0x9c,0xa8))
    require((hi,lo) == (0x9e,0xaa) and high.symbol == low.symbol == '.toc'
            and high.addend == low.addend and (high.kind,low.kind) == ('R_PPC64_TOC16_HA','R_PPC64_TOC16_LO_DS'),
            'join changes the paired panic-count TOC relocation')
    section,base = body.obj.symbols['.toc']
    start = base+high.addend
    ((at,ref),) = body.obj.code_relocations(section,start,start+8)
    require(at == start and ref.kind == 'R_PPC64_ADDR64' and not ref.addend and ref.symbol.endswith(PANIC),
            'join accesses a different panic count through the TOC')


def guard_intel(guard):
    check_i686_got(guard,0x11,'_GLOBAL_OFFSET_TABLE_','R_386_GOTPC',3)
    for pc in (0x6d,0xb2,0xe7):
        check_i686_got(guard,pc,PANIC,'R_386_GOT32')
    guard.import_call(0x9a,WAIT)
    guard.import_call(0xe2,LOCK)
    guard.import_call(0xf6,SLOW)
    guard.import_call(0x112,WAKE)
    guard.import_call(0x119,SLOW)
    # Save the guard’s frame and test the first Acquire observation.
    guard.span(0x0,0x31,'''
        pushl %ebp
        pushl %ebx
        pushl %edi
        pushl %esi
        subl $0x1c %esp
        movl 0x30(%esp) %eax
        calll 0x10
        popl %ebx
        addl $0x3 %ebx
        movl (%eax) %edi
        movl 0x24(%edi) %eax
        cmpl $0x2 %eax
        jae 0x39
        testl %eax %eax
        movb $0x2 0x14(%edi)
        movb $0x0 0x34(%edi)
        jne 0x128
    ''',{0x11:guard.refs[0x11]})
    # Return on the already checked no-panic cleanup path.
    guard.span(0x31,0x39,'''
        addl $0x1c %esp
        popl %esi
        popl %edi
        popl %ebx
        popl %ebp
        retl
    ''')
    # Spin 256 times, then publish parked with a locked exchange before rechecking.
    guard.span(0x39,0x60,'''
        leal 0x28(%edi) %esi
        xorl %ebp %ebp
        jmp 0x4b
        pause
        incl %ebp
        movl 0x24(%edi) %eax
        cmpl $0x2 %eax
        jb 0x21
        cmpl $0x100 %ebp
        jb 0x40
        movb $0x1 %al
        xchgb %al 0x35(%edi)
        movl 0x24(%edi) %eax
        cmpl $0x1 %eax
        jbe 0xca
    ''')
    # Acquire done_lock, checking the no-panic branch.
    guard.span(0x60,0x84,'''
        xorl %eax %eax
        movl $0x1 %ecx
        lock
        cmpxchgl %ecx (%esi)
        jne 0xdf
        movl (%ebx) %eax
        movl (%eax) %eax
        testl $0x7fffffff %eax
        jne 0xf6
        movl $0x0 0x18(%esp)
    ''',{0x6d:guard.refs[0x6d]})
    # Wait with the same condition variable and mutex. Test a fresh counter on each return.
    guard.span(0x84,0xab,'''
        movzbl 0x2c(%edi) %eax
        movl 0x24(%edi) %eax
        cmpl $0x2 %eax
        jb 0xab
        leal 0x30(%edi) %eax
        movl %esi 0x4(%esp)
        movl %eax (%esp)
        calll 0x9b
        movzbl 0x2c(%edi) %eax
        movl 0x24(%edi) %eax
        cmpl $0x1 %eax
        ja 0x90
    ''',{0x9a:guard.refs[0x9a]})
    # Unlock, withdraw the parked byte and make another outer Acquire observation.
    guard.span(0xab,0xdf,'''
        cmpb $0x0 0x18(%esp)
        jne 0xc1
        movl (%ebx) %eax
        movl (%eax) %eax
        testl $0x7fffffff %eax
        jne 0x119
        xorl %eax %eax
        xchgl %eax (%esi)
        cmpl $0x2 %eax
        je 0x10f
        movb $0x0 0x35(%edi)
        movl 0x24(%edi) %eax
        cmpl $0x2 %eax
        jae 0x4b
        jmp 0x21
    ''',{0xb2:guard.refs[0xb2]})
    # The contended acquire and wake return to the matching lock and withdrawal edges.
    guard.span(0xdf,0x128,'''
        movl %esi (%esp)
        calll 0xe3
        movl (%ebx) %eax
        movl (%eax) %eax
        testl $0x7fffffff %eax
        je 0x7c
        calll 0xf7
        xorb $0x1 %al
        movl %eax 0x18(%esp)
        movzbl 0x2c(%edi) %eax
        movl 0x24(%edi) %eax
        cmpl $0x2 %eax
        jae 0x90
        jmp 0xab
        movl %esi (%esp)
        calll 0x113
        jmp 0xca
        calll 0x11a
        testb %al %al
        jne 0xc1
        movb $0x1 0x2c(%edi)
        jmp 0xc1
    ''',{0xe2:guard.refs[0xe2], 0xe7:guard.refs[0xe7], 0xf6:guard.refs[0xf6], 0x112:guard.refs[0x112], 0x119:guard.refs[0x119]})


def guard_power(guard):
    check_panic_toc(guard)
    guard.import_call(0x150,WAIT)
    guard.import_call(0x1a8,WAKE)
    guard.import_call(0x1b4,SLOW)
    guard.import_call(0x1d0,LOCK)
    guard.import_call(0x1e8,SLOW)
    # Save the guard’s frame, read the guard pointer and check the first Acquire.
    guard.span(0x0,0x64,'''
        mfcr 12
        stw 12 8(1)
        mflr 0
        stdu 1 -176(1)
        std 0 192(1)
        std 28 144(1)
        ld 28 0(3)
        std 24 112(1)
        std 25 120(1)
        std 26 128(1)
        std 27 136(1)
        std 29 152(1)
        std 30 160(1)
        ld 3 56(28)
        cmpldi 3 2
        cmpd 7 3 3
        bf- 30 0x44
        isync
        bf 0 0x9c
        li 4 2
        cmpldi 3 0
        stb 4 40(28)
        li 4 0
        lwsync
        stb 4 80(28)
    ''')
    # Return on the already checked no-panic cleanup path.
    guard.span(0x64,0x9c,'''
        bf 2 0x1fc
        ld 30 160(1)
        ld 29 152(1)
        ld 28 144(1)
        ld 27 136(1)
        ld 26 128(1)
        ld 25 120(1)
        ld 24 112(1)
        addi 1 1 176
        ld 0 16(1)
        lwz 12 8(1)
        mtlr 0
        mtocrf 32 12
        blr
    ''')
    # Spin 256 times. Bracket the parked announcement and the recheck with sync.
    guard.span(0x9c,0x104,'''
        addis 3 2 0
        addi 30 28 64
        addi 29 28 76
        ld 25 0(3)
        li 27 0
        li 26 1
        li 24 0
        b 0xd8
        addi 24 24 1
        ld 3 56(28)
        cmpldi 3 2
        cmpd 7 3 3
        bf- 30 0xd0
        isync
        bt 0 0x4c
        cmplwi 24 256
        bt 0 0xbc
        sync
        stb 26 81(28)
        sync
        ld 3 56(28)
        cmpldi 3 1
        cmpd 7 3 3
        bf- 30 0xfc
        isync
        bf 1 0x19c
    ''',{0x9c:guard.refs[0x9c], 0xa8:guard.refs[0xa8]})
    # Acquire done_lock, retrying failed reservations before inspecting panic state.
    guard.span(0x104,0x12c,'''
        lwarx 3 0 30
        cmplwi 3 0
        bf- 2 0x1cc
        stwcx. 26 0 30
        bf- 2 0x104
        lwsync
        ld 3 0(25)
        crclr 8
        clrldi. 3 3 1
        bf 2 0x1e8
    ''')
    # Test the counter before each wait and after each return from that wait.
    guard.span(0x12c,0x174,'''
        lbz 3 68(28)
        ld 3 56(28)
        cmpldi 3 2
        cmpd 7 3 3
        bf- 30 0x140
        isync
        bt 0 0x174
        mr 3 29
        mr 4 30
        bl 0x150
        nop
        lbz 3 68(28)
        ld 3 56(28)
        cmpldi 3 1
        cmpd 7 3 3
        bf- 30 0x16c
        isync
        bt 1 0x148
    ''',{0x150:guard.refs[0x150]})
    # Release done_lock before withdrawing the parked announcement.
    guard.span(0x174,0x1a4,'''
        bt 8 0x184
        ld 3 0(25)
        clrldi. 3 3 1
        bf 2 0x1b4
        lwsync
        lwarx 3 0 30
        stwcx. 27 0 30
        bf- 2 0x188
        cmplwi 3 2
        bt 2 0x1a4
        stb 27 81(28)
        b 0xc0
    ''')
    # The mutex helpers use the same lock address and rejoin the corresponding paths.
    guard.span(0x1a4,0x1fc,'''
        mr 3 30
        bl 0x1a8
        nop
        b 0x19c
        bl 0x1b4
        nop
        andi. 3 3 1
        bt 1 0x184
        stb 26 68(28)
        b 0x184
        mr 3 30
        bl 0x1d0
        nop
        ld 3 0(25)
        crclr 8
        clrldi. 3 3 1
        bt 2 0x12c
        bl 0x1e8
        nop
        andi. 3 3 1
        crmove 8 2
        b 0x12c
    ''',{0x1a8:guard.refs[0x1a8], 0x1b4:guard.refs[0x1b4], 0x1d0:guard.refs[0x1d0], 0x1e8:guard.refs[0x1e8]})


def wait_intel(wait):
    check_i686_got(wait,0x17,'_GLOBAL_OFFSET_TABLE_','R_386_GOTPC',3)
    wait.import_call(0x59,'syscall')
    wait.import_call(0x65,'__errno_location')
    wait.import_call(0x94,'syscall')
    wait.import_call(0xa2,LOCK)
    # Snapshot the condition variable sequence before releasing the mutex.
    wait.span(0x0,0x26,'''
        pushl %ebp
        movl %esp %ebp
        pushl %ebx
        pushl %edi
        pushl %esi
        subl $0xc %esp
        movl 0x8(%ebp) %edi
        movl 0xc(%ebp) %ecx
        xorl %eax %eax
        calll 0x16
        popl %ebx
        addl $0x3 %ebx
        movl (%edi) %esi
        xchgl %eax (%ecx)
        cmpl $0x2 %eax
        je 0x87
    ''',{0x17:wait.refs[0x17]})
    # Sleep with the snapshot only while it matches, retrying EINTR.
    wait.span(0x26,0x6f,'''
        movl $0x0 -0x18(%ebp)
        nopl (%eax)
        movl (%edi) %eax
        cmpl %esi %eax
        jne 0x6f
        cmpb $0x0 -0x18(%ebp)
        movl $0x0 %eax
        leal -0x14(%ebp) %ecx
        cmovnel %ecx %eax
        subl $0x4 %esp
        pushl $-0x1
        pushl $0x0
        pushl %eax
        pushl %esi
        pushl $0x89
        pushl %edi
        pushl $0xf0
        calll 0x5a
        addl $0x20 %esp
        testl %eax %eax
        jns 0x6f
        calll 0x66
        cmpl $0x4 (%eax)
        je 0x30
    ''',{0x59:wait.refs[0x59], 0x65:wait.refs[0x65]})
    # Reacquire the same mutex before restoring the caller frame.
    wait.span(0x6f,0x87,'''
        movl 0xc(%ebp) %edx
        movl $0x1 %ecx
        xorl %eax %eax
        lock
        cmpxchgl %ecx (%edx)
        jne 0x9e
        addl $0xc %esp
        popl %esi
        popl %edi
        popl %ebx
        popl %ebp
        retl
    ''')
    # Wake a mutex waiter on release or use contended reacquisition.
    wait.span(0x87,0xac,'''
        pushl $0x1
        pushl $0x81
        pushl %ecx
        pushl $0xf0
        calll 0x95
        addl $0x10 %esp
        jmp 0x26
        subl $0xc %esp
        pushl %edx
        calll 0xa3
        addl $0x10 %esp
        jmp 0x7f
    ''',{0x94:wait.refs[0x94], 0xa2:wait.refs[0xa2]})


def wait_power(wait):
    wait.import_call(0x9c,'syscall')
    wait.import_call(0xac,'__errno_location')
    wait.import_call(0x114,'syscall')
    wait.import_call(0x124,LOCK)
    # Snapshot the sequence before the release exchange. A failed reservation retries.
    wait.span(0x0,0x50,'''
        mflr 0
        std 31 -8(1)
        stdu 1 -192(1)
        std 0 208(1)
        mr 31 1
        std 26 144(31)
        std 27 152(31)
        std 28 160(31)
        std 29 168(31)
        mr 29 3
        li 3 0
        std 30 176(31)
        mr 30 4
        lwz 28 0(29)
        lwsync
        lwarx 4 0 30
        stwcx. 3 0 30
        bf- 2 0x3c
        cmplwi 4 2
        bt 2 0x104
    ''')
    # Sleep with the snapshot only while it matches, retrying EINTR.
    wait.span(0x50,0xc0,'''
        li 4 -1
        li 3 0
        std 3 120(31)
        addi 26 31 128
        rldic 27 4 0 32
        lwz 3 0(29)
        cmplw 3 28
        bf 2 0xc0
        ld 3 120(31)
        mr 7 26
        andi. 3 3 1
        bt 1 0x84
        li 7 0
        li 3 221
        mr 4 29
        li 5 137
        mr 6 28
        li 8 0
        mr 9 27
        bl 0x9c
        nop
        cmpdi 3 0
        bf 0 0xc0
        bl 0xac
        nop
        lwz 3 0(3)
        cmplwi 3 4
        bt 2 0x64
    ''',{0x9c:wait.refs[0x9c], 0xac:wait.refs[0xac]})
    # Reacquire the mutex before restoring the caller frame.
    wait.span(0xc0,0x104,'''
        li 3 1
        lwarx 4 0 30
        cmplwi 4 0
        bf- 2 0x120
        stwcx. 3 0 30
        bf- 2 0xc4
        lwsync
        ld 30 176(31)
        ld 29 168(31)
        ld 28 160(31)
        ld 27 152(31)
        ld 26 144(31)
        addi 1 1 192
        ld 0 16(1)
        mtlr 0
        ld 31 -8(1)
        blr
    ''')
    # Wake a waiter on mutex release or use contended reacquisition.
    wait.span(0x104,0x130,'''
        li 3 221
        mr 4 30
        li 5 129
        li 6 1
        bl 0x114
        nop
        b 0x50
        mr 3 30
        bl 0x124
        nop
        b 0xdc
    ''',{0x114:wait.refs[0x114], 0x124:wait.refs[0x124]})


def parked_intel(worker):
    for pc in (0x99,0xe7):
        check_i686_got(worker,pc,PANIC,'R_386_GOT32')
    worker.import_call(0xd9,WAIT)
    worker.import_call(0x1ee,LOCK)
    worker.import_call(0x1f8,SLOW)
    worker.import_call(0x20e,WAKE)
    worker.import_call(0x218,SLOW)
    # Spin before the idle-to-parked RMW. A pending value bypasses parking.
    worker.span(0x5c,0x8a,'''
        xorl %ecx %ecx
        jmp 0x6f
        pause
        incl %ecx
        movl 0x40(%ebp) %eax
        cmpl $0x2 %eax
        je 0x110
        cmpl $0x400 %ecx
        jb 0x60
        xorl %eax %eax
        lock
        cmpxchgl %esi 0x40(%ebp)
        je 0x8a
        cmpl $0x2 %eax
        jne 0x63
        jmp 0x110
    ''')
    # Take the park mutex, then check whether the worker was already panicking.
    worker.span(0x8a,0xc0,'''
        xorl %eax %eax
        leal 0x18(%edi) %ecx
        lock
        cmpxchgl %esi (%ecx)
        jne 0x1e8
        movl (%ebx) %eax
        movl (%eax) %eax
        testl $0x7fffffff %eax
        jne 0x1f8
        movl $0x0 0x14(%esp)
        nopw %cs:(%eax,%eax)
        nop
    ''',{0x99:worker.refs[0x99]})
    # Recheck the same slot under the lock. Each wait returns to the recheck.
    worker.span(0xc0,0xe0,'''
        movzbl 0x1c(%edi) %eax
        movl 0x40(%ebp) %eax
        cmpl $0x1 %eax
        jne 0xe0
        leal 0x18(%edi) %eax
        leal 0x20(%edi) %ecx
        movl %eax 0x4(%esp)
        movl %ecx (%esp)
        calll 0xda
        jmp 0xc0
    ''',{0xd9:worker.refs[0xd9]})
    # Release the park mutex after leaving the parked state.
    worker.span(0xe0,0x110,'''
        cmpb $0x0 0x14(%esp)
        jne 0xfa
        movl (%ebx) %eax
        movl (%eax) %eax
        testl $0x7fffffff %eax
        jne 0x218
        xorl %eax %eax
        leal 0x18(%edi) %ecx
        xchgl %eax (%ecx)
        cmpl $0x2 %eax
        je 0x208
        nopw (%eax,%eax)
    ''',{0xe7:worker.refs[0xe7]})
    # Follow the slow checks and mutex helper calls to the matching continuations.
    worker.span(0x1e8,0x22e,'''
        leal 0x18(%edi) %eax
        movl %eax (%esp)
        calll 0x1ef
        jmp 0x99
        calll 0x1f9
        xorb $0x1 %al
        movl %eax 0x14(%esp)
        jmp 0xc0
        leal 0x18(%edi) %eax
        movl %eax (%esp)
        calll 0x20f
        jmp 0x110
        calll 0x219
        testb %al %al
        jne 0xfa
        movb $0x1 0x1c(%edi)
        jmp 0xfa
    ''',{0x1ee:worker.refs[0x1ee], 0x1f8:worker.refs[0x1f8], 0x20e:worker.refs[0x20e], 0x218:worker.refs[0x218]})


def parked_power(worker):
    worker.import_call(0x16c,WAIT)
    worker.import_call(0x2a4,SLOW)
    worker.import_call(0x2bc,WAKE)
    worker.import_call(0x2c8,SLOW)
    worker.import_call(0x2f4,LOCK)
    # Spin before the idle-to-parked RMW. A pending value bypasses parking.
    worker.span(0xb0,0x120,'''
        li 3 0
        b 0xd4
        addi 3 3 1
        lwz 4 64(30)
        cmplwi 4 2
        cmpd 7 4 4
        bf- 30 0xcc
        isync
        bt 2 0x1a0
        cmplwi 3 1024
        bt 0 0xb8
        lwarx 4 0 20
        cmplwi 4 0
        bf- 2 0x100
        lwsync
        stwcx. 16 0 20
        bt+ 2 0x10c
        lwarx 4 0 20
        cmplwi 4 0
        bt+ 2 0xec
        lwsync
        bf 9 0x114
        b 0x120
        lwsync
        bt 8 0x120
        cmplwi 4 2
        bf 2 0xbc
        b 0x1a0
    ''')
    # Take the park mutex, then check whether the worker was already panicking.
    worker.span(0x120,0x148,'''
        lwarx 3 0 28
        cmplwi 3 0
        bf- 2 0x2f0
        stwcx. 16 0 28
        bf- 2 0x120
        lwsync
        ld 3 0(19)
        crclr 10
        clrldi. 3 3 1
        bf 2 0x2a4
    ''')
    # Recheck the same slot under the lock. Each wait returns to the recheck.
    worker.span(0x148,0x178,'''
        lbz 3 52(29)
        lwz 3 64(30)
        cmplwi 3 1
        cmpd 7 3 3
        bf- 30 0x15c
        isync
        bf 2 0x178
        mr 3 26
        mr 4 28
        bl 0x16c
        nop
        b 0x148
    ''',{0x16c:worker.refs[0x16c]})
    # Release the park mutex after leaving the parked state.
    worker.span(0x178,0x1a0,'''
        bt 10 0x188
        ld 3 0(19)
        clrldi. 3 3 1
        bf 2 0x2c8
        lwsync
        lwarx 3 0 28
        stwcx. 21 0 28
        bf- 2 0x18c
        cmplwi 3 2
        bt 2 0x2b8
    ''')
    # Follow the slow checks and mutex helper calls to the matching continuations.
    worker.span(0x2a4,0x2e0,'''
        bl 0x2a4
        nop
        andi. 3 3 1
        crnot 10 1
        b 0x148
        mr 3 28
        bl 0x2bc
        nop
        b 0x1a0
        bl 0x2c8
        nop
        andi. 3 3 1
        bt 1 0x188
        stb 16 52(29)
        b 0x188
    ''',{0x2a4:worker.refs[0x2a4], 0x2bc:worker.refs[0x2bc], 0x2c8:worker.refs[0x2c8]})
    # Contended acquisition returns immediately before the panic count and slot checks.
    worker.span(0x2f0,0x300,'''
        mr 3 28
        bl 0x2f4
        nop
        b 0x138
    ''',{0x2f4:worker.refs[0x2f4]})


def reject(body,check,pc,change):
    old = body.code[pc]
    body.code[pc] = change
    try:
        check(body)
    except ValueError as error:
        require(f'at {pc:#x}' in str(error), 'blocking join mutation fails outside its changed instruction')
    else:
        raise ValueError(f'blocking join accepts altered instruction at {pc:#x}')
    finally:
        body.code[pc] = old


def check_target(objdump,readobj,target,signer,stdlib):
    caller,library = (Object(readobj,path,target) for path in (signer,stdlib))
    big = caller.order == 'big'
    decode = Join['POWER' if big else 'INTEL']['decode']
    guard = Body(objdump,signer,caller,decode,instruction_ends,Join['name_of'](caller))
    wait_pc = 0x150 if big else 0x9a
    ((_,called),) = guard.refs[wait_pc]
    wait = Body(objdump,stdlib,library,decode,instruction_ends,called.symbol)
    (worker_name,) = [name for name in caller.symbols if name.startswith('_RI') and Worker['WORKER'] in name
                      and '4pool14ensure_workers00uE' in name]
    worker = Body(objdump,signer,caller,decode,instruction_ends,worker_name)
    park_pc = 0x16c if big else 0xd9
    ((_,park_call),) = worker.refs[park_pc]
    require(park_call.symbol == called.symbol, 'caller and worker invoke different wait wrappers')
    guard_check,wait_check,park_check = (
        (guard_power,wait_power,parked_power) if big else (guard_intel,wait_intel,parked_intel))
    guard_check(guard)
    wait_check(wait)
    park_check(worker)
    for pc,change in (
            (0xe8,('nop',[])) if big else (0x55,('movb',['%al','0x35(%edi)'])),
            (0x170,('bt',['2','0x148'])) if big else (0xa9,('jmp',['0xab']))):
        reject(guard,guard_check,pc,change)
    pc,change = (0x90,('li',['6','0'])) if big else (0x4d,('pushl',['$0x0']))
    reject(wait,wait_check,pc,change)
    pc,change = (0x168,('mr',['4','30'])) if big else (0xcc,('leal',['0x28(%edi)','%eax']))
    reject(worker,park_check,pc,change)
    print(f'{target}: checked blocking PoolGuard, parked worker and futex wait correspondence, '
          'and rejected four mutations',flush=True)
