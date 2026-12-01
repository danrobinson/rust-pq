"""Bind scalar worker catches and guard cleanup to ELF unwind metadata."""

from hashlib import sha256
from pathlib import Path
import runpy


HERE = Path(__file__).parent
Worker = runpy.run_path(str(HERE/'publication_scalar_worker_retirement.py'))
Join = runpy.run_path(str(HERE/'publication_scalar_builder_join.py'))
require = Worker['require']
CLEANUP = '12catch_unwind7cleanup'
ABORT = '9panicking19panic_cannot_unwind'
DEALLOC = '7___rustc14___rust_dealloc'
SLOW = '11panic_count17is_zero_slow_path'
PANIC = '11panic_count18GLOBAL_PANIC_COUNT'
MUTEX_GUARD = '5mutex10MutexGuarduEE'


def data(obj,section,at,size):
    info = obj.sections[section]
    require(0 <= at <= at+size <= info.size, f'unwind reads outside {info.name}')
    return obj.raw[info.offset+at:info.offset+at+size]


def leb(raw,at,stop,*,signed=False):
    value = 0
    for shift in range(0,70,7):
        require(at < stop, 'truncated unwind LEB128')
        byte = raw[at]
        at += 1
        value |= (byte & 127) << shift
        if byte < 128:
            return value-(1<<(shift+7)) if signed and byte&64 else value,at
    raise ValueError('overlong unwind LEB128')


def call_sites(body,raw,*,has_catches):
    # LPStart omitted (the FDE's text base), indirect PC-relative type
    # entries, and ULEB128 call-site offsets.
    require(raw[:2] == (b'\xff\x94' if body.power else b'\xff\x9b'), 'unexpected LSDA header')
    length,at = leb(raw,2,len(raw))
    types = at+length
    require(types <= len(raw) and raw[at] == 1, 'unexpected LSDA type or call-site encoding')
    size,at = leb(raw,at+1,types)
    stop = at+size
    limit = types-body.obj.pointer if has_catches else types
    require(stop <= limit and not any(raw[limit:]),
            'unexpected LSDA type pointer or padding')
    rows = []
    last = 0
    while at < stop:
        start,at = leb(raw,at,stop)
        length,at = leb(raw,at,stop)
        pad_at = at
        pad,at = leb(raw,at,stop)
        action,at = leb(raw,at,stop)
        end = start+length
        require(last <= start < end <= body.obj.sections[body.section].size and start in body.code
                and (not pad or pad in body.code), 'invalid or overlapping LSDA call-site interval')
        last = end
        rows.append((start,end,pad,action,pad_at))
    # The emitted negative filter has an empty allowed-type list. Catch-all
    # uses the null type entry and then the cleanup record on this compiler.
    def action_record(index):
        pos = stop+index-1
        tag,after_tag = leb(raw,pos,limit,signed=True)
        offset,_ = leb(raw,after_tag,limit,signed=True)
        return tag,after_tag+offset-stop+1 if offset else 0
    actions = {index:action_record(index) for index in {row[3] for row in rows} if index}
    require(actions == ({1:(-1,0),5:(1,3)} if has_catches else {1:(-1,0)})
            and raw[types:types+1] == b'\x00' and (not has_catches or action_record(3) == (0,0)),
            'unexpected LSDA cleanup or catch action')
    return rows


def route(body,expected,rows):
    for call,pad,action in expected:
        (matched,) = [row for row in rows if row[0] <= call < row[1]]
        require(matched[1] >= body.ends[call] and matched[2:4] == (pad,action),
                f'unwind routing changed for call at {call:#x}')
    return next(row[4] for row in rows if row[0] <= expected[0][0] < row[1])


CFI = {
    False: {
        'plain': '00000000017a5200017c08011b0c040488010000',
        'catch': '00000000017a504c5200017c08079b000000001b1b0c040488010000',
        'runner': '00430e10480e0400',
        'worker': '0400000000410e08410e0c410e10410e14430e4086058704830385024d0e44410e400000',
        'guard': '0400000000410e08410e0c410e10410e14430e308605870483038502490e34410e30630e14410e10410e0c410e08410e04410e30',
    },
    True: {
        'plain': '00000000017a5200047841011b0c0100',
        'catch': '00000000017a504c52000478410b940000000000000000141b0c0100',
        'runner': '00430e7011417e00',
        'worker': '080000000000000000450e800211417e8f119010910f920e930d940c950b960a9709980899079a069b059c049d039e0211467f00',
        'guard': '080000000000000000450eb00111417e980899079a069b059c049d039e0211467f000000',
    },
}
# The CIE identifier is zero on both targets. Frame rules were inspected
# against the callback call and the landing-pad live stack/registers.


def frame(body,role,*,rules_digest=None):
    obj = body.obj
    number,_ = obj.symbols['.eh_frame']
    text = '.text.'+body.name
    table = '.gcc_except_table.'+body.name
    has_lsda = role not in ('runner','cell')
    (loc,) = [at for at,refs in obj.relocations[number].items()
              if any(ref.symbol == text for ref in refs)]
    fde = loc-8
    cie = fde+4-obj.word(number,fde+4,4)
    ends = {pos:pos+4+obj.word(number,pos,4) for pos in (cie,fde)}
    saved = CFI[body.power]
    code_rel = 'R_PPC64_REL32' if body.power else 'R_386_PC32'
    relative = 'R_PPC64_REL64' if body.power else 'R_386_PC32'
    def relocations(at):
        return [(site-at,ref.kind,ref.symbol,ref.addend)
                for site,ref in obj.code_relocations(number,at,ends[at])]
    rules = data(obj,number,loc+8,ends[fde]-loc-8)
    checked_rules = (rules == bytes.fromhex(saved[role]) if rules_digest is None else
                     sha256(rules).hexdigest() == rules_digest)
    require(cie < fde and ends[cie] <= fde and obj.word(number,loc,4) == 0
            and obj.word(number,loc+4,4) == obj.sections[body.section].size
            and checked_rules
            and relocations(fde) == [(8,code_rel,text,0)]+([(17,relative,table,0)] if has_lsda else []),
            'FDE changes the code extent, exception table or frame rules')
    personality = 'DW.ref.rust_eh_personality'
    require(data(obj,number,cie+4,ends[cie]-cie-4) == bytes.fromhex(saved['catch' if has_lsda else 'plain'])
            and relocations(cie) == ([(19,relative,personality,0)] if has_lsda else []),
            'CIE changes the ABI or personality')
    if has_lsda:
        section,at = obj.symbols[personality]
        ((site,ref),) = obj.code_relocations(section,at,at+obj.pointer)
        require(site == at and obj.word(section,at,obj.pointer) == 0 and ref.symbol == 'rust_eh_personality'
                and not ref.addend and ref.kind == ('R_PPC64_ADDR64' if body.power else 'R_386_32'),
                'unwind uses a different Rust personality pointer')
        section,at = obj.symbols[table]
        require(at == 0 and not obj.relocations[section], 'unexpected relocation in checked LSDA')
        return data(obj,section,0,obj.sections[section].size)


def match_panic_data(body):
    obj,section = body.obj,body.section
    message = b'SLH-DSA worker panicked'
    if body.power:
        ((at,hi),),((lo_at,lo),) = (body.refs[pc] for pc in (0x1fc,0x200))
        require((at,lo_at) == (0x1fe,0x202) and hi.symbol == lo.symbol == '.toc'
                and hi.addend == lo.addend and (hi.kind,lo.kind) == ('R_PPC64_TOC16_HA','R_PPC64_TOC16_LO_DS'),
                'panic exit changes panic-count TOC operands')
        toc,base = obj.symbols[hi.symbol]
        start = base+hi.addend
        ((site,ref),) = obj.code_relocations(toc,start,start+8)
        require(site == start and ref.kind == 'R_PPC64_ADDR64' and not ref.addend and ref.symbol.endswith(PANIC),
                'panic exit reads a different count')
        ((at,hi),),((lo_at,lo),) = (body.refs[pc] for pc in (0x220,0x224))
        require((at,lo_at) == (0x222,0x226) and hi.symbol == lo.symbol and hi.addend == lo.addend
                and (hi.kind,lo.kind) == ('R_PPC64_TOC16_HA','R_PPC64_TOC16_LO'),
                'panic exit changes message TOC operands')
        storage,pos = obj.symbols[hi.symbol]
        pos += hi.addend
        require(data(obj,storage,pos+1272,len(message)) == message
                and (pos+7032)%obj.pointer == 0 and pos+7032+obj.pointer <= obj.sections[storage].size,
                'panic exit selects different message or invalid metadata storage')
    else:
        ((at,ref),) = body.refs[0x128]
        require(at == 0x12a and ref.kind == 'R_386_GOT32' and not ref.addend and ref.symbol.endswith(PANIC)
                and obj.word(section,at,4) == 0, 'panic exit reads a different count')
        ((at,source),),((msg_at,msg),) = (body.refs[pc] for pc in (0x144,0x14a))
        require((at,msg_at) == (0x146,0x14c) and not source.addend and not msg.addend
                and source.kind == msg.kind == 'R_386_GOTOFF' and source.symbol.startswith('.data.rel.ro.'),
                'panic exit changes message or metadata relocations')
        storage,pos = obj.symbols[msg.symbol]
        require(data(obj,storage,pos+obj.word(section,msg_at,4,signed=True),len(message)) == message,
                'panic exit selects different message')
    (guard_drop,) = [name for name in obj.symbols if name.startswith('_RI') and MUTEX_GUARD in name]
    body.local_call(0x250 if body.power else 0x16d,guard_drop)


def worker_intel(body):
    # Report the sticky bit before invoking the payload destructor.
    body.import_call(0x231,CLEANUP)
    body.import_call(0x273,DEALLOC)
    body.import_call(0x2a0,DEALLOC)
    body.import_call(0x2a8,CLEANUP)
    body.import_call(0x2d9,ABORT)
    body.import_call(0x2de,ABORT)
    body.span(0x22e,0x243,'''
        movl %eax (%esp)
        calll 0x232
        movl %eax 0x1c(%esp)
        lock
        orl $0x1 0x24(%edi)
        movl %edx 0x18(%esp)
    ''',{0x231:body.refs[0x231]})
    body.span(0x243,0x27d,'''
        movl (%edx) %eax
        testl %eax %eax
        je 0x252
        movl 0x1c(%esp) %ecx
        movl %ecx (%esp)
        calll *%eax
        movl 0x18(%esp) %ecx
        movl 0x4(%ecx) %eax
        testl %eax %eax
        je 0x12b
        movl 0x8(%ecx) %ecx
        movl %eax 0x4(%esp)
        movl 0x1c(%esp) %eax
        movl %ecx 0x8(%esp)
        movl %eax (%esp)
        calll 0x274
        jmp 0x12b
    ''',{0x273:body.refs[0x273]})
    body.span(0x27d,0x2b7,'''
        movl %eax %esi
        movl 0x18(%esp) %eax
        movl 0x4(%eax) %eax
        testl %eax %eax
        je 0x2a5
        movl 0x18(%esp) %ecx
        movl 0x8(%ecx) %ecx
        movl %eax 0x4(%esp)
        movl 0x1c(%esp) %eax
        movl %ecx 0x8(%esp)
        movl %eax (%esp)
        calll 0x2a1
        movl %esi (%esp)
        calll 0x2a9
        movl $0x1 %esi
        jmp 0x12b
    ''',{0x2a0:body.refs[0x2a0], 0x2a8:body.refs[0x2a8]})
    body.span(0x2d9,0x2e3,'''
        calll 0x2da
        calll 0x2df
    ''',{0x2d9:body.refs[0x2d9], 0x2de:body.refs[0x2de]})


def worker_power(body):
    # Report the sticky bit before invoking the payload destructor.
    body.import_call(0x300,CLEANUP)
    body.import_call(0x35c,DEALLOC)
    body.import_call(0x380,DEALLOC)
    body.import_call(0x38c,CLEANUP)
    body.import_call(0x3b8,ABORT)
    body.import_call(0x3c0,ABORT)
    body.span(0x300,0x320,'''
        bl 0x300
        nop
        mr 24 3
        mr 23 4
        ldarx 3 0 18
        ori 3 3 1
        stdcx. 3 0 18
        bf- 2 0x310
    ''',{0x300:body.refs[0x300]})
    body.span(0x320,0x368,'''
        ld 3 0(23)
        cmpldi 3 0
        bt 2 0x348
        ld 4 0(3)
        ld 11 16(3)
        mtctr 4
        ld 2 8(3)
        mr 3 24
        bctrl
        ld 2 40(1)
        ld 4 8(23)
        cmpldi 4 0
        bt 2 0x1b8
        ld 5 16(23)
        mr 3 24
        bl 0x35c
        nop
        b 0x1b8
    ''',{0x35c:body.refs[0x35c]})
    body.span(0x368,0x398,'''
        ld 4 8(23)
        mr 22 3
        cmpldi 4 0
        bt 2 0x388
        ld 5 16(23)
        mr 3 24
        bl 0x380
        nop
        mr 3 22
        bl 0x38c
        nop
        b 0x1b8
    ''',{0x380:body.refs[0x380], 0x38c:body.refs[0x38c]})
    body.span(0x3b8,0x3c8,'''
        bl 0x3b8
        nop
        bl 0x3c0
        nop
    ''',{0x3b8:body.refs[0x3b8], 0x3c0:body.refs[0x3c0]})


def guard_intel(body):
    match_panic_data(body)
    body.import_call(0x137,SLOW)
    body.import_call(0x15f,'9panicking9panic_fmt')
    body.import_call(0x175,'_Unwind_Resume')
    body.import_call(0x17a,'9panicking16panic_in_cleanup')
    body.span(0x21,0x31,'''
        testl %eax %eax
        movb $0x2 0x14(%edi)
        movb $0x0 0x34(%edi)
        jne 0x128
    ''')
    body.span(0x128,0x164,'''
        movl (%ebx) %eax
        movl (%eax) %eax
        testl $0x7fffffff %eax
        je 0x144
        calll 0x138
        testb %al %al
        je 0x31
        leal (%ebx) %eax
        leal (%ebx) %ecx
        movl $0x2f 0x4(%esp)
        movl %eax 0x8(%esp)
        movl %ecx (%esp)
        calll 0x160
    ''',{0x128:body.refs[0x128], 0x137:body.refs[0x137], 0x144:body.refs[0x144], 0x14a:body.refs[0x14a], 0x15f:body.refs[0x15f]})
    body.span(0x164,0x17f,'''
        movl %eax %edi
        movzbl 0x18(%esp) %edx
        movl %esi %ecx
        calll 0x16e
        movl %edi (%esp)
        calll 0x176
        calll 0x17b
    ''',{0x16d:body.refs[0x16d], 0x175:body.refs[0x175], 0x17a:body.refs[0x17a]})


def guard_power(body):
    match_panic_data(body)
    body.import_call(0x210,SLOW)
    body.import_call(0x234,'9panicking9panic_fmt')
    body.import_call(0x258,'_Unwind_Resume')
    body.import_call(0x260,'9panicking16panic_in_cleanup')
    body.span(0x4c,0x68,'''
        li 4 2
        cmpldi 3 0
        stb 4 40(28)
        li 4 0
        lwsync
        stb 4 80(28)
        bf 2 0x1fc
    ''')
    body.span(0x1fc,0x23c,'''
        addis 3 2 0
        ld 3 0(3)
        ld 3 0(3)
        clrldi. 3 3 1
        bt- 2 0x220
        bl 0x210
        nop
        cmpldi 3 0
        bt 2 0x68
        addis 3 2 0
        addi 4 3 0
        addi 3 4 1272
        addi 5 4 7032
        li 4 47
        bl 0x234
        nop
    ''',{0x1fc:body.refs[0x1fc], 0x200:body.refs[0x200], 0x210:body.refs[0x210], 0x220:body.refs[0x220], 0x224:body.refs[0x224], 0x234:body.refs[0x234]})
    body.span(0x23c,0x268,'''
        mr 29 3
        li 4 1
        bt 8 0x24c
        li 4 0
        mr 3 30
        bl 0x250
        mr 3 29
        bl 0x258
        nop
        bl 0x260
        nop
    ''',{0x250:body.refs[0x250], 0x258:body.refs[0x258], 0x260:body.refs[0x260]})


def check(objdump,path,obj,instruction_ends,target):
    big = obj.order == 'big'
    decode = Join['POWER' if big else 'INTEL']['decode']
    (worker,) = [name for name in obj.symbols if name.startswith('_RI') and Worker['WORKER'] in name
                 and '4pool14ensure_workers00uE' in name]
    (runner,) = [name for name in obj.symbols if name.startswith('_RNv') and name.endswith('4pool14run_worker_job')]
    names = ((worker,'worker'),(runner,'runner'),(Join['name_of'](obj),'guard'))
    worker_body,runner_body,guard_body = (Worker['Body'](objdump,path,obj,decode,instruction_ends,name) for name,_ in names)
    worker_check,guard_check = (worker_power,guard_power) if big else (worker_intel,guard_intel)
    worker_check(worker_body)
    guard_check(guard_body)
    worker_routes = ([(0x1b4,0x300,5),(0x340,0x368,5),(0x300,0x3c0,1),(0x38c,0x3b8,1)] if big else
                     [(0x126,0x22e,5),(0x250,0x27d,5),(0x231,0x2de,1),(0x2a8,0x2d9,1)])
    guard_routes = ([(0x150,0x23c,0),(0x234,0,0),(0x250,0x260,1)] if big else
                    [(0x9a,0x164,0),(0x15f,0,0),(0x16d,0x17a,1)])
    frame(runner_body,'runner')
    for body,role,expected in ((worker_body,'worker',worker_routes),(guard_body,'guard',guard_routes)):
        raw = frame(body,role)
        catches = role == 'worker'
        pad = route(body,expected,call_sites(body,raw,has_catches=catches))
        try:
            modified = raw[:pad]+bytes([raw[pad]^4])+raw[pad+1:]
            route(body,expected,call_sites(body,modified,has_catches=catches))
        except ValueError as error:
            require('unwind routing changed' in str(error) or 'invalid or overlapping LSDA' in str(error),
                    'unwind mutation fails outside its changed landing pad')
        else:
            raise ValueError('unwind accepts a changed landing pad')
    print(f'{target}: checked worker catches, guard panic/cleanup and their ELF unwind metadata, '
          'and rejected two changed landing pads',flush=True)
