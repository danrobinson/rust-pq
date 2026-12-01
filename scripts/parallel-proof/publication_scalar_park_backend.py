"""Bind scalar pool notifications to the pinned Linux futex wrappers."""

from pathlib import Path
import re
import runpy


HERE = Path(__file__).parent
Object = runpy.run_path(str(HERE/'publication_object.py'))['Object']
check_descriptor = runpy.run_path(str(HERE/'publication_scalar_digest.py'))['check_descriptor']
require = runpy.run_path(str(HERE/'publication_scalar_xmss.py'))['require']
WORKER = runpy.run_path(str(HERE/'publication_scalar_worker_retirement.py'))['WORKER']

I686_NOTIFY = bytes.fromhex(
    '55 89e5 53 50 8b4508 e800000000 5b 81c303000000 '  # frame, pointer argument, PIC base
    'f0 ff00 '                                         # locked increment at that pointer
    '68ffffff7f 6881000000 50 68f0000000 e8fcffffff '   # syscall(240, pointer, 129, INT_MAX)
    '83c414 5b 5d c3'                                  # drop arguments, restore frame, return
)
POWER_NOTIFY = bytes.fromhex(
    '7c0802a6 fbe1fff8 f821ff81 f8010090 7c3f0b78 '     # save LR, use an aligned 128-byte frame
    '7c641b78 7c602028 38630001 7c60212d 40c2fff4 '     # move pointer and retry its 32-bit increment
    '3c607fff 38a00081 6066ffff 386000dd 48000001 '     # syscall(221, pointer, 129, INT_MAX)
    '60000000 38210080 e8010010 7c0803a6 ebe1fff8 4e800020 '
    '00000000 00000000 00000000'                        # ELFv1 post-call slot, return, zero traceback area
)
I686_NOTIFY_ONE = I686_NOTIFY[:23]+bytes.fromhex('6a01')+I686_NOTIFY[28:]
POWER_NOTIFY_ONE = POWER_NOTIFY[:40]+bytes.fromhex('386000dd 38a00081 38c00001')+POWER_NOTIFY[56:]


def check_target(readobj,target,signer,stdlib,llvm):
    power = target.startswith('powerpc64-')
    caller = Object(readobj,signer,target)
    library = Object(readobj,stdlib,target)
    sections = [section for section,info in caller.sections.items()
                if info.name.startswith('.text.') and '5cache9shake_ops15build_xmss_treeKj' in info.name]
    require(len(sections) == 3, 'park notification expects three scalar SHAKE builders')
    names = set()
    for section in sections:
        (ref,) = [ref for entries in caller.relocations[section].values() for ref in entries
                  if '4sync6poison7condvar' in ref.symbol and ref.symbol.endswith('7Condvar10notify_all')]
        require(ref.kind == ('R_PPC64_REL24' if power else 'R_386_PLT32') and not ref.addend,
                'park notification uses a different caller relocation')
        names.add(ref.symbol)
    (name,) = names
    ir = llvm.read_text()
    check_wrapper(library,ir,name,power,wake_one=False)
    (worker,) = [section for section,info in caller.sections.items()
                 if info.name.startswith('.text.') and WORKER in info.name
                 and '4pool14ensure_workers00uE' in info.name]
    (ref,) = [ref for entries in caller.relocations[worker].values() for ref in entries
              if '4sync6poison7condvar' in ref.symbol and ref.symbol.endswith('7Condvar10notify_one')]
    require(ref.kind == ('R_PPC64_REL24' if power else 'R_386_PLT32') and not ref.addend,
            'worker notification uses a different caller relocation')
    check_wrapper(library,ir,ref.symbol,power,wake_one=True)
    print(f'{target}: three builder and one worker notification edges bound to native futex wrappers',flush=True)


def check_wrapper(library,ir,name,power,*,wake_one):
    section,entry = library.symbols['.text.'+name]
    if power:
        check_descriptor(library,name)
    else:
        require(library.symbols[name] == (section,entry), 'park notification changes its i686 entry')

    width,syscall_number,signext = (64,221,' signext') if power else (32,240,'')
    wake_count = 1 if wake_one else 2147483647
    definition = re.search(r'^define void @'+re.escape(name)+r'\(ptr noundef nonnull align 4 %0\)[^\n]*\{\n'
                           r'([^}]*)^}',ir,re.M)
    require(definition is not None, 'park notification LLVM definition is missing')
    lines = [line.strip().split(', !dbg ',1)[0] for line in definition[1].splitlines() if line.strip()]
    require(len(lines) == 3
            and lines[0] == '%2 = atomicrmw add ptr %0, i32 1 monotonic, align 4'
            and re.fullmatch(rf'%3 = tail call noundef i{width} \(i{width}, \.\.\.\) @syscall'
                             rf'\(i{width} noundef {syscall_number}, ptr noundef nonnull align 4 %0, '
                             rf'i32 noundef{signext} 129, i32 noundef{signext} {wake_count}\) #\d+',lines[1])
            and lines[2] == 'ret void', 'park notification LLVM changes the increment or futex wake')

    wake_all_body,wake_one_body = (POWER_NOTIFY,POWER_NOTIFY_ONE) if power else (I686_NOTIFY,I686_NOTIFY_ONE)
    body = wake_one_body if wake_one else wake_all_body
    info = library.sections[section]
    require(entry == 0 and info.size == len(body) and library.raw[info.offset:info.offset+info.size] == body,
            'park notification changes the native increment, futex operands, or ABI frame')
    actual = [(offset,ref.kind,ref.symbol,ref.addend)
              for offset,entries in sorted(library.relocations[section].items()) for ref in entries]
    expected = ([(52 if wake_one else 56,'R_PPC64_REL24','syscall',0)] if power else
                [(16,'R_386_GOTPC','_GLOBAL_OFFSET_TABLE_',0),(37 if wake_one else 40,'R_386_PLT32','syscall',0)])
    require(actual == expected, 'park notification changes the native syscall or GOT relocation')
