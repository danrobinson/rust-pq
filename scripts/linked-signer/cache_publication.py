"""Replay the linked Apple Once initializer, queue backend, and digest callbacks."""
import re
import runpy
import subprocess
from functools import lru_cache
from pathlib import Path

from image import require


def normal_words(image, entry):
    """Read the contiguous callback path directly from the linked text section."""
    end = image.starts[image.starts.index(entry)+1]
    words = []
    for pc in range(entry, end, 4):
        words.append(int.from_bytes(image.read(b'__text', pc, 4), 'little'))
        if words[-1] == 0xd65f03c0:
            break
    require(words and words[-1] == 0xd65f03c0, 'missing callback return')

    return words


def callback_words(image, entry, width, sites):
    words = normal_words(image,entry)

    def body(code):
        return f'(⟨{entry},{code}⟩ : CallbackWords)'

    rows = [(site, words[(site[0]-entry)//4]) for site in sites]
    checked = [f'example : {body(words)}.check {width} = true := by decide',
               f'example : ({body(words)}.decode {width}).map Prod.snd = some {rows} := by decide']
    # Change data register, base register, source displacement, or store PC.
    first_store = (sites[0][0]-entry)//4
    mutations = [(first_store, 1), (first_store, 32), (9, 4096), (8, 32), (-1, 1)]
    if any(part == 1 for _,part in sites):
        mutations.append((first_store, 1 << 10))  # STP's second data register
    for index, mask in mutations:
        changed = words.copy()
        changed[index] ^= mask
        checked.append(f'example : {body(changed)}.check {width} = false := by decide')
    shifted = [((pc+4,part),word) for (pc,part),word in rows]
    checked.append(f'example : ({body(words)}.decode {width}).map Prod.snd ≠ some {shifted} := by decide')
    return checked


def method_check(image, route_pc, table, rebases, member):
    words = normal_words(image,member)
    dispatch = [(pc,int.from_bytes(image.read(b'__text',pc,4),'little'))
                for pc in range(route_pc,route_pc+16,4)]
    text = dispatch + [(member+4*i,w) for i,w in enumerate(words)]
    pointers = [(table+offset,rebases[table+offset]) for offset in (24,32)]

    def fetch(code, relocs):
        return (f'fetchCallback (fun pc => ({code} : List (Nat × Nat)).lookup pc) '
                f'(fun addr => ({relocs} : List (Nat × Nat)).lookup addr) {route_pc} {table} {len(words)}')

    expected = f'some (⟨{member},{words}⟩ : CallbackWords)'
    return [f'example : {fetch(text,pointers)} = {expected} := by rfl',
            f'example : {fetch(text,pointers[:1])} = none := by rfl',
            f'example : {fetch(text[:-1],pointers)} = none := by rfl']


def verify(image, path, root, widths=(16,24,32)):
    contracts = {}
    directory = root/'scripts/parallel-proof'
    callback = runpy.run_path(str(directory/'publication_callback.py'))
    init = runpy.run_path(str(directory/'publication_initializer.py'))
    arm = callback['ARM']
    toolchain = subprocess.check_output(['rustc','+nightly-2026-09-17','--print','sysroot'],text=True).strip()
    objdump = Path(toolchain)/'lib/rustlib/aarch64-apple-darwin/bin/llvm-objdump'
    fixups = subprocess.check_output(['xcrun','dyld_info','-fixups',path],text=True)
    rebases = {int(slot,16):int(ptr,16) for slot,ptr in re.findall(
        r'(?m)^\s*__DATA_CONST\s+__const\s+(0x\w+)\s+rebase\s+(0x\w+)\s*$',fixups)}
    symbols = dict(image.symbols)
    backend, = [name for name in symbols if name.endswith(b'5queueNtB2_4Once4call')]
    outlines = {addr:name for name,addr in image.symbols if re.fullmatch(rb'_OUTLINED_FUNCTION_\d+',name)}

    @lru_cache(None)
    def decode(name, address):
        require(address in image.starts,'incorrect publication entry')
        end = image.starts[image.starts.index(address)+1]
        native = arm['decode'](objdump,path,name.decode(),(address,end))
        code = {pc:ins for pc,ins in native[0].items() if address<=pc<end}
        require(min(code)==address,'incomplete publication disassembly')
        return code, {}

    backend_machine = arm['Machine'](True,1,0)
    backend_machine.run(decode(backend,symbols[backend]),{})
    events = [('load',3),('claim',1),('copy',1),('release',0)]
    require(backend_machine.events==events and backend_machine.state==0
            and all(backend_machine.read(k)==v for k,v in backend_machine.saved.items()),
            'Once backend lost its uncontended publication or caller state')

    certificates = ['import Parallel.CacheArmCallbackEntry','open ParallelCached.CopyProgram']
    from cache_digest_publication import verify as check_digest
    from cache_vec_publication import verify as check_vec
    from wots_chains import ImageEnv
    for width,vector in ((n,v) for n in widths for v in (False,True)):
        tag = f'8OnceLockAhj{width:x}_E10initialize'.encode()
        if vector:
            tag = f'3VecAhj{width:x}_EE10initialize'.encode()
        names = [name for name in symbols if tag in name and b'10try_insert' in name]
        setter, = [name for name in names if name.startswith(b'__RINvM')]
        members = []
        for prefix in (b'__RNSNvY',b'__RNC'):
            member, = [name for name in names if name.startswith(prefix)]
            require(symbols[member] in image.starts,'publication callback is not a function entry')
            if vector:
                check_vec(ImageEnv(path,image,width),symbols[member])
            else:
                replay = callback['check'](objdump,'aarch64-apple-darwin',member.decode()[1:],path,width)
                certificates.extend(callback_words(image,symbols[member],width,replay[2]))
                certificates.extend(callback['coverage'](width,replay,
                    linked_word=lambda pc: int.from_bytes(image.read(b'__text',pc,4),'little')))
            members.append(symbols[member])

        if not vector:
            # The backend loads the FnMut entry at vtable offset 32.
            writes = [(site,row[0][0],len(row)) for site,row in zip(replay[2],replay[0],strict=True)]
            env = ImageEnv(path,image,width)
            for fresh in (False,True):
                result = check_digest(env,symbols[setter],symbols[backend],members[1],rebases,writes,fresh)
                if fresh:
                    route,contracts[width] = result
                    certificates.extend(method_check(image,*route,rebases,members[1]))

        class Table:
            pointer = 8

            @staticmethod
            def check_table(table, expected):
                require([rebases.get(table+off) for off in (24,32)]==expected,
                        'Once table has incorrect linked digest callbacks')

        cell = callback['CELL']
        flag = cell if vector or width==24 else cell+width
        payload = cell+8 if vector or width==24 else cell
        for state in (0,3):
            machine = arm['Machine'](True,1,0)
            machine.registers.update(x0=cell,x1=init['OPTION'],x2='incoming-x2',x3='incoming-x3')
            machine.saved['x18'] = machine.read('x18')
            machine.state = state
            publication = init['Publication'](Table(),flag,payload,members)

            def run(name, address, active=()):
                require(address not in active,'recursive initializer outline')
                native = decode(name,address)

                def instruction(pc,nxt,op,args):
                    if op in ('ldapr','ldapur'):
                        require(machine.address(args[1])==flag and args[0].startswith('x') and not machine.events,
                                'linked initializer acquired the wrong flag')
                        machine.write(args[0],machine.state)
                        machine.events.append(('load',machine.state))
                        return True
                    if op=='adrp':
                        machine.write(args[0],int(args[1],0))
                        return True
                    if op not in ('bl','b') or int(args[0],0) in native[0]:
                        return False
                    target = int(args[0],0)
                    link = nxt if op=='bl' else machine.read('x30')
                    machine.write('x30',link)
                    require(machine.read('sp')%16==0,'unaligned publication call frame')
                    if target==symbols[backend]:
                        abi = tuple(machine.read(r) for r in ('x0','w1','x2','x3'))
                        publication.publish(machine,abi,machine.read('sp'),arm['STACK'],machine.load,machine.store)
                        for i in range(18):
                            machine.registers.pop(f'x{i}',None)
                        machine.flags = None
                    else:
                        run(outlines[target],target,(*active,address))
                    require(machine.read('x30')==link,'initializer outline lost its return address')
                    return 'return' if op=='b' else True

                machine.run(native,{},intercept=instruction)

            run(setter,symbols[setter])
            require(publication.calls==int(state==3) and machine.state==0
                    and machine.events==([('load',0)] if state==0 else events)
                    and all(machine.read(k)==v for k,v in machine.saved.items()),
                    'linked digest initializer failed to publish or preserve its caller')
    subprocess.run(['lake','env','lean','--stdin'],input='\n'.join(certificates),
                   cwd=root/'lean-hw',text=True,check=True)
    return contracts
