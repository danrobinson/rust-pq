#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11,<3.14"
# dependencies = ["angr==9.2.213", "bitstring==4.3.1", "pycparser==3.0"]
# ///
"""Check the cached signer allocator shims in a linked Apple Arm64 executable."""
import argparse
import hashlib
import re
import subprocess
import sys
import tempfile
from pathlib import Path

if __name__ == '__main__' and sys.platform == 'darwin':
    from verification_memory import supervise
    # run_path keeps the CLI and its Python environment, with the watchdog
    # outside the process group it measures. Initialize angr only in the child.
    invoke = "import runpy,sys; sys.argv.pop(0); runpy.run_path(sys.argv[0])['main']()"
    raise SystemExit(supervise([sys.executable, '-c', invoke, __file__, *sys.argv[1:]]))

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts/apple-binary'))
from image import Image, require
from pure_sign import import_address
from reject import branch, word
sys.path.insert(0, str(ROOT / 'scripts/linked-signer'))
from cell_drop import check_drop, check_installed_pointer, cleanup_sites
from cell_init import check_init
from cell_header import check_frame_writes
from output_reserve import check_reserve
from cell_allocator import bounds_at_calls, check_call, project_for


def check_segmented_prf_mutation(snapshot,image):
    from cache_public_digest import verify as check_public_digest
    from wots_chains import ImageEnv
    pc,words = image.function(b'10randomizerKj10_EB6_',b'3slh7message')
    # Count only 63 bytes for a complete 64-byte SHA-256 inner key block.
    require(words[96]==0x52800802,'unexpected HMAC inner key block count')
    mutant = replace_word(image,pc+4*96,0x528007e2)
    try:
        check_public_digest(ImageEnv(snapshot,mutant,16),False,34)
    except ValueError as exc:
        if 'public HMAC continued hash arguments' not in str(exc):
            raise
    else:
        raise ValueError('public randomizer accepted a shortened HMAC inner key block')


def replace_word(image,pc, replacement):
    text, _, offset = image.sections[b'__text']
    at = offset+pc-text
    changed = bytearray(image.data)
    changed[at:at+4] = replacement.to_bytes(4,'little')
    return Image(bytes(changed))


def check_digit_growth(snapshot,image):
    from cache_serial_wots import Wots
    from wots_chains import KEY,STACK,ImageEnv,blob,wrbytes
    from wots_digits_native import replay_digits
    def run(im,n,move):
        env = ImageEnv(snapshot,im,n)
        entry = Wots(env,True,KEY+0x20000).digits
        s = env.blank(entry)
        s.regs.x0,s.regs.x8 = KEY,STACK+64
        message = blob('root_for_WOTS_digits',n)
        wrbytes(s,KEY,message)
        _,ptr,capacity = replay_digits(env,s,entry,message,KEY+0x20000,move_on_growth=move)
        return ptr,capacity
    for n in (16,24,32):
        _,a = run(image,n,False)
        _,b = run(image,n,True)
        require(a==b,'moving a digit allocation changed its returned capacity')
    pc,words = image.function(b'4wots11wots_digitsKj10_EB4_',b'6slhdsa4wots')
    index, = [i for i,w in enumerate(words) if w==0x5283c009]
    mutant = replace_word(image,pc+4*index,words[index]^(1<<10))
    try:
        run(mutant,16,True)
    except ValueError as exc:
        if 'incorrect WOTS message or checksum digit' not in str(exc):
            raise
    else:
        raise ValueError('WOTS digits accepted an incorrect checksum bias')


def check_image(snapshot):
    data = snapshot.read_bytes()
    image = Image(data)
    subprocess.run(['lake','build','Parallel.CacheJobCollect'],cwd=ROOT/'lean-hw',check=True)
    audit = subprocess.run(['lake','env','lean','--stdin'],cwd=ROOT/'lean-hw',text=True,check=True,
                           input='import Parallel.CacheJobCollect\n#print axioms ParallelCached.JobCollect.packedCapacity\n'
                                 '#print axioms ParallelCached.JobCollect.packedLength\n',stdout=subprocess.PIPE).stdout
    for name in ('packedCapacity','packedLength'):
        axioms, = re.findall(r"'ParallelCached.JobCollect\."+name+r"' depends on axioms: \[([^\]]*)\]",audit)
        require(set(axioms.split(', '))<={'propext','Quot.sound','Classical.choice'},'unexpected queue axiom')
    from cache_worker_retirement import verify as check_retirement
    check_retirement(image,snapshot,ROOT)
    from cache_pool_guard import verify as check_guard
    check_guard(image,ROOT)

    worker_pc,worker_words = image.function(b'4pool11worker_loop',b'6slhdsa')
    # Substitute x23 (+1) for x28 (-2) at the retiring fetch-add.
    changed = replace_word(image,worker_pc+83*4,(worker_words[83]&~(31<<16))|(23<<16))
    try:
        check_retirement(changed,snapshot,ROOT)
    except ValueError as exc:
        if 'incorrect helper instruction 83' not in str(exc):
            raise
    else:
        raise ValueError('accepted a changed helper retirement delta')

    def symbol(suffix):
        addr, = [addr for name, addr in image.symbols if name.endswith(suffix)]
        require(addr in image.starts, 'allocator symbol does not start a function')
        return addr

    entry = symbol(b'___rust_alloc')
    body = symbol(b'___rdl_alloc')
    drop = symbol(b'___rust_dealloc')
    drop_body = symbol(b'___rdl_dealloc')
    malloc = import_address(image, snapshot, '_malloc')
    calloc = import_address(image, snapshot, '_calloc')
    memcpy = import_address(image, snapshot, '_memcpy')
    realloc = import_address(image, snapshot, '_realloc')
    free = import_address(image, snapshot, '_free')
    # The comparison branches to the aligned-allocation fallback beyond the malloc path.
    fallback = body + 24
    pcs = [entry, *range(body, body+24, 4), drop, drop_body]
    rows = ',\n  '.join(f'({pc},{word(image,pc)})' for pc in pcs)
    proof = f'''import Parallel.CacheAppleAllocator
open CacheopsRust.cache.parallelSign.AppleAllocator
def words : List (Nat × Nat) := [{rows}]
def fetch (pc : Nat) := (words.lookup pc).bind (decode pc)
theorem allocator : AllocationPath fetch {entry} {body} {malloc} {fallback} := by
  constructor <;> decide
example (s : State) (start : s.pc={entry}) (count payload align : Nat) (positive : 0<count)
    (size : s.x0.toNat=count*(payload+align)) (abi : s.x1.toNat=align) (small : align=4 ∨ align=8) :
    ∃ t, run fetch 7 s=some t ∧ t.pc={malloc} ∧ t.x0.toNat=count*(payload+align) ∧ t.lr=s.lr :=
  cell_malloc allocator s start positive rfl small size abi
example (s : State) (start : s.pc={drop}) :
    ∃ t, run fetch 2 s=some t ∧ t.pc={free} ∧ t.x0=s.x0 ∧ t.lr=s.lr :=
  calls_free (body:={drop_body}) (by decide) (by decide) s start
'''
    subprocess.run(['lake','env','lean','--stdin'],input=proof,text=True,cwd=ROOT/'lean-hw',check=True)
    found = set()
    checked_reserves = set()
    project = project_for(image)
    from wots_digits_native import check_digest_functions, check_vector_digits
    code,names = check_digest_functions(project,image,memcpy)
    check_digit_growth(snapshot,image)
    bias, = [i for i in code.values() if i.mnemonic=='movi' and i.op_str=='v1.4s, #0xf0']
    # Change 240 per lane to 224 by clearing bit 4 of the immediate.
    mutant = replace_word(image,bias.address,word(image,bias.address) ^ (1 << 9))
    try:
        check_vector_digits(project_for(mutant),min(code),code,names)
    except ValueError as exc:
        if 'incorrect vector WOTS checksum polynomial' not in str(exc):
            raise
    else:
        raise ValueError('accepted changed SIMD checksum bias')
    import cache_packed_keccak
    import cache_single
    cache_packed_keccak.verify(image)
    packed_pc,packed_code = image.function(b'4sha37permute')
    shift = next(i for i,w in enumerate(packed_code) if w&0xffe00000==0xce800000)
    mutated = replace_word(image,packed_pc+4*shift,packed_code[shift]^(1<<10))
    try:
        cache_packed_keccak.verify(mutated)
    except ValueError as exc:
        if 'packed permutation output differs' not in str(exc):
            raise
    else:
        raise ValueError('accepted an incorrect packed Keccak rotation')
    from cache_public_digest import verify as check_public_digest
    from wots_order import prove as check_order
    from wots_chains import ImageEnv
    env = ImageEnv(snapshot,image,16)
    from wots_chains import blob, c, padded
    for width in (16,24,32):
        for length in (2*width+32,3*width+32):
            message = bytes(range(length))
            lane = cache_packed_keccak.permute_lane(padded(c.BVV(message)))
            actual = lane.get_bytes(0,width).concrete_value.to_bytes(width,'big')
            require(actual==hashlib.shake_256(message).digest(width),'incorrect reference SHAKE lane')
    bindings = env.packed_lanes
    leaf = bindings.apply(padded(blob('vector_input',64))).get_bytes(0,16)
    parent = bindings.apply(padded(leaf)).get_bytes(0,16)
    check_bound = bindings.public_return(env.blank(packed_pc))
    check_bound(parent,parent,True)
    domain = env.blank(packed_pc)
    x,y = blob('left_domain_word',env.n),blob('right_domain_word',env.n)
    domain.add_constraints(x==y,leaf+x==leaf+y)
    in_domain = bindings.public_return(domain)
    in_domain(c.If(x==y,parent,leaf),parent,True)
    impossible = env.blank(packed_pc)
    impossible.add_constraints(x==y,x!=y)
    try:
        bindings.public_return(impossible)
    except ValueError as exc:
        if 'empty public return domain' not in str(exc):
            raise
    else:
        raise ValueError('accepted an unreachable public return')
    domain.add_constraints(leaf[0:0]==0)
    try:
        bindings.public_return(domain)
    except ValueError as exc:
        if 'constrained a bound hash result' not in str(exc):
            raise
    else:
        raise ValueError('accepted a public domain that excluded odd hash results')
    try:
        check_bound(leaf,parent,True)
    except ValueError as exc:
        if 'different instantiated' not in str(exc):
            raise
    else:
        raise ValueError('accepted a swapped nested Keccak result')
    check_public_digest(env,True,34)
    from cache_sponge_contract import certify_digest
    try:
        certify_digest(image,('rand','prf','domain','ctx','msg'),('R','seed','root','domain','ctx','msg'))
    except ValueError as exc:
        if 'unsolved goals' not in str(exc) and 'made no progress' not in str(exc):
            raise
    else:
        raise ValueError('kernel accepted transposed SHAKE randomizer fields')
    finish_pc,finish_words = image.function(b'6Sponge6finish',b'6slhdsa8shake256')
    # Retain the padding operation but change the SHAKE domain from 31 to 30.
    require(finish_words[12]==0x528003e9,'unexpected SHAKE domain instruction')
    mutant = replace_word(image,finish_pc+4*12,0x528003c9)
    try:
        check_public_digest(ImageEnv(snapshot,mutant,16),True,34)
    except ValueError as exc:
        if 'public SHAKE permutation preimage' not in str(exc):
            raise
    else:
        raise ValueError('public digest accepted a different SHAKE domain')
    check_segmented_prf_mutation(snapshot,image)
    require(check_order(env,snapshot,env.fun(b'4simd11chain_order',b'5cache9shake_ops'))==67,
            'missing WOTS rank, histogram or scatter checks')
    single_pc,_ = image.function(b'4sha36single')
    # Stop after 23 rounds instead of consuming the 24th constant.
    mutant = replace_word(image,single_pc+4*129,0xf102e11f)
    try:
        cache_single.decode(mutant)
    except ValueError as exc:
        if 'incorrect single round trip count' not in str(exc):
            raise
    else:
        raise ValueError('accepted a shortened Keccak permutation')
    from signer_inventory import import_stubs
    imports = import_stubs(image,snapshot)
    from cache_pool_unwind import verify as check_pool_unwind
    cleanup_at = check_pool_unwind(ImageEnv(snapshot,image,16),snapshot,imports)
    # Route a caller callback panic through an unowned mutex guard.
    changed = bytearray(image.data)
    require(changed[cleanup_at:cleanup_at+2]==bytes.fromhex('b004'),'unexpected cleanup-pad encoding')
    changed[cleanup_at] = 0x9c
    try:
        check_pool_unwind(ImageEnv(snapshot,Image(bytes(changed)),16),snapshot,imports)
    except ValueError as exc:
        if 'incorrect exceptional dispatch route' not in str(exc):
            raise
    else:
        raise ValueError('accepted a callback panic routed through the wrong cleanup')
    from cache_pthread_create import verify as check_pthread_create
    check_pthread_create(env,imports)
    thread_pc,_ = env.fun(b'4unixNtB5_6Thread3new',b'3std3sys6thread')
    # Pass the requested stack size in place of the owned startup record.
    mutant = replace_word(image,thread_pc+45*4,0xaa1403e3)
    try:
        check_pthread_create(ImageEnv(snapshot,mutant,16),imports)
    except ValueError as exc:
        if 'pthread start function, argument, or attributes' not in str(exc):
            raise
    else:
        raise ValueError('accepted the wrong pthread startup record')
    from cache_thread_object import check_id,check_object
    check_id(ImageEnv(snapshot,image,16))
    check_object(ImageEnv(snapshot,image,16),imports)
    from cache_thread_tls import verify as check_thread_tls
    check_thread_tls(ImageEnv(snapshot,image,16),snapshot,imports)
    start,_ = env.fun(b'12thread_start',b'3std3sys6thread')
    # Store the TLS thread value through the startup box instead of its TLS cell.
    mutant = replace_word(image,start+47*4,0xf9000275)
    try:
        check_thread_tls(ImageEnv(snapshot,mutant,16),snapshot,imports)
    except ValueError as exc:
        if 'TLS initialization escaped owned storage' not in str(exc):
            raise
    else:
        raise ValueError('accepted a TLS write into the owned startup record')
    from cache_thread_capture import verify as check_thread_capture
    check_thread_capture(ImageEnv(snapshot,image,16),snapshot)
    callback,_ = env.fun(b'9call_once6vtableB1b_',b'14ensure_workers00uEs_0')
    # Forward the pool in both argument registers when entering the worker.
    mutant = replace_word(image,callback+15*4,0xaa1503e1)
    try:
        check_thread_capture(ImageEnv(snapshot,mutant,16),snapshot)
    except ValueError as exc:
        if 'worker received a different slot' not in str(exc):
            raise
    else:
        raise ValueError('accepted a worker running against the wrong slot')
    from cache_new_pool import verify as check_new_pool
    from cache_pool_once import verify as check_pool_once
    from cache_spawned import verify as check_spawned
    for vtable in (False,True):
        check_spawned(ImageEnv(snapshot,image,16),vtable)
    check_new_pool(env)
    check_pool_once(ImageEnv(snapshot,image,16),snapshot,imports)
    from cache_tree_worker import verify as check_tree_worker
    from cache_context_frame import verify as check_context_frame
    zero, = [a for a,name in imports.items() if name=="_bzero"]
    worker_pc,worker_words = image.function(b'21build_leaves_parallelKj10_Es_0B8_',b'8sha2_ops')
    require(worker_words[9]==0x52800028,'unexpected first builder ticket increment')
    mutant = replace_word(image,worker_pc+9*4,0x52800048)
    try:
        check_tree_worker(ImageEnv(snapshot,mutant,16),9,4,False,zero)
    except ValueError as exc:
        if 'wrong builder ticket increment' not in str(exc):
            raise
    else:
        raise ValueError('accepted a builder worker that skips tickets')
    check_context_frame(env,memcpy)
    # Exit between independent solver batches so native allocations are reclaimed.
    invoke = ("import runpy,sys; from pathlib import Path; "
              "runpy.run_path(sys.argv[1])[sys.argv[2]](Path(sys.argv[3]),*map(int,sys.argv[4:]))")
    for width in (16,24,32):
        batches = [('batch_shake_leaves',(active,)) for active in range(1,9)]
        batches.extend((name,()) for name in (
            'batch_sha2_endpoints',
            'batch_sha2_roots',
            'batch_sha2_compression',
            'batch_tree_nodes',
            'batch_worker_dispatch',
            'batch_signer_geometry',
            'batch_xmss_recovery',
            'batch_fors_recovery',
            'batch_wots_recovery',
            'batch_mutation_cases',
        ))
        for name,arguments in batches:
            print(f'Checking {name} at width {width} {arguments}',flush=True)
            subprocess.run([sys.executable,'-c',invoke,__file__,name,snapshot,str(width),
                            *map(str,arguments)],check=True)
    from sha2_tree_hash import verify as check_sha2_hash
    from cache_seed import inline_seed
    for n in (16,24,32):
        for operation in ('short','pair'):
            check_sha2_hash(snapshot,image,n,operation)
        if n==16:
            entry_pc,body_words = image.function(b'5cache8sha2_ops16sign_from_digestKj10_EB6_',b'6slhdsa')
            first,_,_ = inline_seed(image,entry_pc,body_words)
            # Change the vector input to REV32 while preserving the seed load.
            require(word(image,first+4)==0x6e200800,'unexpected inlined seed byte reversal')
            mutant = replace_word(image,first+4,0x6e200820)
            try:
                inline_seed(mutant,*mutant.function(b'5cache8sha2_ops16sign_from_digestKj10_EB6_',b'6slhdsa'))
            except ValueError as exc:
                if 'wrong inlined SHA-256 seed record' not in str(exc):
                    raise
            else:
                raise ValueError('accepted changed inlined seed input')
        else:
            check_sha2_hash(snapshot,image,n,'prefix')
    error, = {a for n,a in image.symbols if b"7raw_vec12handle_error" in n and n.startswith(b"__RNv")}
    for name, _ in image.symbols:
        match = re.search(rb'5cache(?:8|9)(sha2|shake)_ops16sign_from_digestKj(10|18|20)_',name)
        if match and name.startswith(b'__RINv'):
            start, words = image.function(name, b'')
            calls = [start+4*i for i,w in enumerate(words)
                     if w >> 26 == 37 and branch(start+4*i,w)==entry]
            require(len(calls)==6, 'unexpected number of direct allocator calls in cached signer')
            width = int(match[2],16)
            sites = calls[2:4]
            limits = [None,None] if width==24 else bounds_at_calls(start, words, sites)
            for pc,limit in zip(sites,limits,strict=True):
                check_call(project, image, pc, width, malloc, error, entry, limit)
                if not found and pc == sites[0]:
                    # MOV w1,4 still selects malloc, but breaks the Rust allocation layout.
                    require(word(image,pc-4)==0x52800101, 'unexpected alignment instruction')
                    mutant = replace_word(image,pc-4,0x52800081)
                    try:
                        check_call(project_for(mutant),mutant,pc,width,malloc,error,entry,limit)
                    except ValueError as exc:
                        if 'wrong alignment' not in str(exc):
                            raise
                    else:
                        raise ValueError('cell allocator accepted a changed Rust alignment')
            reserve, = {a for n,a in image.symbols if b"7reserve21do_reserve_and_handle" in n
                         and n.startswith(b"__RIN") and any(
                             w>>26==37 and branch(start+4*i,w)==a for i,w in enumerate(words))}
            if reserve not in checked_reserves:
                check_reserve(project,reserve,malloc,realloc,error)
                if not checked_reserves:
                    # Replace the returned pointer by the new capacity in the header pair.
                    name, = [n for n,a in image.symbols if a==reserve]
                    _,body_words = image.function(name,b'')
                    slot, = [j for j,w in enumerate(body_words) if w==0xa9002293]
                    mutant = replace_word(image,reserve+4*slot,0xa9004e93)
                    try:
                        check_reserve(project_for(mutant),reserve,malloc,realloc,error)
                    except ValueError as exc:
                        if 'reserve returned the wrong vector' not in str(exc):
                            raise
                    else:
                        raise ValueError('reserve accepted a capacity stored as a pointer')
                checked_reserves.add(reserve)
            init_stores = set()
            cleanups = cleanup_sites(start,words,drop)
            for allocation,cleanup in zip(reversed(sites),cleanups,strict=True):
                check_installed_pointer(start, words, allocation, cleanup[3])
                installed, stores = check_init(project, image, allocation, width, cleanup[3])
                init_stores.update(stores)
                check_frame_writes(image,start,4*len(words),installed,cleanup[0],cleanup[3],
                                   project,width,reserve,calls[4],malloc,memcpy,calloc,init_stores,cleanups[0][3],cleanups[1][3])
                if not found and allocation==sites[0]:
                    # Move the third bulk flag store eight bytes beyond its cell flag.
                    store, = [at for at in range(allocation+4,allocation+200,4)
                              if word(image,at)==0xf900014b]
                    mutant = replace_word(image,store,0xf900054b)
                    try:
                        check_init(project_for(mutant),mutant,allocation,width,cleanup[3])
                    except ValueError as exc:
                        if 'initializer stored the wrong flag or address' not in str(exc):
                            raise
                    else:
                        raise ValueError('cell initializer accepted a displaced flag store')
                if not found and allocation==sites[1]:
                    # Remove the used length from the destination passed to memcpy.
                    copies = [start+4*i for i,w in enumerate(words) if w>>26==37
                              and branch(start+4*i,w)==memcpy and installed<start+4*i<cleanup[0]]
                    copy, = copies
                    add = word(image,copy-12)
                    require(add & 0xffe0fc1f==0x8b000000,'unexpected signature memcpy destination')
                    mov = 0xaa0003e0 | ((add>>5 & 31)<<16)
                    def reject_append(at,replacement,reason):
                        mutant = replace_word(image,at,replacement)
                        try:
                            check_frame_writes(mutant,start,4*len(words),installed,cleanup[0],cleanup[3],
                                               project_for(mutant),width,reserve,calls[4],malloc,memcpy,calloc,init_stores,cleanups[0][3],cleanups[1][3])
                        except ValueError as exc:
                            if reason not in str(exc):
                                raise
                        else:
                            raise ValueError(f'signature checker accepted mutation at {at:#x}')
                    # Replace the first big-endian fold with an OR that omits its shift.
                    digest_fold, = [p for p in range(start,start+256,4) if word(image,p)==0xaa0a21aa]
                    reject_append(digest_fold,0xaa0a01aa,'incorrect decoded layer tree')
                    returned_pair, = [p for p in range(cleanups[1][4],cleanups[1][4]+192,4)
                                      if word(image,p)==0x3c808320]
                    reject_append(returned_pair,0x3c808321,'returned signature fields differ')
                    tree_store, = [p for p in range(start,installed-4,4)
                                   if word(image,p)==0xf81e0114 and word(image,p+4)==0xf81f411f]
                    reject_append(tree_store,0xf81e0115,'incorrect layer record value')
                    reject_append(copy-12,mov,'signature memcpy escaped its allocation')
                    # Keep the destination intact, but store the wrong SIMD register.
                    vector_store, = [p for p in range(installed,copy,4) if word(image,p)==0x3ca16920]
                    reject_append(vector_store,0x3ca16921,'signature byte did not originate')
                    random_load, = [p for p in range(installed,vector_store,4) if word(image,p)==0x3dc00360]
                    reject_append(random_load,0x3dc00340,'initial signature bytes differ from randomizer argument')
                    # Pass the allocation base to recovery, including the randomizer in its input.
                    recover, = [p for p in range(vector_store,vector_store+256,4) if word(image,p)==0x8b1a02c3]
                    reject_append(recover,0xaa1603e3,'FORS recovery did not receive the committed signature suffix')
                    # Advance a completed FORS cursor by one extra byte.
                    advance = word(image,vector_store+12)
                    require(advance==0x910062b5,'unexpected FORS cursor advance')
                    reject_append(vector_store+12,advance+0x400,'FORS back edge lost or repeated a row')
                    siblings = [p for p in range(copy,cleanup[0],4) if word(image,p)==0x52000108]
                    require(len(siblings)>=2,'missing cached sibling instructions')
                    reject_append(siblings[0],0x2a0803e8,'cached sibling index or length is incorrect')
                    keypair_store, = [p for p in range(recover,siblings[0],4) if word(image,p)==0xb81703bc]
                    reject_append(keypair_store,0xb81703bd,'WOTS hash address differs')
                    penultimate, = [p for p in range(siblings[0],siblings[1],4) if word(image,p)==0x91000ae8]
                    reject_append(penultimate,0x91000ee8,'incorrect top, penultimate, or active layer dispatch')
                    exponent = siblings[0]-12
                    require(word(image,exponent)==0x11000715,'unexpected cached height initialization')
                    reject_append(exponent,0x11000b15,'height input at')
                    layer_stride, = [p for p in range(recover,copy,4) if word(image,p)==0x8b180708]
                    reject_append(layer_stride,0x8b180b08,'height input at')
                    layer_advance, = [p for p in range(recover,copy,4) if word(image,p)==0x9100a14a]
                    recovery_adds = [p for p in range(siblings[1],cleanup[0],4) if word(image,p)==0x8b090103]
                    require(len(recovery_adds)==2,'unexpected active recovery slices')
                    reject_append(recovery_adds[0],0xaa0803e3,'XMSS recovery lost the current layer signature slice')
                    # The recovery keypair must be the leaf from this layer's row.
                    leaf_arg = recovery_adds[0]+12
                    require(word(image,leaf_arg)==0xaa1c03e2,'unexpected SHAKE recovery leaf argument')
                    reject_append(leaf_arg,0xaa1f03e2,'XMSS recovery lost the')
                    root_load = layer_advance-12
                    require(word(image,root_load)==0x3dc00100,'unexpected cached root load')
                    reject_append(root_load,0x3dc00101,'cached root was not copied into the next WOTS message')
                    reject_append(layer_advance,0x9100b14a,'layer back edge lost or repeated a record')
                    # The XMSS loop must advance the checked index along with the byte displacement.
                    auth_indices = [p for p in range(copy,cleanup[0]-8,4) if word(image,p)==0x910006d6
                                    and word(image,p+4)==0x910062b5 and word(image,p+8)==0xf1000673]
                    require(len(auth_indices)==2,'unexpected XMSS index increments')
                    auth_index = auth_indices[0]
                    reject_append(auth_index,0x91000ad6,'XMSS back edge lost or repeated an authentication row')
                    # Replace the caller's load of Vec.length with zero before WOTS.
                    saved_len, = [p for p in range(installed,copy,4) if word(image,p)==0xf85203b5]
                    reject_append(saved_len,0xaa1f03f5,'bulk signature length')
                check_drop(project, image, cleanup, width, drop, free)
            found.add(match.groups())
    require(len(found)==6, 'missing cached signer in linked executable')
    print(f'{hashlib.sha256(data).hexdigest()}: checked malloc and free shims and twelve symbolic cell reservations, initializer loops and cleanups, including caller stores and signature Vec growth in six cached callers')


def batch_shake_leaves(snapshot,width,active):
    from wots_chains import ImageEnv
    from signer_inventory import import_stubs
    from cache_shake_leaves import verify as check_shake_leaves
    image = Image(snapshot.read_bytes())
    imports = import_stubs(image,snapshot)
    zero, = [a for a,name in imports.items() if name=="_bzero"]
    check_shake_leaves(ImageEnv(snapshot,image,width),active,zero)


def batch_sha2_endpoints(snapshot,width):
    from wots_chains import ImageEnv
    from cache_sha2_endpoints import verify as check_sha2_endpoints
    image = Image(snapshot.read_bytes())
    for lanes in (1,2,4):
        check_sha2_endpoints(ImageEnv(snapshot,image,width),snapshot,lanes)


def batch_sha2_roots(snapshot,width):
    from wots_chains import ImageEnv
    from signer_inventory import import_stubs
    from cache_sha2_tree_batch import verify as check_sha2_tree_batch
    image = Image(snapshot.read_bytes())
    imports = import_stubs(image,snapshot)
    zero, = [a for a,name in imports.items() if name=="_bzero"]
    producer = ImageEnv(snapshot,image,width)
    for height in range(5):
        check_sha2_tree_batch(producer,height,zero)


def batch_sha2_compression(snapshot,width):
    from wots_chains import ImageEnv
    from cache_sha2_lane_block import verify as check_sha2_lane_block
    image = Image(snapshot.read_bytes())
    for lanes in (2,4):
        for off in range(0,{16:640,24:1280,32:2304}[width],64 if width==16 else 128):
            check_sha2_lane_block(ImageEnv(snapshot,image,width),snapshot,lanes,off)


def check_repeated_sha_operands():
    from segmented import Compression
    from wots_chains import blob,require
    sha = Compression(16,None)
    x,y = blob('operand_x',1),blob('operand_y',1)
    a = (x+y).zero_extend(120)
    b = ((x^y)+((x&y)<<1)).zero_extend(120)
    state = blob('operand_state',16)
    for form in (a,b):
        sha.op('H',form,state,state)
    for native,reference in ((a,b),(b,a)):
        with sha.reference_batch():
            expected = sha.op('H',reference,state,state)
        require(sha.op('H',native,state,state) is expected,'lost equal SHA operands across batches')
        require(sha.op('H',native^1,state,state) is not expected,'merged unequal SHA operands')


def check_repeated_fors_leaf(env):
    from cache_sha2_fors_gen import verify
    from wots_chains import KEY,RESULT,blob,c,wrbytes
    pc,_ = env.image.function(f'11fors_leavesKj{env.n:x}_EB6_'.encode(),b'8arm_wide')
    ctx,sk,ad = [KEY+65536*i for i in (2,3,4)]
    for layer in (c.BVV(0,32),blob('fors_layer',4)):
        state = env.blank(pc)
        bits = blob('message_digest',3)
        index = (bits[23:22].zero_extend(30)^1)+4
        address = c.Concat(bits[10:9].zero_extend(62).reversed,layer,c.BVV(3,32).reversed,
                           bits[0:0].zero_extend(31).reversed,c.BVV(0,96))
        for ptr,value in ((ctx,blob('seed_words',32)),(sk,blob('secret',env.n)),(ad,address)):
            wrbytes(state,ptr,value)
        for j,arg in enumerate((ctx,sk,ad,index.zero_extend(32),RESULT,1)):
            setattr(state.regs,f'x{j}',arg)
        verify(env,env.path,1,caller=state)


def batch_tree_nodes(snapshot,width):
    from wots_chains import ImageEnv
    from signer_inventory import import_stubs
    from cache_sha2_node import verify as check_sha2_node
    from cache_shake_node import verify as check_shake_node
    from cache_shake_parents import verify as check_shake_parents
    from cache_shake_pk import verify as check_shake_pk
    from cache_sha2_subtree import verify as check_sha2_subtree
    from cache_sha2_fors_gen import verify as check_sha2_fors_gen
    from cache_sha2_parents import verify as check_sha2_parents
    image = Image(snapshot.read_bytes())
    imports = import_stubs(image,snapshot)
    zero, = [a for a,name in imports.items() if name=="_bzero"]
    producer = ImageEnv(snapshot,image,width)
    check_repeated_sha_operands()
    check_repeated_fors_leaf(producer)
    check_shake_pk(producer)
    check_shake_xmss_leaf_vector(producer)
    if width==16:
        check_shake_xmss_leaf_vector(producer,1)
        check_shake_xmss_leaf_vector(producer,4)
    for power in range(8 if width==32 else 9):
        check_shake_parents(producer,1<<power,zero)
    for height in range(8):
        check_sha2_fors_gen(ImageEnv(snapshot,image,width),snapshot,1<<height)
        for paired in ((True,) if width==16 else (True,False)):
            check_sha2_subtree(producer,height,zero,paired)
    for cap in (16,128):
        for power in range(cap.bit_length()-1):
            check_sha2_parents(ImageEnv(snapshot,image,width),snapshot,1<<power,cap)
    for xmss in (False,True):
        check_sha2_node(producer,xmss)
    for height in range(9 if width==32 else 10):
        check_shake_node(producer,height,imports)


def check_retired_payload(snapshot,image,imports):
    """A stale payload in the retired helper's heap must affect public readback."""
    from unittest.mock import patch
    import cache_ticket_handoff
    from cache_native_plan import verify as check_plan
    from cache_publication import verify as check_publication
    from wots_chains import ImageEnv
    retire = cache_ticket_handoff.retire
    changed = False
    def corrupt(*args):
        nonlocal changed
        release,thread = retire(*args)
        if thread.globals.get('solo_execution',False):
            # Width 16 stores its payload before the flag.
            cell = next(cell for kind,cell in thread.globals['solo_writes'] if kind=='FORS')
            byte = thread.memory.load(cell.base,1,inspect=False)
            thread.memory.store(cell.base,byte^1,size=1,inspect=False)
            changed = True
        return release,thread
    env = ImageEnv(snapshot,image,16)
    proof = check_publication(image,snapshot,ROOT,(16,))[16]
    with patch.object(cache_ticket_handoff,'retire',corrupt):
        try:
            check_plan(env,(66,22,3,6,33),False,True,imports,publication=proof)
        except ValueError as exc:
            if not changed or 'wrong signature FORS digest' not in str(exc):
                raise
        else:
            raise ValueError('public caller ignored the retired helper payload')


def batch_worker_dispatch(snapshot,width):
    from wots_chains import ImageEnv, STACK
    from signer_inventory import import_stubs
    from cache_fors_producers import check as check_fors_producer
    from cache_native_plan import verify as check_native_plan
    from cache_compatible import verify as check_compatibility
    from cache_job_collect import verify as check_job_collect
    from cache_pool_dispatch import verify as check_pool_dispatch
    from cache_publication import verify as check_publication
    from cache_worker_ticket import verify as check_worker_tickets
    image = Image(snapshot.read_bytes())
    imports = import_stubs(image,snapshot)
    zero, = [a for a,name in imports.items() if name=="_bzero"]
    producer = ImageEnv(snapshot,image,width)
    if width==16:
        check_retired_payload(snapshot,image,imports)
        pc,words = image.function(b'16sign_from_digestKj10_EB6_',b'8sha2_ops')
        public,public_words = image.function(b'12TopTreeCacheKj10_E4signB4_',b'5cache')
        node,node_words = image.function(b'4xmss9xmss_nodeKj10_EB4_',b'6slhdsa')
        short,short_words = image.function(b'4hash11thash_shortKj10_EB4_',b'6slhdsa')
        h = next(i for i,w in enumerate(short_words) if w&0xffe0fc00==0x5e004000)
        for start,body,index,original,replacement,diagnostic in (
            (short,short_words,h,short_words[h],short_words[h]^0x1000,'SHA tree hash result'),  # SHA256H to SHA256H2.
            (node,node_words,12,0x91010063,0x91000063,'node public seed'),  # Pass the hash state as the seed.
            (pc,words,652,0x3ca86940,0x3ca86941,'wrong signature FORS digest'),  # Store Q1 instead of Q0.
            (pc,words,1024,0xf9000274,0xf900027f,'joined returned signature descriptor'),  # Store XZR, losing capacity.
            (public,public_words,154,0xf9000a68,0xf9000a7f,'joined public signature descriptor'),
        ):
            require(body[index]==original,'unexpected joined signer instruction')
            mutant = replace_word(image,start+index*4,replacement)
            contract = check_publication(mutant,snapshot,ROOT,(width,))[width]
            try:
                check_native_plan(ImageEnv(snapshot,mutant,width),(66,22,3,6,33),False,False,imports,
                                  publication=contract)
            except ValueError as exc:
                if diagnostic not in str(exc):
                    raise
            else:
                raise ValueError(f'joined signer accepted a corrupted instruction at {start+4*index:#x}')
        limit = next(j for j,w in enumerate(words) if w&0xffe0fc00==0x9bc07c00)
        index, = [j for j in range(limit) if words[j]==0x52000108]
        mutant = replace_word(image,pc+4*index,0x2a0803e8)
        try:
            check_native_plan(ImageEnv(snapshot,mutant,width),(63,7,9,12,14),False,True,imports)
        except ValueError as exc:
            if 'wrong sorted job operand' not in str(exc):
                raise
        else:
            raise ValueError('sort accepted a job for the selected FORS node instead of its sibling')
        require(words[limit+9]==0xf9000a8b,'unexpected packed job operand store')
        mutant = replace_word(image,pc+4*(limit+9),0xf9000a89)
        try:
            check_native_plan(ImageEnv(snapshot,mutant,width),(63,7,9,12,14),False,False,imports)
        except ValueError as exc:
            if 'different sorted job bytes' not in str(exc):
                raise
        else:
            raise ValueError('signer dispatched a corrupt packed job operand')
        worker, = [name for name,_ in image.symbols if name.startswith(b'__RNCINvNtNt')
                   and b'8sha2_ops13sign_parallelKj10_' in name]
        pc,words = image.function(worker,b'')
        require(words[36]==0x7100053f,'unexpected worker FORS tag comparison')
        mutant = replace_word(image,pc+36*4,0x7100093f)
        try:
            check_native_plan(ImageEnv(snapshot,mutant,width),(63,7,9,12,14),False,False,imports)
        except ValueError as exc:
            if 'wrong sorted job variant' not in str(exc):
                raise
        else:
            raise ValueError('worker accepted exchanged FORS variants')
        require(words[215]==0xa94b57f6,'unexpected callback register restore')
        mutant = replace_word(image,pc+215*4,0xd503201f)  # NOP the restore of X22 and X21
        try:
            check_native_plan(ImageEnv(snapshot,mutant,width),(63,7,9,12,14),False,False,imports)
        except ValueError as exc:
            if 'exhausted callback return' not in str(exc):
                raise
        else:
            raise ValueError('exhausted callback accepted a missing register restore')
        require(words[80]==0x52000121,'unexpected XMSS sibling index instruction')
        mutant = replace_word(image,pc+80*4,0x2a0903e1)  # MOV W1,W9
        try:
            check_native_plan(ImageEnv(snapshot,mutant,width),(63,7,9,12,14),False,False,imports)
        except ValueError as exc:
            if 'selected XMSS node argument' not in str(exc):
                raise
        else:
            raise ValueError('worker accepted the selected leaf in place of its XMSS sibling')
        require(words[112]==0x528000c8,'unexpected FORS secret address type instruction')
        mutant = replace_word(image,pc+112*4,0x52800068)  # FORS_TREE in place of FORS_PRF
        try:
            check_native_plan(ImageEnv(snapshot,mutant,width),(63,7,9,12,14),False,False,imports)
        except ValueError as exc:
            if 'selected FORS secret address' not in str(exc):
                raise
        else:
            raise ValueError('worker accepted a tree address for the selected FORS secret')
        worker, = [name for name,_ in image.symbols if name.startswith(b'__RNCINvNtNt')
                   and b'9shake_ops13sign_parallelKj10_' in name]
        pc,words = image.function(worker,b'')
        require(words[270]==0xaa1703e4,'unexpected batched FORS lane-count argument')
        mutant = replace_word(image,pc+270*4,0xaa1603e4)  # MOV X4,X22 (first tree)
        try:
            check_native_plan(ImageEnv(snapshot,mutant,width),(63,7,9,12,14),True,False,imports)
        except ValueError as exc:
            if 'grouped FORS slice or geometry' not in str(exc):
                raise
        else:
            raise ValueError('worker accepted first tree as the number of active FORS lanes')
        pc,words = image.function(b'4simd16fors_group_levelKj10_EB8_',b'5cache9shake_ops')
        slot, = [j for j,w in enumerate(words) if w==0x6e221c00]
        # XOR the sibling indices with zero instead of one.
        mutant = replace_word(image,pc+4*slot,0x4ea01c00)
        proof = check_publication(mutant,snapshot,ROOT,(width,))[width]
        try:
            check_native_plan(ImageEnv(snapshot,mutant,width),(66,22,3,6,33),True,True,imports,publication=proof)
        except ValueError as exc:
            if 'FORS child index' not in str(exc):
                raise
        else:
            raise ValueError('accepted the selected FORS node as its own sibling')
        loop,words = image.function(b'4pool11worker_loop',b'6slhdsa')
        require(words[77]==0xa9418660,'unexpected callback descriptor load')
        mutant = replace_word(image,loop+77*4,words[77]+0x8000)
        try:
            check_pool_dispatch(ImageEnv(snapshot,mutant,width),False)
        except ValueError as exc:
            if 'helper loaded another callback' not in str(exc):
                raise
        else:
            raise ValueError('accepted a displaced callback descriptor')
    for mode in ('secret','node'):
        check_fors_producer(producer,zero,6,33,mode)
    check_compatibility(ImageEnv(snapshot,image,width))
    publication = check_publication(image,snapshot,ROOT,widths=(width,))[width]
    for shake in (False,True):
        collected = check_job_collect(ImageEnv(snapshot,image,width),shake)
        handoff = check_pool_dispatch(ImageEnv(snapshot,image,width),shake)
        require(handoff.jobs.address==STACK+collected,'worker did not borrow the compacted job descriptor')
        check_pool_dispatch(ImageEnv(snapshot,image,width),shake,builder=True)
        check_worker_tickets(lambda: ImageEnv(snapshot,image,width),publication,handoff,
                             {16:((6,33),(12,14)),24:((8,33),(14,17)),32:((9,35),(14,22))}[width],shake)


def check_fors_tree_swaps(env,state,geometry,digest,secret,seed,rows):
    from cache_fors_readback import check_public_forest
    check_public_forest(env,state,geometry,digest,secret,seed,rows)
    stride = geometry[3]+1
    for slot in (0,1,2):
        wrong = list(rows)
        wrong[slot] = rows[stride+slot]
        try:
            check_public_forest(env,state,geometry,digest,secret,seed,wrong)
        except ValueError as exc:
            if 'differs from FIPS' not in str(exc):
                raise
        else:
            raise ValueError('public FORS check accepted a block from a different tree')


def check_stack_trace_boundaries(env):
    from cache_tail_live import trace_reads
    from wots_chains import STACK,blob
    for edge,inside in ((STACK-4096,(0,1)),(STACK,(-2,-1))):
        for written in (False,True):
            state = env.blank(0)
            reads = trace_reads(state)
            if written:
                state.memory.store(edge-2,blob('crossing_write',4))
            state.memory.load(edge-2,4)
            expected = set() if written else {edge+i for i in inside}
            require({at for kind,at in reads if kind=='mem'}==expected,'wrong live bytes across stack boundary')


def batch_signer_geometry(snapshot,width):
    from cache_publication import verify as check_publication
    from wots_chains import ImageEnv
    from signer_inventory import import_stubs
    from cache_tree_builder import verify as check_tree_builder, cases as builder_cases
    from cache_tree_worker import verify as check_tree_worker
    from cache_precompute import verify as check_precompute
    from cache_keygen import verify as check_keygen
    from cache_serial_signer import verify as check_serial_signer
    from cache_native_plan import verify as check_native_plan
    from cache_public_digest import verify as check_public_digest
    from cache_sha2_digest_leaves import verify as check_digest_leaves
    from cache_public_entry import verify as check_public_entry
    image = Image(snapshot.read_bytes())
    publication = check_publication(image,snapshot,ROOT,(width,))[width]
    imports = import_stubs(image,snapshot)
    zero, = [a for a,name in imports.items() if name=="_bzero"]
    memcpy = import_address(image,snapshot,'_memcpy')
    drop, = [a for name,a in image.symbols if name.endswith(b'___rust_dealloc')]
    reserve, = [a for name,a in image.symbols if b'7reserve21do_reserve_and_handle' in name
                and name.endswith(b'6slhdsa')]
    producer = ImageEnv(snapshot,image,width)
    if width==24:
        check_stack_trace_boundaries(producer)
    for geometry in {16:((63,7,9,12,14),(66,22,3,6,33)),24:((63,7,9,14,17),(66,22,3,8,33)),
                     32:((64,8,8,14,22),(68,17,4,9,35))}[width]:
        check_public_entry(ImageEnv(snapshot,image,width),geometry)
        h,d,hp,a,k = geometry
        check_keygen(producer,d,hp)
        m = (h-hp+7)//8+(hp+7)//8+(a*k+7)//8
        for shake in (False,True):
            check_precompute(producer,d,hp,shake)
            for chunk in builder_cases(hp):
                check_tree_builder(ImageEnv(snapshot,image,width),hp,shake,chunk,zero)
                if chunk:
                    check_tree_worker(ImageEnv(snapshot,image,width),hp,chunk,shake,zero)
            for hit in (False,True):
                check_serial_signer(ImageEnv(snapshot,image,width),geometry,shake,hit)
                for cold in (False,True):
                    if width==16 and a==6 and shake and not hit and not cold:
                        from unittest.mock import patch
                        with patch('cache_native_plan.check_public_forest',check_fors_tree_swaps):
                            check_native_plan(ImageEnv(snapshot,image,width),geometry,shake,hit,imports,cold,publication)
                    else:
                        check_native_plan(ImageEnv(snapshot,image,width),geometry,shake,hit,imports,cold,publication)
            check_public_digest(ImageEnv(snapshot,image,width),shake,m)
        if hp==3:
            check_generated_key_vectors(ImageEnv(snapshot,image,width),geometry,m)
            if width==16:
                check_native_plan(ImageEnv(snapshot,image,width),geometry,True,False,imports,True,publication,fresh_key=True)
                print('Checked generated-key cold SHAKE-128f public signature return',flush=True)
        check_shake_message_vector(ImageEnv(snapshot,image,width),m)
        check_digest_leaves(ImageEnv(snapshot,image,width),snapshot,(width,m,*geometry),memcpy,drop,reserve,
                            padding=(width,h)==(16,63) or (width,h)==(32,64))


def concrete_keccak(env,root,substitutions=None):
    from cache_packed_keccak import permute_lane
    from wots_chains import c
    from functools import lru_cache
    defs = env.packed_lanes.definitions
    @lru_cache(maxsize=None)
    def evaluate(name):
        if name in env.wots_leaf_calls:
            from cache_shake_leaves import permutations
            _,seed,secret,native,index = env.wots_leaf_calls[name]
            # Eight copies of one keypair give the same lane at each step.
            steps = permutations(env.n,expand(seed),expand(secret),expand(native),[expand(index)]*8)
            inputs = next(steps)
            while True:
                require(all(x is inputs[0] for x in inputs),'WOTS leaf projection mixed lanes')
                out = permute_lane(inputs[0])
                try:
                    inputs = steps.send([out]*8)
                except StopIteration as done:
                    return done.value[0]
        if name in env.shake_absorbs:
            call = env.shake_absorbs[name]
            lanes = expand(call.before)
            pos,size = expand(call.cursor),expand(call.length)
            require(pos.concrete and size.concrete,'uninstantiated SHAKE slice length')
            cursor,length = pos.concrete_value,size.concrete_value
            offset = 0
            while offset<length:
                width = min(136-cursor,length-offset)
                data = call.source.memory.load(call.address+offset,width,endness='Iend_BE')
                lanes ^= data.zero_extend(8*(200-width)) << (8*(200-cursor-width))
                cursor += width
                offset += width
                if cursor==136:
                    lanes,cursor = permute_lane(lanes),0
            return lanes
        _,source = defs[name]
        value = expand(source)
        require(value.concrete,'unresolved input to concrete Keccak permutation')
        return permute_lane(value)
    def expand(expr):
        if substitutions:
            expr = c.replace_dict(expr,substitutions)
        def symbol(v):
            if v in env.shake_absorbs:
                return env.shake_absorbs[v].result
            if v in env.wots_leaf_calls:
                return env.wots_leaf_calls[v][0]
            return defs[v][0]
        return c.replace_dict(expr,{symbol(v).hash():evaluate(v) for v in expr.variables})
    return expand(root)


def check_generated_key_vectors(env,geometry,m):
    import json
    from cache_keygen import verify as keygen
    from wots_chains import KEY,blob,c,load
    n = env.n
    params,cache,secret,top = [KEY+0x3800000+65536*j for j in range(4)]
    seeds = blob('acvp_keygen_seeds',3*n)
    _,d,hp,_,_ = geometry
    state = keygen(env,d,hp,generated=(params,cache,secret,top,seeds,m,geometry))
    result = c.Concat(load(state,secret,4*n),load(state,state.globals['generated_public_key_address'],2*n))
    groups = json.loads((ROOT/'vectors'/f'slh-dsa-shake-{8*n}f.json').read_text())['keyGen']
    require(groups and all(group['tests'] for group in groups),'missing ACVP key-generation vectors')
    for group in groups:
        require(group['parameterSet']==f'SLH-DSA-SHAKE-{8*n}f','wrong ACVP key-generation parameter set')
        for case in group['tests']:
            inputs = bytes.fromhex(case['skSeed']+case['skPrf']+case['pkSeed'])
            expected = bytes.fromhex(case['sk']+case['pk'])
            actual = concrete_keccak(env,result,{seeds.hash():c.BVV(inputs)})
            require(actual.concrete and actual.concrete_value.to_bytes(6*n,'big')==expected,
                    f"generated native key bytes differ at ACVP tcId {case['tcId']}")


def check_shake_message_vector(env,m):
    from cache_public_digest import verify as check_digest
    from wots_chains import c
    n = env.n
    keys = tuple(bytes(range(offset,offset+n)) for offset in (0,32,64,96))
    def check(outputs,ctx,msg,substitutions=None):
        framed = bytes((0,len(ctx)))+ctx+msg
        r = hashlib.shake_256(keys[0]+keys[1]+framed).digest(n)
        h = hashlib.shake_256(r+keys[2]+keys[3]+framed).digest(m)
        for expr,expected in zip(outputs,(r,h)):
            actual = concrete_keccak(env,expr,substitutions)
            require(actual.concrete and actual.concrete_value==int.from_bytes(expected,'big'),
                    'public SHAKE digest disagrees with hashlib')
    for ctx,msg in ((b'',b''),(b'context',bytes(range(127)))):
        check(check_digest(env,True,m,inputs=(*keys,ctx,msg)),ctx,msg)
    ctx,msg = bytes(range(255)),bytes(range(251))*3
    cc,mc = c.BVS('vector_context_length',8),c.BVS('vector_message_length',64)
    outputs = check_digest(env,True,m,inputs=(*keys,ctx,msg),slice_lengths=(cc.zero_extend(56),mc))
    for a,b in ((0,0),(1,135),(135,136),(136,137),(255,len(msg))):
        check(outputs,ctx[:a],msg[:b],{cc.hash():c.BVV(a,8),mc.hash():c.BVV(b,64)})


def check_shake_xmss_leaf_vector(env,height=0):
    from signer_inventory import import_stubs
    from cache_shake_node import check_public_node,verify as node
    from wots_chains import c
    n = env.n
    pc,_ = env.fun(f'4simd9xmss_nodeKj{n:x}_EB8_'.encode(),b'5cache9shake_ops')
    s = env.blank(pc)
    sk,pk,ad,out = [0x72000000+i*65536 for i in range(4)]
    seed,secret = bytes(range(n)),bytes(reversed(range(n)))
    tree,layer,leaf = 0x01020304050607,3,51
    native = tree.to_bytes(8,'little')+b''.join(v.to_bytes(4,'little') for v in (layer,2,49,17,11,7))
    for at,data in ((sk,secret),(pk,seed),(ad,native)):
        s.memory.store(at,c.BVV(data),endness='Iend_BE')
    for j,v in enumerate((sk,leaf,height,pk,ad)):
        setattr(s.regs,f'x{j}',v)
    s.regs.x8 = out
    returned,root = node(env,height,import_stubs(env.image,env.path),caller=s)
    signing_address = c.BVV(native[:12]+bytes(4)+((leaf^1)<<height).to_bytes(4,'little')+bytes(8))
    check_public_node(env,returned,root,c.BVV(secret),c.BVV(seed),signing_address,height)
    try:
        check_public_node(env,returned,root,c.BVV(secret)^1,c.BVV(seed),signing_address,height)
    except ValueError as exc:
        if 'original key or position' not in str(exc):
            raise
    else:
        raise ValueError('accepted an authentication leaf from another secret key')
    def hashed(kind,keypair,word2,word3,data):
        address = layer.to_bytes(4,'big')+tree.to_bytes(12,'big')+b''.join(
            v.to_bytes(4,'big') for v in (kind,keypair,word2,word3))
        return hashlib.shake_256(seed+address+data).digest(n)
    nodes = []
    for index in range(leaf<<height,(leaf+1)<<height):
        ends = bytearray()
        for i in range(2*n+3):
            key = hashed(5,index,i,0,secret)
            for step in range(15):
                key = hashed(0,index,i,step,key)
            ends.extend(key)
        nodes.append(hashed(1,index,0,0,ends))
    for level in range(1,height+1):
        nodes = [hashed(2,0,level,(leaf<<(height-level))+i//2,nodes[i]+nodes[i+1])
                 for i in range(0,len(nodes),2)]
    actual = concrete_keccak(env,root)
    require(actual.concrete and actual.concrete_value==int.from_bytes(nodes[0],'big'),
            'native XMSS authentication node disagrees with hashlib')


def check_xmss_root_vector(env):
    from cache_xmss_recover import verify as recover
    from wots_chains import c
    n,hp = env.n,3
    body = env.fun(f'5cache9shake_ops16xmss_pk_from_sigKj{n:x}_EB6_'.encode(),b'6slhdsa')[0]
    s = env.blank(body)
    sp,sig,msg,pk,out,heap,ret = [0x70000000+i*0x10000 for i in range(7)]
    idx,layer,tree = 5,2,0x0102030405060708
    seed,message = bytes(range(n)),bytes(reversed(range(n)))
    count = 2*n+3
    signature = hashlib.shake_256(b'XMSS recovery test').digest((count+hp)*n)
    for ptr,data in ((sp,layer.to_bytes(4,'little')),(sig,signature),(pk,seed),(msg,message)):
        s.memory.store(ptr,c.BVV(data),endness='Iend_BE')
    s.regs.sp,s.regs.x30 = sp,ret
    for j,v in enumerate((out,hp,idx,sig,len(signature),msg,pk,tree)):
        setattr(s.regs,f'x{j}',v)
    _,root = recover(env,hp,caller=s,digit_heap=heap)

    def digest(kind,keypair,word2,word3,data):
        address = layer.to_bytes(4,'big')+tree.to_bytes(12,'big')+b''.join(
            x.to_bytes(4,'big') for x in (kind,keypair,word2,word3))
        return hashlib.shake_256(seed+address+data).digest(n)
    digits = [part for byte in message for part in (byte>>4,byte&15)]
    checksum = sum(15-part for part in digits)
    digits.extend((checksum>>8,(checksum>>4)&15,checksum&15))
    ends = bytearray()
    for i,digit in enumerate(digits):
        node = signature[n*i:n*(i+1)]
        for step in range(digit,15):
            node = digest(0,idx,i,step,node)
        ends.extend(node)
    node = digest(1,idx,0,0,ends)
    for h in range(hp):
        sibling = signature[n*(count+h):n*(count+h+1)]
        node = digest(2,0,h+1,idx>>(h+1),sibling+node if (idx>>h)&1 else node+sibling)

    actual = concrete_keccak(env,root)
    require(actual.concrete and actual.concrete_value==int.from_bytes(node,'big'),
            'native XMSS recovery disagrees with hashlib')


def batch_xmss_recovery(snapshot,width):
    from wots_chains import ImageEnv
    from signer_inventory import import_stubs
    from cache_xmss_recover import verify as check_xmss
    from cache_serial_xmss import verify as check_serial_xmss
    from cache_sha2_xmss import verify as check_sha2_xmss
    image = Image(snapshot.read_bytes())
    project = project_for(image)
    imports = import_stubs(image,snapshot)
    producer = ImageEnv(snapshot,image,width)
    check_xmss_root_vector(producer)
    for height in ((4,8) if width==32 else (3,9)):
        for shake in (False,True):
            check_serial_xmss(producer,height,shake)
        check_xmss(producer,height)
        check_sha2_xmss(ImageEnv(snapshot,image,width),imports,height)


def check_shake_fors_root_vector(env,imports):
    from functools import lru_cache
    from cache_fors_recover import PARAM,DIGITS,SIG,verify as recover
    from cache_packed_keccak import permute_lane
    from wots_chains import SEED,ADDRESS,RESULT,c,put,wrbytes
    n,height,count = 16,6,33
    pc,_ = env.fun(b'4simd16fors_pk_from_sigKj10_EB8_',b'5cache9shake_ops')
    s = env.blank(pc)
    seed = bytes(range(n))
    tree,keypair = 0x1209345678,5
    def digest(kind,level,index,data):
        address = tree.to_bytes(16,'big')+b''.join(x.to_bytes(4,'big') for x in (kind,keypair,level,index))
        return hashlib.shake_256(seed+address+data).digest(n)
    signature = hashlib.shake_256(b'FORS recovery test').digest(n*(height+1)*count)
    for j,v in enumerate((PARAM,DIGITS,count,SIG,len(signature),SEED,ADDRESS)):
        setattr(s.regs,f'x{j}',v)
    s.regs.x8 = RESULT
    put(s,PARAM+28,height,4)
    wrbytes(s,SEED,c.BVV(seed))
    for offset,value,width in ((0,tree,8),(8,0,4),(12,3,4),(16,keypair,4),(20,0,8)):
        put(s,ADDRESS+offset,value,width)
    roots = []
    for i in range(count):
        digit = (17*i+3) % (1<<height)
        put(s,DIGITS+4*i,digit,4)
        index = (i<<height)+digit
        for level in range(height+1):
            offset = (i*(height+1)+level)*n
            block = signature[offset:offset+n]
            wrbytes(s,SIG+offset,c.BVV(block))
            if level:
                block = block+node if index%2 else node+block
                index //= 2
            node = digest(3,level,index,block)
        roots.append(node)
    # Compute the checked circuit concretely for this vector. Each symbolic
    # matrix case uses the same circuit with shared lane bindings.
    from unittest.mock import patch
    with patch.object(env.packed_lanes,'apply',lru_cache(maxsize=128)(permute_lane)):
        _,actual = recover(env,imports,height,count,caller=s)
    require(actual.concrete and actual.concrete_value.to_bytes(n,'big')==digest(4,0,0,b''.join(roots)),
            'linked FORS recovery disagrees with hashlib')


def batch_fors_recovery(snapshot,width):
    from wots_chains import ImageEnv
    from signer_inventory import import_stubs
    from fors_inputs import check_decoder
    from cache_fors_recover import verify as check_fors_root
    from cache_fors_producers import check as check_fors_producer
    from cache_sha2_fors_sign import verify as check_sha2_serial_fors
    from cache_shake_fors_sign import verify as check_shake_serial_fors
    from cache_sha2_fors import verify as check_sha2_fors
    from cache_fors_leaf import verify as check_fors_leaf
    from cache_wots_compress import verify as check_wots_compress, verify_fors as check_fors_hash
    image = Image(snapshot.read_bytes())
    imports = import_stubs(image,snapshot)
    zero, = [a for a,name in imports.items() if name=="_bzero"]
    producer = ImageEnv(snapshot,image,width)
    if width==16:
        check_shake_fors_root_vector(producer,imports)
        pc,words = image.function(b'4simd16fors_pk_from_sigKj10_EB8_',b'5cache9shake_ops')
        site, = [i for i,w in enumerate(words) if w==0x0f006480]
        mutant = replace_word(image,pc+4*site,0x0f0064a0)  # Replace the FORS_ROOTS domain with WOTS_PRF.
        try:
            check_fors_root(ImageEnv(snapshot,mutant,width),imports,6,33)
        except ValueError as exc:
            if 'FORS roots transcript' not in str(exc):
                raise
        else:
            raise ValueError('accepted an incorrect FORS recovery domain')
    for height,count in {16:((6,33),(12,14)),24:((8,33),(14,17)),32:((9,35),(14,22))}[width]:
        check_sha2_serial_fors(producer,height,count)
        check_shake_serial_fors(producer,height,count,zero)
        for first in range(0,count,8):
            for mode in ('group_secret','group_level'):
                check_fors_producer(producer,zero,height,count,mode,first)
        check_decoder(ImageEnv(snapshot,image,width),height,count)
        check_fors_root(ImageEnv(snapshot,image,width),imports,height,count)
        check_sha2_fors(ImageEnv(snapshot,image,width),imports,height,count)
        check_fors_leaf(ImageEnv(snapshot,image,width),snapshot,height,count)
        check_fors_hash(ImageEnv(snapshot,image,width),snapshot,count)
        if width==16:
            for level in range(height):
                check_fors_leaf(ImageEnv(snapshot,image,width),snapshot,height,count,level)


def check_wots_signature_vector(env):
    from unittest.mock import patch
    from cache_packed_keccak import permute_lane
    from cache_wots_sign import signature_bytes
    from wots_chains import c
    n = env.n
    public,secret = bytes(range(n)),bytes(reversed(range(n)))
    tree,layer,keypair = 0x01020304567890ab,4,57
    native = tree.to_bytes(8,'little')+b''.join(
        x.to_bytes(4,'little') for x in (layer,0,keypair,251,173))
    digits = [(i*7+1)%16 for i in range(2*n+3)]
    expected = bytearray()
    for i,digit in enumerate(digits):
        def digest(kind,step,data):
            addr = layer.to_bytes(4,'big')+tree.to_bytes(12,'big')+b''.join(
                x.to_bytes(4,'big') for x in (kind,keypair,i,step))
            return hashlib.shake_256(public+addr+data).digest(n)
        value = digest(5,0,secret)
        for step in range(digit):
            value = digest(0,step,value)
        expected.extend(value)
    with patch.object(env.packed_lanes,'apply',permute_lane):
        actual = signature_bytes(env,c.BVV(public),c.BVV(secret),c.BVV(native),[c.BVV(v,32) for v in digits])
    require(actual.concrete and actual.concrete_value.to_bytes(len(expected),'big')==expected,
            'ordered WOTS endpoints disagree with hashlib')


def batch_wots_recovery(snapshot,width):
    from wots_chains import ImageEnv
    from signer_inventory import import_stubs
    from cache_chain_loop import verify as check_chain_loop
    from cache_packed_hash import verify as check_packed_hash
    from cache_wots_sign import verify as check_wots_driver
    from cache_sha2_order import verify as check_sha2_order
    from cache_sha2_sign_gather import verify as check_sign_gather
    from cache_sha2_weights import verify as check_sha2_weights
    from cache_wots_rounds import verify as check_wots_rounds
    from cache_wots_compress import verify as check_wots_compress, verify_fors as check_fors_hash
    from cache_wots_recover import Recovery
    image = Image(snapshot.read_bytes())
    project = project_for(image)
    imports = import_stubs(image,snapshot)
    zero, = [a for a,name in imports.items() if name=="_bzero"]
    if width>16:
        for lanes in (2,4):
            check_fors_hash(ImageEnv(snapshot,image,width),snapshot,0,lanes)
    check_wots_compress(ImageEnv(snapshot,image,width),snapshot)
    check_sha2_order(ImageEnv(snapshot,image,width),False)
    if width==16:
        check_sha2_order(ImageEnv(snapshot,image,width),True)
    check_sign_gather(ImageEnv(snapshot,image,width),snapshot)
    check_sha2_weights(ImageEnv(snapshot,image,width),snapshot)
    check_wots_rounds(ImageEnv(snapshot,image,width),snapshot,1,mixed=True)
    for rounds in range(16):
        check_wots_rounds(ImageEnv(snapshot,image,width),snapshot,rounds)
    Recovery(ImageEnv(snapshot,image,width),zero).run()
    check_chain_loop(image,width,imports)
    for kind in ('header','short','pair','secrets'):
        check_packed_hash(project,image,imports,width,kind)
    signer_env = ImageEnv(snapshot,image,width)
    check_wots_driver(signer_env)
    check_wots_signature_vector(signer_env)


def batch_mutation_cases(snapshot,width):
    from wots_chains import ImageEnv
    from signer_inventory import import_stubs
    from tree_hash import verify as check_shake_pair
    from cache_xmss_recover import verify as check_xmss
    from cache_wots_sign import verify as check_wots_driver
    from cache_fors_recover import verify as check_fors_root
    from cache_sha2_sign_gather import verify as check_sign_gather
    from cache_sha2_xmss import verify as check_sha2_xmss
    from cache_wots_recover import Recovery
    image = Image(snapshot.read_bytes())
    imports = import_stubs(image,snapshot)
    zero, = [a for a,name in imports.items() if name=="_bzero"]
    if width==16:
        sign_pc,sign_words = image.function(b'15wots_sign_fusedKj10_EB6_',b'8arm_wide')
        tag, = [i for i,w in enumerate(sign_words) if w==0x4f0024a3]
        mutant = replace_word(image,sign_pc+4*tag,sign_words[tag]^(1<<5))
        try:
            check_sign_gather(ImageEnv(snapshot,mutant,width),snapshot)
        except ValueError as exc:
            if 'native signing PRF address' not in str(exc):
                raise
        else:
            raise ValueError('accepted a substituted fused signing PRF address type')
        fors_pc,fors_words = image.function(b'4simd16fors_pk_from_sigKj10_EB8_',b'5cache9shake_ops')
        # The first lane shifts its global leaf index to obtain the parent index.
        shift = 383
        require(fors_words[shift]==0x53017ea8,'unexpected FORS parent-index shift')
        mutant = replace_word(image,fors_pc+4*shift,fors_words[shift]+0x10000)
        try:
            check_fors_root(ImageEnv(snapshot,mutant,width),imports,6,33)
        except ValueError as exc:
            if 'eight FORS leaf or parent inputs' not in str(exc):
                raise
        else:
            raise ValueError('accepted incorrect FORS parent index')
        sha_pc,sha_words = image.function(b'4xmss16xmss_pk_from_sigKj10_EB4_',b'6slhdsa')
        parity, = [k for k,w in enumerate(sha_words) if w & 0xfff8001f == 0x37000017]
        mutant = replace_word(image,sha_pc+4*parity,sha_words[parity]^(1<<24))
        try:
            check_sha2_xmss(ImageEnv(snapshot,mutant,width),imports,3)
        except ValueError as exc:
            if 'SHA-2 XMSS sibling order' not in str(exc):
                raise
        else:
            raise ValueError('accepted reversed SHA-2 XMSS sibling selection')
        recovery_pc,recovery_words = image.function(b'4simd16wots_pk_from_sigKj10_EB8_',b'5cache9shake_ops')
        # Change the WOTS_PK type constant in the serialized sponge prefix.
        type_at = 207
        require(recovery_words[type_at]&0xffc003ff==0xbd0003e0,'unexpected WOTS_PK address immediate')
        mutant = replace_word(image,recovery_pc+4*type_at,(recovery_words[type_at]&0x003ffc00)|0xb90003ff)
        try:
            Recovery(ImageEnv(snapshot,mutant,width),zero).run()
        except ValueError as exc:
            if 'T absorbs seed' not in str(exc):
                raise
        else:
            raise ValueError('accepted changed WOTS_PK address type')
        xmss_pc,xmss_words = image.function(b'5cache9shake_ops16xmss_pk_from_sigKj10_EB6_',b'6slhdsa')
        parity, = [k for k,w in enumerate(xmss_words) if w & 0xfff8001f == 0x37000019]
        mutant = replace_word(image,xmss_pc+4*parity,xmss_words[parity]^(1<<24))
        try:
            check_xmss(ImageEnv(snapshot,mutant,width),3)
        except ValueError as exc:
            if 'incorrect XMSS parent hash address or child order' not in str(exc):
                raise
        else:
            raise ValueError('accepted reversed XMSS sibling selection')
        chain_pc,chain_words = image.function(b'4simd6chainsKj10_EB8_',b'5cache9shake_ops')
        advance, = [k for k,w in enumerate(chain_words) if w==0x110006d6]
        mutant = replace_word(image,chain_pc+4*advance,chain_words[advance]+0x400)
        try:
            check_wots_driver(ImageEnv(snapshot,mutant,width))
        except ValueError as exc:
            if 'chain loop exit differs' not in str(exc):
                raise
        else:
            raise ValueError('accepted a skipped WOTS hash round')
        secrets,words = image.function(b'4simd7secretsKj10_EB8_',b'5cache9shake_ops')
        require(words[17]==0x528000a3,'unexpected WOTS secret domain instruction')
        mutant = replace_word(image,secrets+17*4,0x52800063)  # FORS_TREE in place of WOTS_PRF
        try:
            check_wots_driver(ImageEnv(snapshot,mutant,width))
        except ValueError as exc:
            if 'incorrect packed Keccak input' not in str(exc):
                raise
        else:
            raise ValueError('accepted substituted WOTS secret domain')
        signer,_ = image.function(b'4simd9wots_signKj10_EB8_',b'5cache9shake_ops')
        first_store = signer+114*4
        mutant = replace_word(image,first_store,word(image,first_store)^1)
        try:
            check_wots_driver(ImageEnv(snapshot,mutant,width))
        except ValueError as exc:
            if 'cached WOTS wrote a different chain endpoint' not in str(exc):
                raise
        else:
            raise ValueError('accepted substituted WOTS endpoint')
    check_shake_pair(image,width,b'4sha36single')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--image',type=Path,help='check an existing linked parallel bench_cache executable')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        image = args.image
        if image is None:
            subprocess.run(['cargo','+nightly-2026-09-17','build','--release','--locked','--offline',
                            '--target','aarch64-apple-darwin','--features','parallel','--example','bench_cache',
                            '--target-dir',work],cwd=ROOT/'rust',check=True)
            image = work/'aarch64-apple-darwin/release/examples/bench_cache'
        snapshot = work/'snapshot'
        snapshot.write_bytes(image.read_bytes())
        subprocess.run(['lake','build','Parallel.CacheAppleSourcePlan','Parallel.CacheAppleCellInit','Parallel.CacheArmCallbackEntry','Parallel.CacheArmDispatchSites','Parallel.CacheArmWorkerPath'],cwd=ROOT/'lean-hw',check=True)
        check_image(snapshot)


if __name__=='__main__':
    main()
