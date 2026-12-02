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

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts/apple-binary'))
from image import Image, require
from pure_sign import import_address
from reject import branch, word
sys.path.insert(0, str(ROOT / 'scripts/linked-signer'))
from cell_drop import check_drop, check_installed_pointer, cleanup_sites
from cell_init import check_init
from cell_header import check_frame_writes
from cell_allocator import bounds_at_calls, check_call, project_for


def check_image(snapshot):
    data = snapshot.read_bytes()
    image = Image(data)

    def symbol(suffix):
        addr, = [addr for name, addr in image.symbols if name.endswith(suffix)]
        require(addr in image.starts, 'allocator symbol does not start a function')
        return addr

    entry = symbol(b'___rust_alloc')
    body = symbol(b'___rdl_alloc')
    drop = symbol(b'___rust_dealloc')
    drop_body = symbol(b'___rdl_dealloc')
    malloc = import_address(image, snapshot, '_malloc')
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
    project = project_for(image)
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
                    text, _, offset = image.sections[b'__text']
                    at = offset + pc - 4 - text
                    changed = bytearray(image.data)
                    require(word(image,pc-4)==0x52800101, 'unexpected alignment instruction')
                    changed[at:at+4] = (0x52800081).to_bytes(4,'little')
                    mutant = Image(bytes(changed))
                    try:
                        check_call(project_for(mutant),mutant,pc,width,malloc,error,entry,limit)
                    except ValueError as exc:
                        if 'wrong alignment' not in str(exc):
                            raise
                    else:
                        raise ValueError('cell allocator accepted a changed Rust alignment')
            for allocation,cleanup in zip(reversed(sites),cleanup_sites(start, words, drop),strict=True):
                check_installed_pointer(start, words, allocation, cleanup[3])
                installed = check_init(project, image, allocation, width, cleanup[3])
                check_frame_writes(image, start, 4*len(words), installed, cleanup[0], cleanup[3])
                if not found and allocation==sites[0]:
                    # Move the third bulk flag store eight bytes beyond its cell flag.
                    store, = [at for at in range(allocation+4,allocation+200,4)
                              if word(image,at)==0xf900014b]
                    text, _, offset = image.sections[b'__text']
                    at = offset+store-text
                    changed = bytearray(image.data)
                    changed[at:at+4] = (0xf900054b).to_bytes(4,'little')
                    mutant = Image(bytes(changed))
                    try:
                        check_init(project_for(mutant),mutant,allocation,width,cleanup[3])
                    except ValueError as exc:
                        if 'initializer stored the wrong flag or address' not in str(exc):
                            raise
                    else:
                        raise ValueError('cell initializer accepted a displaced flag store')
                check_drop(project, image, cleanup, width, drop, free)
            found.add(match.groups())
    require(len(found)==6, 'missing cached signer in linked executable')
    print(f'{hashlib.sha256(data).hexdigest()}: checked malloc and free shims and twelve symbolic cell reservations, initializer loops and cleanups in six cached callers')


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
        subprocess.run(['lake','build','Parallel.CacheAppleCellDrop','Parallel.CacheAppleCellInit'],cwd=ROOT/'lean-hw',check=True)
        check_image(snapshot)


if __name__=='__main__':
    main()
