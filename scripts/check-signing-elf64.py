#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.10"
# dependencies = ["pyelftools==0.32"]
# ///
"""Check linked Linux x86-64 and AArch64 signing, publication, and packed SHAKE bodies."""

import argparse
from collections import defaultdict
from dataclasses import dataclass
import hashlib
from pathlib import Path
import runpy
import subprocess
import tempfile

from elftools.elf.relocation import RelocationSection


SCRIPTS = Path(__file__).resolve().parent
COMMON = runpy.run_path(str(SCRIPTS/'check-scalar-i686-elf.py'))
Input, Image, Correspondence, placements, require = (
    COMMON[name] for name in ('Input','Image','Correspondence','placements','require'))
MAX32 = 2**32-1
HELPERS = ('__aarch64_cas4_acq','__aarch64_swp4_rel','__aarch64_ldadd8_relax')
ARM_FEATURE = '__aarch64_have_lse_atomics'
COMMON_ROOTS = ('9shake_ops4simd6header','9shake_ops4simd10fors_nodes')
INTEL_ROOTS = ('9shake_ops4simd16fors_group_level','9shake_ops4simd5short','9shake_ops4simd4pair',
               '8shake2568parallel6avx5127permute','6sha2563x8610has_avx5128init_get10init_inner')
ARM_ROOTS = ('8shake2568parallel5mixed7permute',)


class Input64(Input):
    elfclass = 64

    def __init__(self,path,layout,arm):
        self.machine = 'EM_AARCH64' if arm else 'EM_X86_64'
        super().__init__(path,layout)


@dataclass(frozen=True)
class LoaderRelocation:
    kind: int
    name: str
    addend: int


def word(data):
    return int.from_bytes(data,'little')


def signed(value,width):
    value &= (1 << width)-1
    return value-(1 << width) if value & (1 << (width-1)) else value


def fits(value,width):
    return -(1 << (width-1)) <= value < 1 << (width-1)


def adr_imm(insn):
    return signed(((insn >> 5)&0x7ffff)*4+((insn >> 29)&3),21)


def adr_bits(value):
    return ((value&3) << 29)|(((value >> 2)&0x7ffff) << 5)


class Image64(Image):
    def __init__(self,path,arm):
        self.arm = arm
        self.page_size = 65536 if arm else 4096
        self.rel_abs,self.rel_got,self.rel_plt,self.rel_base,self.rel_tls = (
            (257,1025,1026,1027,1031) if arm else (1,6,7,8,16))
        dynamic,tags,dynsym = self.read_loader(path,'EM_AARCH64' if arm else 'EM_X86_64',64,24)
        tables = dynamic.get_relocation_tables()
        require(set(tables) <= {'RELA','JMPREL'} and tags.get('DT_RELAENT') == 24
                and tags.get('DT_PLTREL') == 7, 'unsupported ELF64 loader relocation format')
        self.dynamic = {}
        self.gots = defaultdict(list)
        self.got = self.elf.get_section_by_name('.got')
        self.got_plt = self.elf.get_section_by_name('.got.plt')
        self.plt_got = self.elf.get_section_by_name('.plt.got')
        if self.got_plt is not None:
            require(tags.get('DT_PLTGOT') == self.got_plt['sh_addr'], 'wrong ELF64 PLT GOT base')
        for table,relocations in tables.items():
            addr_key,size_key = ('DT_RELA','DT_RELASZ') if table == 'RELA' else ('DT_JMPREL','DT_PLTRELSZ')
            raw = self.bytes(tags[addr_key],tags[size_key],4)
            sequence = list(relocations.iter_relocations())
            require(len(raw) == 24*len(sequence), 'ELF64 loader relocation extent differs')
            prefix = tags.get('DT_RELACOUNT',0) if table == 'RELA' else 0
            require(prefix <= len(sequence), 'ELF64 RELACOUNT lies beyond the relocation table')
            for i,rel in enumerate(sequence):
                addr,kind,sym,addend = (rel[k] for k in ('r_offset','r_info_type','r_info_sym','r_addend'))
                rec = raw[24*i:24*i+24]
                require((word(rec[:8]),word(rec[8:16]),signed(word(rec[16:]),64))
                        == (addr,(sym << 32)|kind,addend), 'parsed ELF64 relocation differs from loaded bytes')
                kinds = (self.rel_plt,) if table == 'JMPREL' else (
                    self.rel_abs,self.rel_got,self.rel_base,self.rel_tls)
                require(kind in kinds and (i >= prefix or kind == self.rel_base),
                        'unsupported ELF64 dynamic relocation or RELACOUNT prefix')
                require(addr%8 == 0 and addr not in self.dynamic and sym < dynsym.num_symbols(),
                        'malformed or overlapping ELF64 loader relocation')
                self.bytes(addr,8,6)
                symbol = dynsym.get_symbol(sym)
                if kind == self.rel_base:
                    require(sym == 0, 'ELF64 relative relocation unexpectedly names a symbol')
                elif kind in (self.rel_plt,self.rel_got):
                    require(sym and symbol['st_shndx'] == 'SHN_UNDEF' and addend == 0 and symbol.name,
                            'unexpected ELF64 imported loader binding')
                entry = LoaderRelocation(kind,symbol.name,addend)
                self.dynamic[addr] = entry
                if self.in_got(addr,self.got,0):
                    self.gots[entry].append(addr)
        self.retained = {}
        for section in self.elf.iter_sections():
            if not isinstance(section,RelocationSection) or section['sh_flags']&2:
                continue
            if not self.elf.get_section(section['sh_info'])['sh_flags']&2:
                continue
            require(section.is_RELA(), 'expected retained ELF64 RELA records')
            symbols = self.elf.get_section(section['sh_link'])
            for rel in section.iter_relocations():
                sym = symbols.get_symbol(rel['r_info_sym'])
                if isinstance(sym['st_shndx'],int):
                    key = rel['r_offset'],rel['r_info_type']
                    require(key not in self.retained, 'ambiguous retained ELF64 relocation')
                    self.retained[key] = sym['st_value']+rel['r_addend']

    @staticmethod
    def in_got(address,section,prefix):
        return (section is not None and section['sh_addr']+prefix <= address
                and address+8 <= section['sh_addr']+section['sh_size'])

    def slot_binding(self,slot,target,name):
        require(self.in_got(slot,self.got,0) and self.protection(slot,8,'.got') == 6,
                'ELF64 GOT slot is outside protected data')
        expected = (LoaderRelocation(self.rel_got,name,0) if target is None else
                    LoaderRelocation(self.rel_base,'',target))
        require(self.dynamic.get(slot) == expected, f'ELF64 GOT resolves a different symbol for {name}')

    def import_plt(self,address,name):
        if not self.arm and self.plt_got is not None:
            offset = address-self.plt_got['sh_addr']
            if 0 <= offset <= self.plt_got['sh_size']-8:
                require(offset%8 == 0, f'x86-64 PLT GOT entry is unaligned for {name}')
                raw = self.bytes(address,8,5)
                require(raw[:2] == b'\xff\x25', 'unmodeled x86-64 PLT GOT instruction')
                self.slot_binding(address+6+signed(word(raw[2:6]),32),None,name)
                return
        prefix = 32 if self.arm else 16
        require(self.plt is not None and prefix <= address-self.plt['sh_addr'] <= self.plt['sh_size']-16
                and (address-self.plt['sh_addr'])%16 == 0, f'ELF64 PLT entry is outside .plt for {name}')
        raw = self.bytes(address,16,5)
        if self.arm:
            adrp,ldr,add,branch = (word(raw[i:i+4]) for i in range(0,16,4))
            require(adrp&0x9f00001f == 0x90000010 and ldr&0xffc003ff == 0xf9400211
                    and add&0xffc003ff == 0x91000210 and branch == 0xd61f0220
                    and (ldr >> 10)&0xfff == ((add >> 10)&0xfff)//8
                    and ((add >> 10)&0xfff)%8 == 0, 'unmodeled AArch64 PLT instruction')
            slot = (address&~4095)+4096*adr_imm(adrp)+((add >> 10)&0xfff)
        else:
            require(raw[:2] == b'\xff\x25', 'unmodeled x86-64 PLT instruction')
            slot = address+6+signed(word(raw[2:6]),32)
        require(self.in_got(slot,self.got_plt,24) and self.protection(slot,8,'.got.plt') == 6
                and self.dynamic.get(slot) == LoaderRelocation(self.rel_plt,name,0),
                f'ELF64 PLT resolves a different import for {name}')


class Correspondence64(Correspondence):
    def __init__(self,source,image):
        super().__init__(source,image)
        self.merge_addresses = {}

    def target64(self,symbol,addend,place,kind,skip=0):
        index = symbol['st_shndx']
        if isinstance(index,int):
            section = self.source.elf.get_section(index)
            if section['sh_flags']&0x10 and section.name not in self.source.layout:
                require((place,kind) in self.image.retained, 'linked merge reference lacks a retained relocation')
                address = self.image.retained[place,kind]
                value = symbol['st_value']+addend+skip
                require(0 <= value < section['sh_size'] and section['sh_entsize'] > 0,
                        'invalid ELF64 merge reference')
                if section['sh_flags']&0x20:
                    offset = value-(section.data().rfind(b'\0',0,value)+1)
                else:
                    offset = value%section['sh_entsize']
                self.check_merged(section,index,symbol,addend+skip-offset,address+skip-offset)
                key = index,symbol['st_value']+addend+skip
                require(self.merge_addresses.setdefault(key,address+skip) == address+skip,
                        'split ELF64 instruction relocations select different merged data')
                return address,None
        base,index = self.target(symbol)
        return (None,None) if base is None else (base+addend,index)

    def reference(self,symbol,addend,place,kind,skip=0):
        target,index = self.target64(symbol,addend,place,kind,skip)
        if index is not None and not self.source.elf.get_section(index)['sh_flags']&4:
            self.check_section(index)
        return target

    def got_for(self,symbol):
        target,index = self.target(symbol)
        if index is not None and not self.source.elf.get_section(index)['sh_flags']&4:
            self.check_section(index)
        if target is None:
            self.imports.add(symbol.name)
        return target

    def absolute(self,place,symbol,addend,kind,flags):
        require(flags == 6, 'ELF64 absolute pointer is outside writable loader data')
        target = self.reference(symbol,addend,place,kind)
        if target is None:
            self.imports.add(symbol.name)
            expected = LoaderRelocation(self.image.rel_abs,symbol.name,addend)
        else:
            expected = LoaderRelocation(self.image.rel_base,'',target)
        require(self.image.dynamic.get(place) == expected, 'ELF64 loader resolves a different data pointer')

    def intel_patch(self,place,kind,symbol,addend,actual,flags):
        if kind == 1:
            self.absolute(place,symbol,addend,kind,flags)
            return
        if kind == 9:
            slot = place+signed(actual,32)-addend
            self.image.slot_binding(slot,self.got_for(symbol),symbol.name)
            return
        require(kind in (2,4), f'unmodeled x86-64 static relocation {kind}')
        target = self.reference(symbol,addend,place,kind,skip=4 if flags == 5 else 0)
        if target is None:
            require(addend == -4, 'unexpected x86-64 PLT addend')
            self.image.import_plt(place+4+signed(actual,32),symbol.name)
            self.imports.add(symbol.name)
            return
        require(fits(target-place,32) and signed(actual,32) == target-place,
                'wrong linked x86-64 relative relocation')

    def arm_patch(self,place,kind,symbol,addend,original,actual,flags):
        if kind == 257:
            self.absolute(place,symbol,addend,kind,flags)
            return
        targets = None
        if kind in (311,312):
            require(addend == 0, 'unexpected AArch64 GOT addend')
            target = self.got_for(symbol)
            entry = (LoaderRelocation(self.image.rel_got,symbol.name,0) if target is None else
                     LoaderRelocation(self.image.rel_base,'',target))
            slots = self.image.gots[entry]
            require(len(slots) == 1, 'missing or ambiguous linked AArch64 GOT slot')
            targets = slots[0]
            self.image.slot_binding(targets,target,symbol.name)
        else:
            targets = self.reference(symbol,addend,place,kind)
        if kind in (282,283):
            require(original >> 26 == (0b100101 if kind == 283 else 0b000101),
                    'AArch64 branch relocation does not select its original instruction')
            if targets is None:
                require(addend == 0 and actual >> 26 == original >> 26, 'wrong AArch64 PLT branch encoding')
                self.image.import_plt(place+4*signed(actual,26),symbol.name)
                self.imports.add(symbol.name)
                return
            delta = targets-place
            require(delta%4 == 0 and fits(delta//4,26), 'AArch64 branch target lies out of range')
            mask,bits = (1 << 26)-1,(delta//4)&((1 << 26)-1)
        elif kind in (274,275,311):
            require(targets is not None, 'unresolved AArch64 address instruction')
            delta = targets-place if kind == 274 else (targets >> 12)-(place >> 12)
            require(fits(delta,21), 'AArch64 address instruction lies out of range')
            mask,bits = 0x60ffffe0,adr_bits(delta)
        elif kind in (277,278,284,285,286,299,312):
            require(targets is not None, 'unresolved AArch64 low-address instruction')
            scale = {277:1,278:1,284:2,285:4,286:8,299:16,312:8}[kind]
            offset = targets&4095
            require(offset%scale == 0, 'unaligned AArch64 low-address relocation')
            mask,bits = 0x003ffc00,(offset//scale) << 10
        elif kind == 261:
            require(targets is not None and fits(targets-place,32), 'unresolved AArch64 PREL32')
            mask,bits = MAX32,(targets-place)&MAX32
        else:
            raise ValueError(f'unmodeled AArch64 static relocation {kind}')
        require(actual == ((original&~mask)|bits),'wrong linked AArch64 instruction or relative relocation')

    def check_section(self,index):
        if index in self.checked:
            return
        self.checked.add(index)
        section = self.source.elf.get_section(index)
        address = self.section_address(index)
        original = section.data()
        flags = (5 if section['sh_flags']&4 else
                 6 if section['sh_flags']&1 and not section.name.startswith('.data.rel.ro') else
                 self.image.protection(address,len(original),section.name))
        actual = (self.image.zero_fill(address,len(original)) if section['sh_type'] == 'SHT_NOBITS'
                  else self.image.bytes(address,len(original),flags))
        last = 0
        data_patches = set()
        for rel in sorted(self.source.relocations[index],key=lambda r:r['r_offset']):
            at,kind,addend = (rel[k] for k in ('r_offset','r_info_type','r_addend'))
            size = 8 if kind == (257 if self.image.arm else 1) else 4
            require(last <= at and at+size <= len(original), 'malformed or overlapping ELF64 static relocation')
            require(original[last:at] == actual[last:at], f'linked bytes differ in {section.name}')
            symbol = self.source.symbols[rel['r_info_sym']]
            expected_value,linked_value = word(original[at:at+size]),word(actual[at:at+size])
            try:
                if self.image.arm:
                    self.arm_patch(address+at,kind,symbol,addend,expected_value,linked_value,flags)
                else:
                    self.intel_patch(address+at,kind,symbol,addend,linked_value,flags)
            except ValueError as error:
                name = symbol.name or (self.source.elf.get_section(symbol['st_shndx']).name
                                       if isinstance(symbol['st_shndx'],int) else '<unnamed>')
                raise ValueError(f'{section.name}+{at:#x} -> {name}: {error}') from error
            self.patched += 1
            if size == 8:
                data_patches.add(address+at)
            last = at+size
        require(original[last:] == actual[last:], f'linked bytes differ in {section.name}')
        for field in self.image.dynamic:
            if field < address+len(original) and address < field+8:
                require(field in data_patches, f'unexpected ELF64 loader write in {section.name}')


def select_roots(source,target,llvm):
    select = runpy.run_path(str(SCRIPTS/'check-cache-sort-partition.py'))['check']
    callers,initializers,callbacks = {},{},{}
    backend = select(target,llvm,callbacks,initializers,callers)
    require(len(callers) == 12 and len(initializers) == 3 and len(callbacks) == 6,
            'unexpected ELF64 signing and publication proof roots')
    names = callers.keys()|initializers.keys()|callbacks.keys()
    arm = target.startswith('aarch64-')
    markers = COMMON_ROOTS+(ARM_ROOTS if arm else INTEL_ROOTS)
    for marker in markers:
        functions = [s.name for s in source.symbols if marker in s.name and s['st_info']['type'] == 'STT_FUNC'
                     and isinstance(s['st_shndx'],int)]
        require(len(functions) == (3 if '4simd' in marker else 1), f'unexpected ELF64 proof root {marker}')
        names.update(functions)
    return names,backend


def verify(target,signer,stdlib,llvm,helper_paths,image,layout):
    arm = target.startswith('aarch64-')
    linked = Image64(image,arm)
    source = Input64(signer,placements(layout,signer),arm)
    names,backend = select_roots(source,target,llvm)
    studies = [(Correspondence64(source,linked),COMMON['named_functions'](source,names))]
    helper_names = set()
    feature_checked = False
    for path in (stdlib,*helper_paths):
        item = Input64(path,placements(layout,path),arm)
        roots = [backend] if path == stdlib else [s.name for s in item.symbols
                 if s.name in HELPERS and isinstance(s['st_shndx'],int)]
        correspondence = Correspondence64(item,linked)
        if path != stdlib and not roots:
            feature, = (sym for sym in item.symbols if sym.name == ARM_FEATURE
                        and isinstance(sym['st_shndx'],int))
            _,index = correspondence.target(feature)
            require(not feature_checked and feature['st_size'] == 1
                    and item.elf.get_section(index)['sh_type'] == 'SHT_NOBITS',
                    'unexpected AArch64 LSE feature storage')
            correspondence.check_section(index)
            feature_checked = True
        elif path != stdlib:
            new, = roots
            require(new not in helper_names, 'duplicate AArch64 helper input')
            helper_names.add(new)
        studies.append((correspondence,COMMON['named_functions'](item,roots)))
    require(helper_names == (set(HELPERS) if arm else set()), 'missing or unexpected AArch64 atomic helpers')
    require(feature_checked == arm, 'missing or unexpected AArch64 LSE feature storage')
    for correspondence,functions in studies:
        COMMON['check_functions'](correspondence,functions)
    count = sum(len(roots) for _,roots in studies)
    fields = sum(c.patched for c,_ in studies)
    regions = sum(len(c.checked)-len(roots)+len(c.merged) for c,roots in studies)
    imports = set().union(*(c.imports for c,_ in studies))
    print(f'{target}: checked {count} linked bodies, {fields} relocation fields, '
          f'{regions} data regions and {len(imports)} named loader imports')
    print(f'{target}: linked image SHA-256 {hashlib.sha256(linked.raw).hexdigest()}')


def check_arithmetic():
    facade = runpy.run_path(str(SCRIPTS/'check-platform-facade.py'))
    module = 'Parallel.LinkedElf64'
    facade['run'](['lake','build',module],SCRIPTS.parent/'lean-hw')
    facade['audit_theorems'](module,[
        f'{module}.{name}' for name in ('rip_relative','arm_relative','arm_page','arm_scaled_low')
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('target',choices=('x86_64-unknown-linux-gnu','aarch64-unknown-linux-gnu'))
    parser.add_argument('signer',type=Path)
    parser.add_argument('--stdlib',required=True,type=Path)
    parser.add_argument('--llvm',required=True,type=Path)
    parser.add_argument('--helper',action='append',type=Path,default=[],
                        help='AArch64 atomic or feature object, required with a supplied AArch64 image')
    parser.add_argument('--image',type=Path)
    parser.add_argument('--map',type=Path)
    parser.add_argument('--linker',type=Path)
    args = parser.parse_args()
    signer,stdlib = args.signer.resolve(),args.stdlib.resolve()
    helpers = [p.resolve() for p in args.helper]
    if args.image or args.map:
        if not (args.image and args.map):
            parser.error('supply both --image and --map')
        verify(args.target,signer,stdlib,args.llvm,helpers,args.image,args.map)
        check_arithmetic()
        return
    sysroot = Path(subprocess.check_output(['rustc','+nightly-2026-09-17','--print','sysroot'],text=True).strip())
    host_bin, = (sysroot/'lib/rustlib').glob('*/bin/rust-lld')
    linker = args.linker or host_bin
    with tempfile.TemporaryDirectory(prefix='signing-elf64-') as temp:
        folder = Path(temp)
        if args.target.startswith('aarch64-') and not helpers:
            extract = runpy.run_path(str(SCRIPTS/'parallel-proof/publication_aarch64.py'))['linux_helpers']
            extract(sysroot,host_bin.parents[1].name,folder,HELPERS)
            helpers = sorted(folder.glob('*-lse_*.o'))
            archive, = (sysroot/'lib/rustlib/aarch64-unknown-linux-gnu/lib').glob(
                'libcompiler_builtins-*.rlib')
            ar = host_bin.with_name('llvm-ar')
            members = subprocess.check_output([ar,'t',archive],text=True).splitlines()
            member, = (name for name in members if name.endswith('-aarch64.o'))
            feature = folder/member
            feature.write_bytes(subprocess.check_output([ar,'p',archive,member]))
            helpers.append(feature)
        image,layout = folder/'signer.so',folder/'signer.map'
        page = 65536 if args.target.startswith('aarch64-') else 4096
        subprocess.run([linker,'-flavor','gnu','-shared','-Bsymbolic','--no-relax','--emit-relocs',
                        '-z','now','-z','relro','-z',f'max-page-size={page}',
                        '-z',f'common-page-size={page}',f'-Map={layout}',
                        signer,stdlib,*helpers,'-o',image],check=True)
        verify(args.target,signer,stdlib,args.llvm,helpers,image,layout)
    check_arithmetic()


if __name__ == '__main__':
    main()
