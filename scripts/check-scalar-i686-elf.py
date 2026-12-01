#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.10"
# dependencies = ["pyelftools==0.32"]
# ///
"""Bind checked i686 signing and runtime bodies to a linked ELF shared image."""

import argparse
from collections import defaultdict
import hashlib
from io import BytesIO
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

from elftools.elf.elffile import ELFFile
from elftools.elf.relocation import RelocationSection


ROOT = Path(__file__).resolve().parent
ELF = runpy.run_path(str(ROOT / 'check-keccak-elf.py'))
mapped, require = ELF['mapped'], ELF['require']
MARKERS = {
    '7prehash21keccak_f1600_portable': 1, '6Sponge6absorb': 1, '6Sponge6finish': 1,
    'spec_from_elemAhj10_': 1, '5cache9shake_ops18fors_node_portable': 3, '5cache9shake_ops9xmss_node': 3,
    '5cache9shake_ops20wots_pk_gen_portable': 3, '5cache9shake_ops10wots_chain': 3,
    '5cache9shake_ops15build_xmss_tree': 3, '21lookup_or_populate_d2': 3,
    '4pool17available_threads0E0zEB1y_': 1,
    '4pool17available_threads0E0zE0E0': 2,
}
# ELF32 i386 relocation numbers, as carried by e_machine=EM_386 objects.
ABS32, PC32, GOT32, PLT32, GLOB_DAT, JMP_SLOT, RELATIVE, GOTOFF, GOTPC = 1,2,3,4,6,7,8,9,10
TLS_DTPMOD32 = 35
WORD = 4
MASK = 2**32-1


class Input:
    machine, elfclass = 'EM_386',32

    def __init__(self, path, layout):
        self.path = path
        self.elf = ELFFile(BytesIO(path.read_bytes()))
        require(self.elf.elfclass == self.elfclass and self.elf.little_endian
                and self.elf['e_machine'] == self.machine and self.elf['e_type'] == 'ET_REL',
                f'expected an ELF{self.elfclass} {self.machine} relocatable input')
        self.layout = layout
        self.symbols = list(self.elf.get_section_by_name('.symtab').iter_symbols())
        self.relocations = defaultdict(list)
        for section in self.elf.iter_sections():
            if isinstance(section, RelocationSection):
                require(section.is_RELA() == (self.elfclass == 64), 'unexpected ELF relocation addend format')
                self.relocations[section['sh_info']].extend(section.iter_relocations())


def placements(layout, object_path):
    result = {}
    resolved = {}
    expected = object_path.resolve()
    pattern = re.compile(r'^\s*([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)\s+\d+\s+'
                         r'(.+):\(([^()]*)\)$')
    for line in layout.read_text().splitlines():
        match = pattern.fullmatch(line)
        if match:
            address, size, origin, name = match.groups()
            if origin.startswith('<'):
                continue
            if origin not in resolved:
                resolved[origin] = Path(origin).resolve()
            if resolved[origin] != expected:
                continue
            require(name not in result, f'ambiguous linker placement for {name}')
            result[name] = int(address,16),int(size,16)
    require(result, f'linker map omits {object_path}')
    return result


class Image:
    page_size = 4096

    def read_loader(self, path, machine, elfclass, syment):
        self.raw = path.read_bytes()
        self.elf = ELFFile(BytesIO(self.raw))
        require(self.elf.elfclass == elfclass and self.elf.little_endian
                and self.elf['e_machine'] == machine and self.elf['e_type'] == 'ET_DYN',
                f'expected an ELF{elfclass} {machine} shared image')
        self.loads = list(self.elf.iter_segments('PT_LOAD'))
        for segment in self.loads:
            require(segment['p_vaddr']%self.page_size == segment['p_offset']%self.page_size
                    and segment['p_filesz'] <= segment['p_memsz']
                    and segment['p_vaddr']+segment['p_memsz'] <= 2**elfclass
                    and segment['p_offset']+segment['p_filesz'] <= len(self.raw)
                    and segment['p_flags'] in (4,5,6), 'invalid ELF load segment')
        self.relro = list(self.elf.iter_segments('PT_GNU_RELRO'))
        (dynamic,) = self.elf.iter_segments('PT_DYNAMIC')
        loaded = mapped(self.raw,self.loads,dynamic['p_vaddr'],dynamic['p_filesz'],6,self.page_size)
        require(loaded.offset == dynamic['p_offset'], 'PT_DYNAMIC does not describe its loaded bytes')
        entries = list(dynamic.iter_tags())
        tags = {t.entry.d_tag:t.entry.d_val for t in entries}
        require(len(tags) == len(entries), 'duplicate ELF dynamic tag')
        require('DT_TEXTREL' not in tags and not tags.get('DT_FLAGS',0)&4
                and (tags.get('DT_FLAGS',0)&8 or tags.get('DT_FLAGS_1',0)&1),
                'expected an eagerly bound ELF image without text relocations')
        dynsym = self.elf.get_section_by_name('.dynsym')
        dynstr = self.elf.get_section(dynsym['sh_link'])
        require((tags.get('DT_SYMTAB'), tags.get('DT_STRTAB'), tags.get('DT_SYMENT'), tags.get('DT_STRSZ'))
                == (dynsym['sh_addr'],dynstr['sh_addr'],syment,dynstr['sh_size']) and dynsym['sh_entsize'] == syment,
                'dynamic symbol metadata disagrees with loader addresses')
        for section in (dynsym,dynstr):
            region = mapped(self.raw,self.loads,section['sh_addr'],section['sh_size'],4,self.page_size)
            require(region.offset == section['sh_offset'], 'dynamic symbol table is not file-backed')
        self.symbols = defaultdict(list)
        for sym in self.elf.get_section_by_name('.symtab').iter_symbols():
            if sym.name and isinstance(sym['st_shndx'],int):
                self.symbols[sym.name].append(sym)
        self.plt = self.elf.get_section_by_name('.plt')
        return dynamic,tags,dynsym

    def __init__(self, path):
        dynamic,tags,dynsym = self.read_loader(path,'EM_386',32,16)
        tables = dynamic.get_relocation_tables()
        require(set(tables) <= {'REL','JMPREL'}, 'unsupported dynamic i686 relocation table')
        require(tags.get('DT_RELENT') == 8 and tags.get('DT_PLTREL') == 17,
                'unexpected i686 dynamic relocation entry format')
        self.dynamic = {}
        for table,relocations in tables.items():
            address_key,size_key = ('DT_REL','DT_RELSZ') if table == 'REL' else ('DT_JMPREL','DT_PLTRELSZ')
            raw = self.bytes(tags[address_key],tags[size_key],4)
            sequence = list(relocations.iter_relocations())
            require(len(raw) == len(sequence)*8, 'i686 loader relocation table size mismatch')
            relative_prefix = tags.get('DT_RELCOUNT',0) if table == 'REL' else 0
            require(relative_prefix <= len(sequence), 'i686 RELCOUNT exceeds its loader relocation table')
            for i,relocation in enumerate(sequence):
                address, kind = relocation['r_offset'],relocation['r_info_type']
                symbol = relocation['r_info_sym']
                record = raw[8*i:8*i+8]
                require(int.from_bytes(record[:4],'little') == address
                        and int.from_bytes(record[4:],'little') == (symbol << 8)|kind,
                        'i686 parsed relocation does not match the loaded entry')
                require(kind in ((JMP_SLOT,) if table == 'JMPREL' else (ABS32,GLOB_DAT,RELATIVE,TLS_DTPMOD32)),
                        'unsupported dynamic i686 relocation')
                require(address % WORD == 0 and address not in self.dynamic,
                        'overlapping or unaligned dynamic i686 relocation')
                self.bytes(address,WORD,6)
                require((kind != RELATIVE or symbol == 0) and (i >= relative_prefix or kind == RELATIVE),
                        'invalid i686 relative loader relocation or RELCOUNT prefix')
                require(symbol < dynsym.num_symbols(), 'i686 loader relocation names an out-of-range symbol')
                entry = dynsym.get_symbol(symbol)
                self.dynamic[address] = kind,entry.name
                if kind == JMP_SLOT:
                    require(entry['st_shndx'] == 'SHN_UNDEF' and entry.name,
                            'unexpected local binding in i686 PLT')
        self.got = self.symbol('_GLOBAL_OFFSET_TABLE_')['st_value']
        self.got_plt = self.elf.get_section_by_name('.got.plt')
        require(self.got_plt is not None and self.got == self.got_plt['sh_addr'] == tags.get('DT_PLTGOT'),
                'invalid i686 GOT base')
        self.bytes(self.got,12,6)

    def symbol(self, name):
        require(len(self.symbols[name]) == 1, f'missing or ambiguous linked symbol {name}')
        return self.symbols[name][0]

    def bytes(self, address, size, permissions):
        return mapped(self.raw,self.loads,address,size,permissions,self.page_size).data

    def word(self, address, permissions):
        return int.from_bytes(self.bytes(address,WORD,permissions),'little')

    def zero_fill(self, address, size):
        mask = self.page_size-1
        candidates = [p for p in self.loads if (p['p_vaddr']&~mask) < address+size
                      and address < ((p['p_vaddr']+p['p_memsz']+mask)&~mask)]
        require(size > 0 and len(candidates) == 1, 'ambiguous i686 zero-fill range')
        (segment,) = candidates
        require(segment['p_flags'] == 6 and segment['p_vaddr']+segment['p_filesz'] <= address
                and address+size <= segment['p_vaddr']+segment['p_memsz'],
                'i686 mutable zero initialization is outside a zero-fill mapping')
        return bytes(size)

    def protection(self, address, size, name):
        if any(p['p_flags'] == 4 and p['p_vaddr'] <= address
               and address+size <= p['p_vaddr']+p['p_filesz'] for p in self.loads):
            return 4
        # GNU RELRO only covers complete pages at the upper end.
        require(any(p['p_vaddr'] <= address and address+size <= (p['p_vaddr']+p['p_memsz'])&~(self.page_size-1)
                    for p in self.relro), f'linked constant data lies outside a read-only or RELRO mapping: {name}')
        return 6

    def import_plt(self, address, name):
        require(self.plt is not None and 16 <= address-self.plt['sh_addr'] < self.plt['sh_size']
                and (address-self.plt['sh_addr'])%16 == 0, f'invalid PLT entry for {name}')
        stub = self.bytes(address,16,5)
        require(stub[:2] == b'\xff\xa3', f'unmodeled i686 PLT instruction for {name}')
        got_slot = (self.got+int.from_bytes(stub[2:6],'little',signed=True))&MASK
        require(self.got+12 <= got_slot <= self.got+self.got_plt['sh_size']-WORD
                and self.protection(got_slot,WORD,'.got.plt') == 6
                and self.dynamic.get(got_slot) == (JMP_SLOT,name),
                f'PLT resolves a different import for {name}')


class Correspondence:
    def __init__(self, source, image):
        self.source,self.image = source,image
        self.checked = set()
        self.merged = set()
        self.imports = set()
        self.patched = 0

    def section_address(self,index):
        section = self.source.elf.get_section(index)
        require(section.name in self.source.layout, f'missing placement for input section {section.name}')
        address,size = self.source.layout[section.name]
        require(size == section['sh_size'], f'linked section size differs for {section.name}')
        return address

    def target(self, symbol):
        index = symbol['st_shndx']
        if not isinstance(index,int):
            require(index == 'SHN_UNDEF' and symbol.name, 'unsupported absolute i686 relocation symbol')
            if self.image.symbols[symbol.name]:
                return self.image.symbol(symbol.name)['st_value'],None
            return None,None
        section = self.source.elf.get_section(index)
        value = symbol['st_value']
        require(0 <= value <= section['sh_size'], 'invalid i686 input symbol offset')
        if section.name in self.source.layout:
            address = self.section_address(index)+value
            if symbol.name and self.image.symbols[symbol.name]:
                require(self.image.symbol(symbol.name)['st_value'] == address,
                        f'linker map disagrees with the linked target {symbol.name}')
            return address,index
        raise ValueError(f'missing linked placement for {section.name}')

    def check_merged(self, section, index, symbol, addend, address):
        # SHF_MERGE data may lose its input section placement. Use its retained
        # symbol when available, and independently check the exact merge unit.
        value = symbol['st_value']+addend
        require(0 <= value < section['sh_size'], 'invalid merged constant reference')
        if symbol.name and self.image.symbols[symbol.name] and not addend:
            require(self.image.symbol(symbol.name)['st_value'] == address,
                    'merged constant relocation disagrees with its linked symbol')
        extent = section['sh_entsize']
        if section['sh_flags']&0x20:
            end = section.data().index(0,value)
            extent = end-value+1
        expected = section.data()[value:value+extent]
        require(extent > 0 and len(expected) == extent and not self.source.relocations[index]
                and address%section['sh_addralign'] == value%section['sh_addralign'],
                'unsupported merged input data')
        require(self.image.bytes(address,extent,4) == expected,
                f'linked merged constant differs for {symbol.name or section.name}')
        self.merged.add((address,extent))

    def patch(self, address, addend, actual, relocation, flags):
        kind = relocation['r_info_type']
        symbol = self.source.symbols[relocation['r_info_sym']]
        self.patched += 1
        section_index = symbol['st_shndx']
        if isinstance(section_index,int):
            section = self.source.elf.get_section(section_index)
            if section['sh_flags']&0x10 and section.name not in self.source.layout:
                require(kind in (GOTOFF,ABS32), 'unsupported relocation to merged constant')
                if kind == ABS32:
                    require(flags == 6 and self.image.dynamic.get(address) == (RELATIVE,''),
                            'merged constant pointer lacks a relative loader relocation')
                destination = (actual+self.image.got)&MASK if kind == GOTOFF else actual
                self.check_merged(section,section_index,symbol,addend,destination)
                return
        target,index = ((self.image.got,None) if kind == GOTPC else self.target(symbol))
        if kind == GOTPC:
            require(symbol.name == '_GLOBAL_OFFSET_TABLE_', 'unexpected i686 GOTPC symbol')
            expected = self.image.got+addend-address
        elif kind == GOTOFF:
            require(target is not None, 'unresolved i686 GOTOFF symbol')
            expected = target+addend-self.image.got
            if index is not None and not self.source.elf.get_section(index)['sh_flags']&4:
                self.check_section(index)
        elif kind in (PC32,PLT32):
            if target is None:
                require(kind == PLT32 and addend == -4, 'unsupported i686 external relative reference')
                self.image.import_plt((address+4+actual)&MASK,symbol.name)
                self.imports.add(symbol.name)
                return
            expected = target+addend-address
            self.image.bytes(target,1,5)
        elif kind == GOT32:
            slot = (self.image.got+actual-addend)&MASK
            got = self.image.elf.get_section_by_name('.got')
            require(got is not None and got['sh_addr'] <= slot <= got['sh_addr']+got['sh_size']-WORD,
                    'i686 GOT32 relocation does not address a GOT entry')
            if target is None:
                require(self.image.dynamic.get(slot) == (GLOB_DAT,symbol.name),
                        'i686 GOT32 resolves a different loader import')
                self.imports.add(symbol.name)
            else:
                require(self.image.dynamic.get(slot) == (RELATIVE,'') and self.image.word(slot,6) == target,
                        'i686 GOT32 resolves a different local address')
                if index is not None and not self.source.elf.get_section(index)['sh_flags']&4:
                    self.check_section(index)
            return
        elif kind == ABS32 and flags == 6:
            if target is None:
                require(self.image.dynamic.get(address) == (ABS32,symbol.name),
                        'linked external pointer has a different loader binding')
                self.imports.add(symbol.name)
                expected = addend
            else:
                require(self.image.dynamic.get(address) == (RELATIVE,''),
                        'linked local pointer lacks a relative loader relocation')
                expected = target+addend
                if index is not None and not self.source.elf.get_section(index)['sh_flags']&4:
                    self.check_section(index)
        else:
            raise ValueError(f'unmodeled i686 static relocation {kind} for {symbol.name}')
        label = symbol.name or self.source.elf.get_section(symbol['st_shndx']).name
        require(actual == expected&MASK, f'wrong linked relocation for {label} at {address:#x}')

    def check_section(self,index):
        if index in self.checked:
            return
        self.checked.add(index)
        section = self.source.elf.get_section(index)
        address = self.section_address(index)
        expected = section.data()
        if section['sh_flags']&4:
            flags = 5
        elif not section['sh_flags']&1 or section.name.startswith('.data.rel.ro'):
            flags = self.image.protection(address,len(expected),section.name)
        else:
            flags = 6
        if section['sh_type'] == 'SHT_NOBITS':
            require(flags == 6, 'i686 zero-fill section is not writable')
            actual = self.image.zero_fill(address,len(expected))
        else:
            actual = self.image.bytes(address,len(expected),flags)
        last = 0
        data_patches = set()
        for relocation in sorted(self.source.relocations[index],key=lambda r:r['r_offset']):
            at = relocation['r_offset']
            require(last <= at and at+WORD <= len(expected), 'overlapping or malformed static i686 relocation')
            require(actual[last:at] == expected[last:at], f'linked bytes differ in {section.name}')
            addend = int.from_bytes(expected[at:at+WORD],'little',signed=True)
            value = int.from_bytes(actual[at:at+WORD],'little')
            self.patch(address+at,addend,value,relocation,flags)
            if relocation['r_info_type'] == ABS32:
                data_patches.add(address+at)
            last = at+WORD
        require(actual[last:] == expected[last:], f'linked bytes differ in {section.name}')
        for field in self.image.dynamic:
            if field < address+len(expected) and address < field+WORD:
                require(field in data_patches, f'unexpected loader write in {section.name}')


def scalar_functions(source):
    result = []
    for marker,count in MARKERS.items():
        functions = [sym for sym in source.symbols
                     if marker in sym.name and sym['st_info']['type'] == 'STT_FUNC'
                     and isinstance(sym['st_shndx'],int)]
        require(len(functions) == count, f'wrong input function count for {marker}')
        result.extend(functions)
    closures = [sym for sym in source.symbols
                if '9shake_ops21build_leaves_parallelKj' in sym.name
                and (sym.name.startswith('_RNC') or '5claim10trampoline' in sym.name)
                and sym['st_info']['type'] == 'STT_FUNC' and isinstance(sym['st_shndx'],int)]
    require(len(closures) == 6, 'wrong input function count for i686 SHAKE builder closures')
    result.extend(closures)
    transfers = [sym for sym in source.symbols
                 if sym.name.startswith(('_RNC','_RNS')) and '3vec3VecAhj10_EE10initialize' in sym.name
                 and '10try_insert0E' in sym.name and sym['st_info']['type'] == 'STT_FUNC'
                 and isinstance(sym['st_shndx'],int)]
    require(len(transfers) == 2, 'wrong input function count for i686 Vec slot callbacks')
    result.extend(transfers)
    guards = [sym for sym in source.symbols if '9PoolGuard' in sym.name and sym.name.endswith('4Drop4drop')
              and sym['st_info']['type'] == 'STT_FUNC' and isinstance(sym['st_shndx'],int)]
    require(len(guards) == 1, 'wrong input function count for the i686 join guard')
    result.extend(guards)
    iterator_drops = [sym for sym in source.symbols if sym.name.startswith('_R') and '9drop_glue' in sym.name
                      and all(marker in sym.name for marker in ('9Enumerate','8IntoIter','8OnceLock'))
                      and any(f'3VecAhj{width:x}_' in sym.name for width in (16,24,32))
                      and sym['st_info']['type'] == 'STT_FUNC' and isinstance(sym['st_shndx'],int)]
    require(len(iterator_drops) == 3, 'wrong input function count for the i686 chunk iterator destructors')
    result.extend(iterator_drops)
    vector_drops = [sym for sym in source.symbols if sym.name.startswith('_RI') and '9drop_glue' in sym.name
                    and '3vec3VecINt' in sym.name and any(f'8OnceLockIBC_Ahj{width:x}_' in sym.name
                                                        for width in (16,24,32))
                    and sym['st_info']['type'] == 'STT_FUNC' and isinstance(sym['st_shndx'],int)]
    require(len(vector_drops) == 3, 'wrong input function count for the i686 chunk Vec destructors')
    result.extend(vector_drops)
    cell_drops = [sym for sym in source.symbols if sym.name.startswith('_RI') and '9drop_glueINtNtNtCs' in sym.name
                  and '8OnceLockINt' in sym.name and any(f'3VecAhj{width:x}_' in sym.name for width in (16,24,32))
                  and sym['st_info']['type'] == 'STT_FUNC' and isinstance(sym['st_shndx'],int)]
    require(len(cell_drops) == 3, 'wrong input function count for the i686 extracted cell destructors')
    result.extend(cell_drops)
    workers = [sym for sym in source.symbols if '28___rust_begin_short_backtraceNCNCNv' in sym.name
               and '4pool14ensure_workers00uE' in sym.name and sym['st_info']['type'] == 'STT_FUNC'
               and isinstance(sym['st_shndx'],int)]
    require(len(workers) == 1, 'wrong input function count for the i686 worker')
    result.extend(workers)
    for suffix in ('4pool14run_worker_job','4pool18scrub_worker_stack'):
        runners = [sym for sym in source.symbols if sym.name.endswith(suffix)
                   and sym['st_info']['type'] == 'STT_FUNC' and isinstance(sym['st_shndx'],int)]
        require(len(runners) == 1, f'wrong input function count for {suffix}')
        result.extend(runners)
    for width in (16,24,32):
        marker = f'3vec3VecAhj{width:x}_EE10initialize'
        initializers = [sym for sym in source.symbols
                        if sym.name.startswith('_RI') and marker in sym.name and '10try_insert0E' in sym.name
                        and sym['st_info']['type'] == 'STT_FUNC' and isinstance(sym['st_shndx'],int)]
        require(len(initializers) == 1, f'wrong input function count for i686 width-{width} chunk initializer')
        result.extend(initializers)
    return result


def named_functions(source,names):
    result = []
    for name in sorted(names):
        functions = [sym for sym in source.symbols if sym.name == name and sym['st_info']['type'] == 'STT_FUNC'
                     and isinstance(sym['st_shndx'],int)]
        require(len(functions) == 1, f'missing or ambiguous i686 input function {name}')
        result.extend(functions)
    return result


def check_functions(correspondence,functions):
    source,image = correspondence.source,correspondence.image
    for fun in functions:
        index = fun['st_shndx']
        source_code = source.elf.get_section(index)
        linked = image.symbol(fun.name)
        require(fun['st_value'] == 0 and fun['st_size'] == source_code['sh_size']
                and linked['st_value'] == correspondence.section_address(index)
                and linked['st_info']['type'] == 'STT_FUNC' and linked['st_size'] == fun['st_size'],
                f'linked function extent differs for {fun.name}')
        correspondence.check_section(index)


def check_scalar_unwind(correspondence,functions):
    source,image = correspondence.source,correspondence.image
    source_index = source.elf.get_section_index('.eh_frame')
    original = source.elf.get_section(source_index).data()
    section = image.elf.get_section_by_name('.eh_frame')
    base = section['sh_addr']
    linked = image.bytes(base,section['sh_size'],4)
    require(section.data() == linked, 'i686 linked EH frame differs from its read-only mapping')

    def word(raw,at,*,signed=False):
        require(0 <= at <= len(raw)-4, 'i686 EH frame has an out-of-range word')
        return int.from_bytes(raw[at:at+4],'little',signed=signed)

    def record(raw,at):
        size = 4+word(raw,at)
        require(8 <= size <= len(raw)-at and size%4 == 0, 'malformed i686 EH frame record')
        return raw[at:at+size]

    locations = {}
    at = 0
    while at+4 <= len(linked) and word(linked,at):
        encoded = record(linked,at)
        if word(encoded,4):
            address = (base+at+8+word(encoded,8,signed=True))&MASK
            locations.setdefault(address,[]).append(at)
        at += len(encoded)
    require(not any(linked[at:]), 'unexpected tail of i686 linked EH frame')

    personality = 'DW.ref.rust_eh_personality'
    personality_index = source.elf.get_section_index('.data.'+personality)
    require(personality_index is not None, 'missing i686 Rust personality pointer input')
    correspondence.check_section(personality_index)
    personality_address = correspondence.section_address(personality_index)
    for fun in functions:
        name = fun.name
        address = image.symbol(name)['st_value']
        (offset,) = locations.get(address,())
        (ref,) = [rel for rel in source.relocations[source_index]
                  if source.symbols[rel['r_info_sym']]['st_shndx'] == fun['st_shndx']]
        original_at = ref['r_offset']-8
        fde,actual = record(original,original_at),record(linked,offset)
        cie_at = original_at+4-word(fde,4)
        linked_cie = offset+4-word(actual,4)
        cie,current = record(original,cie_at),record(linked,linked_cie)
        catches = source.elf.get_section_index('.gcc_except_table.'+name) is not None
        require(fde[:4] == actual[:4] and fde[12:17] == actual[12:17],
                f'linked i686 unwind extent or augmentation changed for {name}')
        if catches:
            table = source.elf.get_section_index('.gcc_except_table.'+name)
            require(table is not None, f'missing linked exception table input for {name}')
            correspondence.check_section(table)
            require((base+offset+17+word(actual,17,signed=True))&MASK == correspondence.section_address(table)
                    and actual[21:] == fde[21:], f'linked i686 LSDA pointer or frame rules changed for {name}')
            require(current[:19] == cie[:19] and current[23:] == cie[23:]
                    and (base+linked_cie+19+word(current,19,signed=True))&MASK == personality_address,
                    f'linked i686 Rust personality or CIE rules changed for {name}')
        else:
            require(actual[17:] == fde[17:] and current == cie,
                    'linked i686 callback runner changes its frame rules')
        for start,size in ((offset,len(actual)),(linked_cie,len(current))):
            require(not any(base+start-3 <= field < base+start+size for field in image.dynamic),
                    'loader writes into checked i686 unwind metadata')


def verify(source_path,image_path,map_path,llvm=None,stdlib=None):
    source = Input(source_path,placements(map_path,source_path))
    image = Image(image_path)
    correspondence = Correspondence(source,image)
    functions = scalar_functions(source)
    inputs = [(correspondence,functions)]
    if llvm is not None:
        select = runpy.run_path(str(ROOT/'check-cache-sort-partition.py'))['check']
        callers,initializers,callbacks = {},{},{}
        backend = select('i686-unknown-linux-gnu',llvm,callbacks,initializers,callers)
        require(len(callers) == 12 and len(initializers) == 3 and len(callbacks) == 6,
                'unexpected i686 signing and publication proof roots')
        functions.extend(named_functions(source,callers.keys()|initializers.keys()|callbacks.keys()))
        std = Input(stdlib,placements(map_path,stdlib))
        notifications = set()
        for module,suffix in (('4sync6poison7condvar','7Condvar10notify_all'),
                              ('4sync6poison7condvar','7Condvar10notify_one'),
                              ('7condvar5futex','7Condvar4wait')):
            names = {sym.name for sym in source.symbols if module in sym.name
                     and sym.name.endswith(suffix) and sym['st_shndx'] == 'SHN_UNDEF'}
            require(len(names) == 1, f'missing or ambiguous i686 notification import for {suffix}')
            notifications.update(names)
        inputs.append((Correspondence(std,image),named_functions(std,notifications|{backend})))
    for checked,roots in inputs:
        check_functions(checked,roots)
    unwind = [fun for fun in functions if ('9PoolGuard' in fun.name and fun.name.endswith('4Drop4drop'))
              or ('28___rust_begin_short_backtraceNCNCNv' in fun.name and '4pool14ensure_workers00uE' in fun.name)
              or fun.name.endswith('4pool14run_worker_job') or '5cache9shake_ops15build_xmss_tree' in fun.name
              or ('9drop_glueINtNtNtCs' in fun.name and '8OnceLockINt' in fun.name)]
    require(len(unwind) == 9, 'wrong linked unwind inventory for the scalar builders and worker pool')
    check_scalar_unwind(correspondence,unwind)
    count = sum(len(roots) for _,roots in inputs)
    patches = sum(checked.patched for checked,_ in inputs)
    regions = sum(len(checked.checked)-len(roots)+len(checked.merged) for checked,roots in inputs)
    imports = set().union(*(checked.imports for checked,_ in inputs))
    print(f'i686: checked {count} linked bodies, {patches} relocation fields, '
          f'{regions} data regions and {len(imports)} named loader imports')
    print(f'i686: linked image SHA-256 {hashlib.sha256(image.raw).hexdigest()}')


def check_arithmetic():
    facade = runpy.run_path(str(ROOT/'check-platform-facade.py'))
    facade['run'](['lake','build','Parallel.LinkedI686'],ROOT.parent/'lean-hw')
    facade['audit_theorems']('Parallel.LinkedI686', [
        f'Parallel.LinkedI686.{name}' for name in ('relative_call','pic_thunk','gotoff','plt_slot')
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('object', type=Path, help='object already checked by the native replay')
    parser.add_argument('--image', type=Path)
    parser.add_argument('--map', type=Path)
    parser.add_argument('--linker', type=Path)
    parser.add_argument('--llvm', type=Path, help='LLVM input from the cached signing gate')
    parser.add_argument('--stdlib', type=Path, help='native standard-library Once object from the same gate')
    args = parser.parse_args()
    source = args.object.resolve()
    if bool(args.llvm) != bool(args.stdlib):
        parser.error('the expanded signing scope requires both --llvm and --stdlib')
    stdlib = args.stdlib.resolve() if args.stdlib else None
    if args.image or args.map:
        if not (args.image and args.map):
            parser.error('supply both --image and --map, or have the checker link the object')
        verify(source,args.image,args.map,args.llvm,stdlib)
        check_arithmetic()
        return
    linker = args.linker
    if linker is None:
        sysroot = Path(subprocess.check_output(['rustc','+nightly-2026-09-17','--print','sysroot'],text=True).strip())
        (linker,) = (sysroot/'lib/rustlib').glob('*/bin/rust-lld')
    with tempfile.TemporaryDirectory(prefix='scalar-i686-link-') as folder:
        image,layout = Path(folder)/'signer.so',Path(folder)/'signer.map'
        objects = [source,stdlib] if stdlib else [source]
        subprocess.run([linker,'-flavor','gnu','-shared','-Bsymbolic','--no-relax','--emit-relocs',
                        '-z','now',f'-Map={layout}',*objects,'-o',image],check=True)
        verify(source,image,layout,args.llvm,stdlib)
    check_arithmetic()


if __name__ == '__main__':
    main()
