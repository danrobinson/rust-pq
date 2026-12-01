#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.10"
# dependencies = ["pyelftools==0.32"]
# ///
"""Check PowerPC64 ELFv1 descriptors and selected linked scalar SHAKE paths."""

import argparse
from collections import defaultdict
import hashlib
from io import BytesIO
from pathlib import Path
import runpy
import subprocess

from elftools.elf.elffile import ELFFile
from elftools.elf.relocation import RelocationSection

SCRIPTS = Path(__file__).resolve().parent
COMMON = runpy.run_path(str(SCRIPTS/'check-keccak-elf.py'))
mapped, require = COMMON['mapped'], COMMON['require']
PAGE = 65536
OPD_SIZE = 24
REL24, JMP_SLOT, RELATIVE, ADDR64, TOC_LO, TOC_HA, TOC, DTPMOD64 = 10, 21, 22, 38, 48, 50, 51, 68
BRANCH_MASK = 0x03fffffc
MARKERS = {'21keccak_f1600_portable':1, '6Sponge6absorb':1, '6Sponge6finish':1,
           '18fors_node_portable':3}
BUILDER_MARKERS = {'9shake_ops15build_xmss_tree':3, '9shake_ops20wots_pk_gen_portable':3,
                   '9shake_ops10wots_chain':3}
BL, NOP, RESTORE_TOC = 0x48000001,0x60000000,0xe8410028


def signed(value,bits):
    return (value ^ (1 << (bits-1))) - (1 << (bits-1))


def binary(path,kind):
    raw = path.read_bytes()
    elf = ELFFile(BytesIO(raw))
    require(elf.elfclass == 64 and not elf.little_endian and elf['e_machine'] == 'EM_PPC64'
            and elf['e_type'] == kind, f'expected a big-endian PowerPC64 {kind} file')
    return raw,elf


def symbols(elf):
    return list(elf.get_section_by_name('.symtab').iter_symbols())


def one_symbol(table,name):
    matches = [s for s in table if s.name == name and isinstance(s['st_shndx'],int)]
    require(len(matches) == 1, f'missing or ambiguous PowerPC64 symbol {name}')
    return matches[0]


class Object:
    def __init__(self,path):
        _,self.elf = binary(path,'ET_REL')
        require(self.elf['e_flags'] in (0,1), 'input object does not use ELFv1')
        self.symbols = symbols(self.elf)
        self.opd = self.elf.get_section_by_name('.opd')
        self.relocations = defaultdict(dict)
        for section in self.elf.iter_sections():
            if isinstance(section,RelocationSection):
                require(section.is_RELA(), 'expected PowerPC64 input RELA')
                fields = self.relocations[section['sh_info']]
                for entry in section.iter_relocations():
                    offset = entry['r_offset']
                    require(offset not in fields, 'duplicate input PowerPC64 relocation')
                    fields[offset] = entry

    def bodies(self, *, builder_fallback=False):
        markers = MARKERS | BUILDER_MARKERS if builder_fallback else MARKERS
        for marker,count in markers.items():
            matches = [s for s in self.symbols if marker in s.name
                       and s['st_info']['type'] == 'STT_FUNC' and isinstance(s['st_shndx'],int)]
            require(len(matches) == count, f'unexpected source body count for {marker}')
            yield from matches

    def body(self,symbol):
        opd_index,offset = symbol['st_shndx'],symbol['st_value']
        opd = self.elf.get_section(opd_index)
        refs = self.relocations[opd_index]
        require(opd.name == '.opd' and offset%8 == 0 and offset+OPD_SIZE <= opd['sh_size']
                and opd.data()[offset:offset+OPD_SIZE] == bytes(OPD_SIZE)
                and offset in refs and offset+8 in refs and offset+16 not in refs,
                'invalid source ELFv1 descriptor')
        entry,toc = refs[offset],refs[offset+8]
        require(entry['r_info_type'] == ADDR64 and toc['r_info_type'] == TOC
                and toc['r_info_sym'] == toc['r_addend'] == 0,
                'invalid source ELFv1 descriptor relocations')
        text = self.symbols[entry['r_info_sym']]
        section = self.elf.get_section(text['st_shndx'])
        require(section['sh_flags']&4 and text['st_value']+entry['r_addend'] == 0
                and section['sh_size'] == symbol['st_size'], 'source ELFv1 entry does not cover its text')
        return text['st_shndx'], section.data()


class Image:
    def __init__(self,path):
        self.raw,self.elf = binary(path,'ET_DYN')
        require(self.elf['e_flags'] == 1, 'linked image does not advertise PowerPC64 ELFv1')
        self.loads = list(self.elf.iter_segments('PT_LOAD'))
        for seg in self.loads:
            require(seg['p_vaddr']%PAGE == seg['p_offset']%PAGE
                    and seg['p_filesz'] <= seg['p_memsz']
                    and seg['p_offset']+seg['p_filesz'] <= len(self.raw)
                    and seg['p_vaddr']+seg['p_memsz'] <= 2**64, 'invalid PowerPC64 ELF mapping')
        self.symbols = symbols(self.elf)
        self.opd = self.elf.get_section_by_name('.opd')
        self.dynamic = {}
        self.retained = {}
        (dynamic,) = self.elf.iter_segments('PT_DYNAMIC')
        region = mapped(self.raw,self.loads,dynamic['p_vaddr'],dynamic['p_filesz'],6,PAGE)
        require(region.offset == dynamic['p_offset'], 'unexpected PowerPC64 dynamic mapping')
        all_tags = list(dynamic.iter_tags())
        tags = {t.entry.d_tag:t.entry.d_val for t in all_tags}
        require(len(tags) == len(all_tags) and 'DT_TEXTREL' not in tags
                and not tags.get('DT_FLAGS',0)&4, 'unsupported PowerPC64 dynamic tags')
        tables = dynamic.get_relocation_tables()
        require(set(tables) <= {'RELA','JMPREL'} and tags.get('DT_RELAENT') == 24
                and tags.get('DT_PLTREL',7) == 7, 'unsupported PowerPC64 loader relocations')
        for table,refs in tables.items():
            addr,size = ('DT_RELA','DT_RELASZ') if table == 'RELA' else ('DT_JMPREL','DT_PLTRELSZ')
            raw = self.bytes(tags[addr],tags[size],4)
            entries = list(refs.iter_relocations())
            require(len(raw) == 24*len(entries), 'PowerPC64 relocation table extent differs')
            prefix = tags.get('DT_RELACOUNT',0) if table == 'RELA' else 0
            require(prefix <= len(entries), 'PowerPC64 RELACOUNT exceeds the loader table')
            for i,ref in enumerate(entries):
                record = raw[24*i:24*i+24]
                at,kind,sym,addend = (ref[k] for k in ('r_offset','r_info_type','r_info_sym','r_addend'))
                require((int.from_bytes(record[:8],'big'),int.from_bytes(record[8:16],'big'),
                         int.from_bytes(record[16:],'big',signed=True)) == (at,(sym << 32)|kind,addend)
                        and (i >= prefix or kind == RELATIVE) and at not in self.dynamic,
                        'invalid PowerPC64 dynamic relocation entry')
                # ELFv1 JMP_SLOT updates a three-word descriptor.
                require((kind == JMP_SLOT if table == 'JMPREL' else kind in (ADDR64,RELATIVE,DTPMOD64))
                        and at%8 == 0, 'unmodeled PowerPC64 dynamic relocation')
                self.dynamic[at] = kind,sym,addend,OPD_SIZE if kind == JMP_SLOT else 8
        for section in self.elf.iter_sections():
            if not isinstance(section,RelocationSection) or section['sh_flags']&2:
                continue
            if not self.elf.get_section(section['sh_info'])['sh_flags']&2:
                continue
            table = self.elf.get_section(section['sh_link'])
            for ref in section.iter_relocations():
                sym = table.get_symbol(ref['r_info_sym'])
                if isinstance(sym['st_shndx'],int):
                    key = ref['r_offset'],ref['r_info_type']
                    require(key not in self.retained, 'ambiguous retained PowerPC64 relocation')
                    self.retained[key] = sym['st_value']+ref['r_addend']

    def bytes(self,address,size,flags):
        return mapped(self.raw,self.loads,address,size,flags,PAGE).data

    def writes_in(self,address,size):
        return {at:value for at,value in self.dynamic.items()
                if at < address+size and address < at+value[3]}

    def entry(self,source_symbol):
        symbol = one_symbol(self.symbols,source_symbol.name)
        address = symbol['st_value']
        require(self.elf.get_section(symbol['st_shndx']).name == '.opd'
                and symbol['st_info']['type'] == 'STT_FUNC'
                and symbol['st_size'] == source_symbol['st_size'] and address%8 == 0
                and self.opd['sh_addr'] <= address
                and address+OPD_SIZE <= self.opd['sh_addr']+self.opd['sh_size'],
                f'linked ELFv1 descriptor extent differs for {symbol.name}')
        require(self.bytes(address,OPD_SIZE,6)[16:] == bytes(8), 'nonzero linked ELFv1 environment')
        require((address,ADDR64) in self.retained, 'missing linked ELFv1 entry relocation')
        entry = self.retained[address,ADDR64]
        require(entry%4 == 0,'unaligned linked ELFv1 text entry')
        writes = self.writes_in(address,OPD_SIZE)
        toc = writes.get(address+8)
        require(set(writes) == {address,address+8} and writes[address] == (RELATIVE,0,entry,8)
                and toc is not None and toc[:2] == (RELATIVE,0) and 0 <= toc[2] < 2**64 and toc[3] == 8,
                f'ELFv1 loader entry or TOC differs for {symbol.name}')
        self.bytes(entry,symbol['st_size'],5)
        require(not self.writes_in(entry,symbol['st_size']), 'loader writes overlap PowerPC64 text')
        return address,entry,toc[2]


def check_keccak(source,image,index,original,entry,toc):
    fields = source.relocations[index]
    require([r['r_info_type'] for _,r in sorted(fields.items())] == [TOC_HA,TOC_LO],
            'unexpected PowerPC64 Keccak TOC relocation pair')
    toc_bases = []
    expected = bytearray(original)
    linked = image.bytes(entry,len(original),5)
    for offset,ref in sorted(fields.items()):
        kind = ref['r_info_type']
        key = entry+offset,kind
        require(key in image.retained and offset%4 == 2 and original[offset:offset+2] == bytes(2),
                'missing or malformed linked Keccak TOC half')
        target = image.retained[key]
        symbol = source.symbols[ref['r_info_sym']]
        toc_bases.append((target,symbol['st_shndx'],symbol['st_value']+ref['r_addend']))
        displacement = target-toc
        high = (displacement+32768)//65536
        require(-32768 <= high <= 32767, 'Keccak TOC displacement lies out of range')
        half = high if kind == TOC_HA else displacement
        expected[offset:offset+2] = (half&65535).to_bytes(2,'big')
    require(toc_bases[0] == toc_bases[1], 'Keccak TOC halves resolve different linked targets')
    hi,lo = sorted(fields)
    high = signed(int.from_bytes(linked[hi:hi+2],'big'),16)
    low = signed(int.from_bytes(linked[lo:lo+2],'big'),16)
    effective = toc+high*65536+low
    require(effective == toc_bases[0][0],
            f'Keccak TOC selects {effective:#x} instead of {toc_bases[0][0]:#x}')
    require(linked == expected, 'linked PowerPC64 Keccak instructions differ')
    # The checked object adds this signed immediate and then uses a load-update
    # with offset eight before the first constant read.
    after_low = max(fields)+2
    add = int.from_bytes(original[after_low:after_low+4],'big')
    require(add >> 16 == 0x38e3, 'expected the checked Keccak table-base addi')
    bump = signed(add&65535,16)+8
    target,index,offset = toc_bases[0]
    table = source.elf.get_section(index)
    start = target+bump
    first = offset+bump
    size = 192
    require(0 <= first <= table['sh_size']-size
            and not any(at < first+size and first < at+8 for at in source.relocations[index]),
            'invalid source PowerPC64 Keccak constant range')
    ro = any(seg['p_flags'] == 4 and seg['p_vaddr'] <= start
             and start+size <= seg['p_vaddr']+seg['p_filesz'] for seg in image.loads)
    if not ro:
        require(any((seg['p_vaddr']&~(PAGE-1)) <= start
                    and start+size <= (seg['p_vaddr']+seg['p_memsz'])&~(PAGE-1)
                    for seg in image.elf.iter_segments('PT_GNU_RELRO')),
                'PowerPC64 Keccak constants are outside read-only mappings')
    require(image.bytes(start,size,4 if ro else 6) == table.data()[first:first+size]
            and not image.writes_in(start,size), 'linked PowerPC64 Keccak constants differ')
    return size


def check_fors(source,image,index,original,entry,toc,targets):
    local,external,errors = 0,0,[]
    for offset,ref in source.relocations[index].items():
        symbol = source.symbols[ref['r_info_sym']]
        require(ref['r_info_type'] == REL24 and offset%4 == 0 and offset+4 <= len(original)
                and original[offset:offset+4] == b'\x48\x00\x00\x01',
                'unexpected PowerPC64 FORS call relocation')
        if symbol['st_shndx'] == 'SHN_UNDEF':
            require(symbol.name == 'memset' and ref['r_addend'] == 0, 'unexpected external FORS call')
            external += 1
            continue
        require(source.elf.get_section(symbol['st_shndx']).name == '.opd', 'FORS call does not name a descriptor')
        descriptor_offset = symbol['st_value']+ref['r_addend']
        require(descriptor_offset in targets, 'FORS call target is outside the checked descriptor set')
        descriptor,target,target_toc = targets[descriptor_offset]
        require(toc == target_toc, 'direct FORS call changes its TOC')
        place = entry+offset
        actual = int.from_bytes(image.bytes(place,4,5),'big')
        delta = target-place
        require(delta%4 == 0 and -(1 << 25) <= delta < 1 << 25, 'PowerPC64 FORS branch is out of range')
        if actual&~BRANCH_MASK != 0x48000001:
            errors.append(f'branch at {place:#x} is not a relative branch-and-link')
        elif actual&BRANCH_MASK != delta&BRANCH_MASK:
            landed = place+signed(actual&BRANCH_MASK,26)
            destination = 'descriptor' if landed == descriptor else f'{landed:#x}'
            errors.append(f'branch at {place:#x} selects {destination} instead of text entry {target:#x}')
        local += 1
    return local,external,errors


def builder_coverage(object_path):
    parallel = SCRIPTS/'parallel-proof'
    sysroot = Path(subprocess.check_output(
        ['rustc','+nightly-2026-09-17','--print','sysroot'],text=True).strip())
    objdump, = (sysroot/'lib/rustlib').glob('*/bin/llvm-objdump')
    obj = runpy.run_path(str(parallel/'publication_object.py'))['Object'](
        objdump.with_name('llvm-readobj'),object_path,'powerpc64-unknown-linux-gnu')
    ends = runpy.run_path(str(parallel/'publication_scalar_keccak.py'))['instruction_ends']
    geometry = runpy.run_path(str(parallel/'digest_decoder_llvm.py'))['parameter_sets'](
        SCRIPTS.parent/'rust/src/params.rs')
    replay = runpy.run_path(str(parallel/'publication_scalar_builder.py'))['check']
    return replay(objdump,object_path,obj,ends,geometry)


def check_projected_text(source,image,index,original,entry,toc,targets,positions,*,sponge=False):
    """Match selected words and same-TOC calls, with external bindings left open."""
    linked = image.bytes(entry,len(original),5)
    fields = source.relocations[index]
    used = {offset&~3: ref for offset,ref in fields.items() if offset&~3 in positions}
    require(len(used) == sum(offset&~3 in positions for offset in fields),
            'overlapping projected PowerPC64 relocations')
    external = {pc for pc,ref in used.items()
                if source.symbols[ref['r_info_sym']]['st_shndx'] == 'SHN_UNDEF'}
    local = pending = cold = exact = 0
    for pc in sorted(positions):
        require(pc%4 == 0 and 0 <= pc <= len(original)-4,'invalid projected PowerPC64 instruction')
        instruction = int.from_bytes(original[pc:pc+4],'big')
        actual = int.from_bytes(linked[pc:pc+4],'big')
        ref = used.get(pc)
        if ref is None:
            if pc-4 in external and instruction == NOP:
                require(actual in (NOP,RESTORE_TOC), 'linked ELFv1 call has a different TOC restoration')
            else:
                require(actual == instruction,f'linked PowerPC64 instruction differs at {entry+pc:#x}')
                exact += 1
            continue
        symbol = source.symbols[ref['r_info_sym']]
        kind = ref['r_info_type']
        if sponge and kind in (TOC_HA,TOC_LO):
            require(ref['r_offset'] == pc+2 and instruction&65535 == 0 and
                    instruction >> 16 == actual >> 16, 'linked Sponge TOC instruction differs')
            cold += 1
            continue
        require(kind == REL24 and ref['r_offset'] == pc and instruction == BL
                and actual&~BRANCH_MASK == BL, f'invalid linked PowerPC64 call at {entry+pc:#x}')
        destination = entry+pc+signed(actual&BRANCH_MASK,26)
        if pc in external:
            is_panic = sponge and any(frag in symbol.name for frag in ('slice_index_fail','panic_bounds_check'))
            require((symbol.name == 'memset' or is_panic) and ref['r_addend'] == 0
                    and pc+4 in positions and pc+4 not in used,
                    'unexpected external call in projected PowerPC64 text')
            image.bytes(destination,4,5)
            pending += 1
        else:
            require(source.elf.get_section(symbol['st_shndx']).name == '.opd',
                    'projected local call does not name an ELFv1 descriptor')
            offset = symbol['st_value']+ref['r_addend']
            require(offset in targets,'projected local call leaves the checked descriptor set')
            _,target,target_toc = targets[offset]
            require(destination == target and toc == target_toc,
                    f'linked PowerPC64 call at {entry+pc:#x} selects {destination:#x} instead of text entry {target:#x}, or changes TOC')
            local += 1
    return exact,local,pending,cold


def verify(object_path,image_path,*,builder_fallback=False):
    source,image = Object(object_path),Image(image_path)
    roots = list(source.bodies(builder_fallback=builder_fallback))
    targets,records = {},[]
    for symbol in roots:
        index,body = source.body(symbol)
        descriptor,entry,toc = image.entry(symbol)
        targets[symbol['st_value']] = descriptor,entry,toc
        records.append((symbol.name,index,body,entry,toc))
    local = external = constants = 0
    errors = []
    for name,index,body,entry,toc in records:
        if '21keccak_f1600_portable' in name:
            try:
                constants = check_keccak(source,image,index,body,entry,toc)
            except ValueError as error:
                errors.append(str(error))
        elif '18fors_node_portable' in name:
            n,e,failed = check_fors(source,image,index,body,entry,toc,targets)
            local += n
            external += e
            errors.extend(failed)
    require(not errors, '\n'.join(errors))
    require((local,external) == (44,9), 'unexpected PowerPC64 FORS call inventory')
    print(f'PowerPC64 ELFv1: checked {len(targets)} descriptors, {constants} Keccak constant bytes '
          f'and {local} local FORS branches. {external} external FORS calls require a binding check.')
    if builder_fallback:
        coverage = builder_coverage(object_path)
        projected, callees = [], []
        for name,index,body,entry,toc in records:
            if name in coverage:
                projected.append(check_projected_text(source,image,index,body,entry,toc,targets,coverage[name]))
            elif any(marker in name for marker in ('wots_pk_gen_portable','10wots_chain',
                                                     '6Sponge6absorb','6Sponge6finish')):
                callees.append(check_projected_text(source,image,index,body,entry,toc,targets,
                                                    set(range(0,len(body),4)),sponge='6Sponge6' in name))
        require(len(projected) == 3 and len(callees) == 8,
                'missing PowerPC64 builder or primitive bodies')
        words,branches,pending,cold = map(sum,zip(*projected))
        require((branches,pending,cold) == (18,3,0), 'unexpected PowerPC64 builder branch inventory')
        print(f'PowerPC64 ELFv1: checked {words} exact fallback instruction words and {branches} local branches. '
              f'{pending} builder import bindings remain open.')
        words,branches,pending,cold = map(sum,zip(*callees))
        print(f'PowerPC64 ELFv1: checked {words} exact WOTS and Sponge instruction words and {branches} local branches. '
              f'{pending} external bindings and {cold} Sponge error-path TOC fields remain open.')
    print(f'PowerPC64 ELFv1: image SHA-256 {hashlib.sha256(image.raw).hexdigest()}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('object',type=Path)
    parser.add_argument('image',type=Path)
    parser.add_argument('--builder-fallback',action='store_true',
                        help='also check the native sequential SHAKE builder projection and its local primitives')
    args = parser.parse_args()
    verify(args.object,args.image,builder_fallback=args.builder_fallback)
    facade = runpy.run_path(str(SCRIPTS/'check-platform-facade.py'))
    module = 'Parallel.LinkedPowerPC'
    facade['run'](['lake','build',module],SCRIPTS.parent/'lean-hw')
    facade['audit_theorems'](module,[
        f'{module}.{name}' for name in ('rel24','rel24_scaled','rel24_word_fields','rel24_signed_field',
                                       'toc_halves','toc_slide')
    ])


if __name__ == '__main__':
    main()
