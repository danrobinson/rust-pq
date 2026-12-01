"""Read the relocation and byte fields used by the native Once initializer."""

import re
import subprocess
from collections import defaultdict
from dataclasses import dataclass


@dataclass
class Section:
    name: str
    address: int
    offset: int
    size: int
    base: int


@dataclass(frozen=True)
class Relocation:
    kind: str
    symbol: str
    addend: int
    mach_attributes: tuple = ()


def records(source, name):
    return re.findall(rf'(?ms)^  {name} \{{\n(.*?)^  \}}$', source)


def field(record, name):
    return re.search(rf'(?m)^    {name}: (.+)$', record)[1]


class Object:
    def __init__(self, readobj, path, target):
        description = subprocess.check_output(
            [readobj, '--sections', '--section-relocations', '--symbols', path], text=True)
        self.raw = path.read_bytes()
        self.pointer = 4 if target.startswith('i686-') else 8
        self.order = 'big' if target.startswith('powerpc64-') else 'little'
        self.apple = target.endswith('apple-darwin')
        self.windows = target.endswith('windows-msvc')
        self.arm = target.startswith('aarch64-')
        expected = ('Mach-O arm64' if self.apple and self.arm else 'Mach-O 64-bit x86-64' if self.apple
                    else 'COFF-x86-64' if self.windows else 'elf64-littleaarch64' if self.arm
                    else 'elf64-powerpc' if self.order=='big' else 'elf32-i386' if self.pointer==4 else 'elf64-x86-64')
        if f'\nFormat: {expected}\n' not in description:
            raise ValueError(f'native Once object has the wrong format for {target}')
        self.sections = {}
        self.symbols = {}
        self.relocations = defaultdict(lambda: defaultdict(list))
        base = 0x100000
        for record in records(description, 'Section'):
            number = int(field(record, 'Number' if self.windows else 'Index'), 0) + self.apple
            name = field(record, 'Name').split(' (')[0]
            address = int(field(record, 'VirtualAddress' if self.windows else 'Address'), 0)
            offset = int(field(record, 'PointerToRawData' if self.windows else 'Offset'), 0)
            size = int(field(record, 'RawDataSize' if self.windows else 'Size'), 0)
            section = Section(name, address, offset, size, base)
            self.sections[number] = section
            base += ((size+4095)//4096+1)*4096
            if not self.apple and not self.windows and not name.startswith(('.rel.', '.rela.')):
                self.symbols[name] = (number, 0)
            if not (self.apple or self.windows):
                if not name.startswith(('.rel.', '.rela.')):
                    continue
                number = int(field(record, 'Info'), 0)
            for line in re.findall(r'(?m)^      (0x[0-9A-Fa-f]+ .+)$', record):
                at, *parts = line.split()
                mach_attributes = ()
                if self.apple:
                    pcrel, length, external, kind, scattered, symbol = parts
                    mach_attributes = tuple(map(int,(pcrel,length,external,scattered)))
                    addend = 0
                else:
                    kind, symbol, *extra = parts
                    addend = int(extra[0], 16) if extra and not self.windows else 0
                    if addend >= 1 << 63:
                        addend -= 1 << 64
                self.relocations[number][int(at, 16)].append(Relocation(kind, symbol, addend, mach_attributes))
        for record in records(description, 'Symbol'):
            name = field(record, 'Name').split(' (')[0]
            match = re.search(r'(?m)^    Section: .* \((0x[0-9A-Fa-f]+|-?\d+)\)$', record)
            if match and (number := int(match[1], 0)) in self.sections:
                section = self.sections[number]
                self.symbols[name] = number, int(field(record, 'Value'), 0)-section.address

    def spelling(self, name):
        return ('_' if self.apple else '')+name

    def word(self, number, offset, width, signed=False):
        section = self.sections[number]
        if offset < 0 or offset+width > section.size or section.offset+offset+width > len(self.raw):
            raise ValueError(f'object read outside {section.name}')
        start = section.offset+offset
        return int.from_bytes(self.raw[start:start+width], self.order, signed=signed)

    def pointer_to(self, name, addend=0):
        number, offset = self.symbols[name]
        section = self.sections[number]
        if not 0 <= offset+addend < section.size:
            raise ValueError(f'relocation outside {section.name}')
        return section.base+offset+addend

    def code_relocations(self, number, start, end):
        section = self.sections[number]
        return [(offset, item) for offset in range(start-section.address, end-section.address)
                for item in self.relocations[number].get(offset, ())]

    def check_table(self, address, members):
        width = self.pointer
        number, section = next((n,s) for n,s in self.sections.items()
                               if s.base <= address < s.base+s.size)
        offset = address-section.base
        words = [self.word(number, offset+i*width, width) for i in range(5)]
        if offset % width or words[:3] != [0,width,width]:
            raise ValueError('native Once vtable header differs from LLVM')
        if any(self.relocations[number].get(at) for at in range(offset,offset+3*width)):
            raise ValueError('native Once vtable header has a relocation')
        kind = ('R_PPC64_ADDR64' if self.order=='big' else 'R_386_32' if width==4 else
                'IMAGE_REL_AMD64_ADDR64' if self.windows else 'R_AARCH64_ABS64' if self.arm else 'R_X86_64_64')
        if self.apple:
            kind = 'ARM64_RELOC_UNSIGNED' if self.arm else 'X86_64_RELOC_UNSIGNED'
        for slot, member in enumerate(members,3):
            at = offset+slot*width
            [(loc, relocation)] = self.code_relocations(number, section.address+at, section.address+at+width)
            if (loc != at or relocation.kind != kind or words[slot] != 0
                    or self.apple and relocation.mach_attributes != (0,3,1,0)):
                raise ValueError('native Once vtable callback uses an unexpected relocation')
            expected = self.pointer_to(self.spelling(member))
            actual = self.pointer_to(relocation.symbol, relocation.addend)
            if actual != expected:
                raise ValueError(f'native Once vtable slot {slot} resolves to the wrong object symbol')
