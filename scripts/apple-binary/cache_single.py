"""Lift the cached signer's linked single-state SHA3 permutation and stack spills."""
import struct
from bulk import Transfer,target
from permute import vector
from image import require,sign_extend


def decode(image):
    pc,w = image.function(b'4sha36single')
    require(w[:8]==[0x6dba3bef,0x6d0133ed,0x6d022beb,0x6d0323e9,0xa9044ff4,0xa9057bfd,
                     0x910143fd,0xd10a43ff] and w[155:]==[0x910a43ff,0xa9457bfd,0xa9444ff4,
                     0x6d4323e9,0x6d422beb,0x6d4133ed,0x6cc63bef,0xd65f03c0],'single permutation frame')
    prefix = Transfer(stack_size=656)
    prefix.x = {r:prefix.x[r] for r in (0,31)}
    prefix.mem = {k:v for k,v in prefix.mem.items() if k[0]=='state'}
    prefix.run(w[8:25])
    map_pc = pc+4*target(w[25],25)
    mapper, = [n for n,a in image.symbols if a==map_pc and b'4core5array' in n and b'parallel4sha36blocks0' in n and b'3map' in n]
    _,body = image.function(mapper,b'4core5array')
    require(w[25]>>26==37 and body[0]==0x6dbf23e9 and body[-2:]==[0x6cc123e9,0xd65f03c0]
            and all((v>>5&31)!=31 for v in body[1:-2] if v not in (0x4e0807e8,0x4e1807ff)),
            'incorrect single permutation mapper')
    prefix.run(body[1:-2],mapper=True)
    prefix.x = {r:v for r,v in prefix.x.items() if r==19 or r==31}
    prefix.v.clear()
    require(w[26]==0xd2800008,'incorrect initial single round offset')
    prefix.run(w[27:40])
    adrp,add = w[40:42]
    require(adrp&0x9f00001f==0x90000009 and add&0xffc003ff==0x91000129,'single constants pointer')
    pages = sign_extend(((adrp>>5&0x7ffff)<<2)|(adrp>>29&3),21)
    base = ((pc+160)&~4095)+4096*pages+(add>>10&4095)
    table = list(struct.unpack('<24Q',image.read(b'__const',base,192)))
    prefix.run(w[42:43])

    # Read the live register/spill permutation from the stores after the final
    # round. Give both halves distinct tags to check every ZIP1 and STUR.
    suffix = Transfer(stack_size=656)
    suffix.x = dict(prefix.x)
    suffix.mem.clear()
    suffix.v = {r:((r,0),(r,1)) for r in range(32)}
    for slot in range(3):
        for half in range(2):
            suffix.mem['stack',16*slot+8*half] = (32+slot,half)
    for v in w[131:155]:
        if v&0xffe00c00==0x3c800000: # STUR Qt,[Xn,#imm9]
            ptr = suffix.addr(v>>5&31,sign_extend(v>>12&511,9))
            for j,lane in enumerate(suffix.v[v&31]):
                suffix.access(ptr,8*j,lane)
        else:
            suffix.run([v])
    layout = []
    for i in range(25):
        reg,half = suffix.mem['state',8*i]
        require(half==0,'single permutation returned the wrong half')
        layout.append(reg)
        if reg<32:
            pair = prefix.v[reg]
        else:
            pair = tuple(prefix.mem['stack',16*(reg-32)+8*j] for j in range(2))
        require(pair==(('lane',i),)*2,'single round input layout differs from returned layout')
    require(len(set(layout))==25,'duplicate single round location')
    require(w[129]==0xf103011f and w[130]&0xff00001f==0x54000001 and target(w[130],130)==43,
            'incorrect single round trip count')
    regs = {r:f'a[{j}]!' for j,r in enumerate(layout)}
    instructions = w[43:129]
    require([v for v in instructions if v in (0x8b08012a,0x91002108,0x4d40cd40)]==
            [0x8b08012a,0x91002108,0x4d40cd40],'incorrect single round constant index')
    for v in instructions:
        if v in (0x8b08012a,0x91002108):
            continue
        op,slot,reg = v&0xffc003e0,(v>>10)&4095,v&31
        if op in (0x3dc003e0,0x3d8003e0):
            require(slot<3,'single round escaped its spill area')
            if op==0x3dc003e0:
                regs[reg] = regs[32+slot]
            else:
                regs[32+slot] = regs[reg]
        else:
            vector(v,regs,True)
    return [regs[r] for r in layout],table,instructions,layout
