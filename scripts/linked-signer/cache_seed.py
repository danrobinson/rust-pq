"""Check the inlined SHA2-128 seed initialization in the cached signing caller."""
import angr
import claripy as c
from cell_allocator import project_for
from cell_drop import prove
from image import require
from sha256_seed import SeedCompression


def inline_region(code):
    init, = [k for k,i in enumerate(code[:160]) if i.mnemonic=='ldr' and i.op_str=='q0, [x2]']
    end, = [k for k,i in enumerate(code[init:init+90],init) if i.mnemonic=='str' and i.op_str.startswith('q1, [sp,')]
    zero, = [k for k,i in enumerate(code[init-18:init],init-18) if i.mnemonic=='mov' and i.op_str=='x8, #0']
    # The first counter value comes from an unconditional clear on every entry.
    entries = {i.operands[-1].imm for i in code if i.mnemonic=='b' or i.mnemonic.startswith('b.')
               or i.mnemonic in ('tbz','tbnz','cbz','cbnz')}
    require(all(i.address not in entries and i.mnemonic!='bl' and
                not {'x2','w2','x8','w8'} & {i.reg_name(r) for r in i.regs_access()[1]}
                for i in code[zero+1:init+1]),'incorrect SHA-256 seed loop entry')
    for i in code:
        if (i.mnemonic=='b' or i.mnemonic.startswith('b.') or i.mnemonic in ('cbz','cbnz','tbz','tbnz')):
            target = i.operands[-1].imm
            require(not (code[init].address < target <= code[end].address) or
                    code[init].address <= i.address <= code[end].address,
                    'unchecked entry into inlined seed computation')
    # After the loop the first stored SHA256 word is 64 bytes into the Seed record.
    slot = code[end].operands[1].mem.disp-64
    return init,end,slot


def inline_seed(image,start,words):
    from capstone import Cs,CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN
    decoder = Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    code = list(decoder.disasm(image.read(b'__text',start,len(words)*4),start))
    init,end,slot = inline_region(code)
    project = project_for(image)
    pc = code[init].address
    seed = c.BVS('public_seed',128)
    sha = SeedCompression(seed)
    expected = sha.seed
    sha.install(project,pc,words[init:end+1])
    st = project.factory.blank_state(addr=pc,add_options={
        angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
    sp,pk = 0x70000000,0x71000000
    st.regs.sp,st.regs.x2,st.regs.x8 = sp,pk,0
    st.memory.store(pk,seed,endness='Iend_BE')
    const,size,_ = image.sections[b'__const']
    def access(state,kind):
        pointer = c.simplify(getattr(state.inspect,kind+'_address'))
        extent = getattr(state.inspect,kind+'_length')
        allowed = [(sp,0x400)]
        if kind=='mem_read':
            allowed.extend(((pk,16),(const,size)))
        require(pointer.concrete and any(base<=pointer.concrete_value and
                pointer.concrete_value+extent<=base+length for base,length in allowed),
                'inlined SHA-256 seed access outside its inputs and frame')
    for kind in ('mem_read','mem_write'):
        st.inspect.b(kind,when=angr.BP_BEFORE,action=lambda state,k=kind:access(state,k))
    stop = code[end].address+4
    for _ in range(600):
        if st.addr==stop:
            break
        require(pc<=st.addr<stop,'inlined SHA-256 seed loop escaped')
        succ = project.factory.successors(st,num_inst=1)
        require(len(succ.flat_successors)==1 and not succ.unconstrained_successors,
                'unresolved SHA-256 seed branch')
        st, = succ.flat_successors
    require(st.addr==stop,'inlined SHA-256 seed loop did not finish')
    prove(st,st.memory.load(sp+slot,112,endness='Iend_BE',inspect=False)==expected,'wrong inlined SHA-256 seed record')
    return pc,stop,slot


def check_seed_origin(project,code,edges,predecessors,start,frame,fp_offset,diverging,names,width):
    from output_randomizer import argument_locations
    if width==16:
        body = list(code.values())
        init,end,slot = inline_region(body)
        incoming,done,reg = body[init].address,body[end].address+4,'x2'
    else:
        suffix = f'4hash8seed_ctxKj{width:x}_EB4_'.encode()
        call, = [pc for pc,i in code.items() if i.mnemonic=='bl' and
                 names.get(i.operands[0].imm,b'').endswith(suffix)]
        out = code[call-8]
        require(out.mnemonic=='add' and out.op_str.startswith('x8, sp, #') and
                set(predecessors[call])=={call-4} and set(predecessors[call-4])=={call-8} and
                code[call-4].op_str=='x0, x2' and code[call-4].mnemonic=='mov',
                'incorrect seed return destination')
        incoming,done,reg,slot = call,call+4,'x0',out.operands[2].imm
    locations = argument_locations(project,code,edges,predecessors,start,frame,fp_offset,{incoming},diverging,'x2')
    require(reg in locations[incoming],'SHA-2 setup lost incoming public seed')
    return done,slot


def check_seed_use(code,edges,predecessors,start,fp_offset,diverging,width,origin,pc):
    from output_randomizer import track_word
    done,slot = origin
    # Every path to this use must have passed initialization.
    seen = {done}
    pending = [start]
    while pending:
        at = pending.pop()
        if at in seen:
            continue
        require(at!=pc,'uninitialized SHA-2 seed context')
        seen.add(at)
        ins = code[at]
        if ins.mnemonic!='bl' or ins.operands[0].imm not in diverging:
            pending.extend(edges[at])
    live = track_word(code,edges,predecessors,done,slot,fp_offset,{pc},diverging,96+width)
    require(slot in live[pc],'SHA-2 seed context overwritten before use')
