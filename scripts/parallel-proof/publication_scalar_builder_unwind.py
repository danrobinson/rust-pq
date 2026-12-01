"""Bind the scalar SHAKE builder's protected calls to native cleanup paths."""

from pathlib import Path
import runpy


HERE = Path(__file__).parent
PANIC = runpy.run_path(str(HERE/'publication_scalar_panic.py'))
DROP = runpy.run_path(str(HERE/'publication_scalar_chunk_drop.py'))
Body,require = (DROP[name] for name in ('Body','require'))
EXCEPTION,POOL,TREE,BATCH = 0x810000,0x820000,0x840000,0x880000
GOT = tuple(f'got.{i}' for i in range(4))
DEALLOC = DROP['DEALLOC']
ABORT = '9panicking16panic_in_cleanup'

# Claimed callback, explicit join, direct callback, missing slot, owned batch
# bound failure, and moving a slot whose Once state is running.
ROUTES = {
    False: {
        16: ((0x7b9,0xac3),(0x7c6,0xa84),(0x7d7,0xa84),(0x8fb,0xae7),(0x9eb,0xa9f),(0xa11,0xa88)),
        24: ((0x887,0xc19),(0x898,0xbbc),(0x8a9,0xbbc),(0x9ee,0xc52),(0xafc,0xbe6),(0xb26,0xbc0)),
        32: ((0x89f,0xc16),(0x8ac,0xbbf),(0x8c1,0xbbf),(0x9fd,0xc4f),(0xb0f,0xbe6),(0xb39,0xbc3)),
    },
    True: {
        16: ((0x754,0xaf4),(0x75c,0xaac),(0x864,0xaac),(0x984,0xb1c),(0xa50,0xad0),(0xa74,0xab4)),
        24: ((0x82c,0xbbc),(0x834,0xb74),(0x934,0xb74),(0xa58,0xbec),(0xb18,0xb98),(0xb3c,0xb7c)),
        32: ((0x83c,0xbcc),(0x844,0xb84),(0x944,0xb84),(0xa68,0xbfc),(0xb28,0xba8),(0xb4c,0xb8c)),
    },
}
CFI_I686 = {
    16:'fc0ce86068d3d78eb7ce2a8b19c27ab80989342dba6db61352d5336f4a408049',
    24:'456368636d5be09c165649049cf2372791aec853baff00b7a53e66f84f093e12',
    32:'c68e7b00b3ad7823a489ecb225f09930c362c4f8ef2df0de0c49c6028be91ed6',
}
CFI_POWER = 'd02c956899b5bde54943b4ba4be13fecd8bcc1a2e942a72be0887212ad642fd6'


class Resume(Exception):
    """End of the checked frame at its nonreturning unwind continuation."""


class AbortCleanup(Exception):
    """The running cell panics while the builder is already unwinding."""


def running_cell(body,width):
    require('.gcc_except_table.'+body.name not in body.obj.symbols,
            'running-cell destructor unexpectedly catches its panic')
    if body.power:
        PANIC['frame'](body,'cell',
                       rules_digest='20f3f0b58a3137bf1be49faaec1c33618d6629495688034443d9c61f17afc6d1')
        body.span(0,0x1c,'''
            mflr 0
            stdu 1 -112(1)
            std 0 128(1)
            lwz 4 24(3)
            addi 5 4 -2
            cmplwi 5 2
            bf 0 0x2c
        ''')
        body.span(0x2c,0x34,'''
            cmplwi 4 0
            bf 2 0x64
        ''')
        body.span(0x64,0x78,'''
            addis 3 2 0
            addi 4 3 0
            addi 3 4 8662
            addi 5 4 6120
            li 4 121
        ''',{pc:body.refs[pc] for pc in (0x64,0x68)})
        ((at,hi),),((after,lo),) = (body.refs[pc] for pc in (0x64,0x68))
        require((at,after) == (0x66,0x6a) and hi.symbol == lo.symbol and hi.addend == lo.addend
                and (hi.kind,lo.kind) == ('R_PPC64_TOC16_HA','R_PPC64_TOC16_LO')
                and hi.symbol.startswith('.data.rel.ro.'),'running-cell panic uses another TOC relocation')
        panic = 0x78
    else:
        rules = ('20d47b1a3f68dd9e6089d0f93e5a4f4fe2d35e7f234ef2341314434974a74bbc' if width == 24 else
                 '87ad033a72164895e4c1e9b5e4709582b0ade9e726a61e5e10c5171faab9cdae')
        PANIC['frame'](body,'cell',rules_digest=rules)
        cold = 0x43 if width == 24 else 0x40
        body.span(0,0x1a,'''
            pushl %ebx
            subl $0x8 %esp
            movl (%ecx) %eax
            calll 0xb
            popl %ebx
            addl $0x3 %ebx
            leal -0x2(%eax) %edx
            cmpl $0x2 %edx
            jae 0x1f
        ''',{0xc:body.refs[0xc]})
        ((at,got),) = body.refs[0xc]
        require(at == 0xe and (got.kind,got.symbol,got.addend) == ('R_386_GOTPC','_GLOBAL_OFFSET_TABLE_',0)
                and body.obj.word(body.section,at,4) == 3,'running-cell panic uses another GOT setup')
        body.span(0x1f,0x23,f'''
            testl %eax %eax
            jne {cold:#x}
        ''')
        panic = cold+19
        body.span(cold,panic,'''
            subl $0x4 %esp
            leal (%ebx) %eax
            leal (%ebx) %ecx
            pushl %eax
            pushl $0x79
            pushl %ecx
        ''',{pc:body.refs[pc] for pc in (cold+3,cold+9)})
        for pc,prefix in ((cold+3,'.data.rel.ro.'),(cold+9,'.rodata.')):
            ((at,ref),) = body.refs[pc]
            require(at == pc+2 and ref.kind == 'R_386_GOTOFF' and not ref.addend
                    and ref.symbol.startswith(prefix),'running-cell panic changes the panic data relocation')
    body.import_call(panic,'9panicking9panic_fmt')


def locals_for(body,width):
    return (368,336,416) if body.power else ((
        0x10,0x70,0xb0) if width == 16 else (0x60,0x94,0xc0))


def local_symbol(body,pc):
    ((_,ref),) = body.refs[pc]
    require(ref.symbol in body.obj.symbols,'builder unwind local call lacks an object symbol')
    number,offset = body.obj.symbols[ref.symbol]
    (name,) = [name for name,address in body.obj.symbols.items() if name.startswith('_R')
               and address == (number,offset+ref.addend)]
    return name


def install_frame(body,target,width,phase,count,batch_capacity,tree_capacity,suffix_len):
    power = body.power
    word = 8 if power else 4
    iterator,slots,cell = locals_for(body,width)
    frame = 816 if power else 444 if width == 16 else 460
    stride = 4*word
    if power:
        machine = DROP['PowerDrop'](0)
        base = DROP['POWER']['STACK']-frame
        machine.regs.update({1:base,3:EXCEPTION})
        if width == 16:
            saved = {264:tree_capacity,272:TREE}
            machine.regs.update({22:batch_capacity,23:BATCH})
        else:
            saved = {160:TREE}
            machine.regs.update({17:tree_capacity,24:batch_capacity,21:BATCH})
        for at,value in saved.items():
            machine.write(base+at,word,value)
        store = machine.write
    else:
        machine = DROP['IntelDrop'](target)
        base = DROP['INTEL']['STACK']-word-frame
        machine.put('sp',4,base)
        machine.put('ax',4,EXCEPTION)
        machine.put('bx',4,GOT)
        if width == 16:
            saved = {0x34:tree_capacity,0x38:TREE,0xc:batch_capacity,4:BATCH}
        elif width == 24:
            machine.put('di',4,GOT)
            saved = {0x4c:tree_capacity,0x18:TREE,0xc:GOT,0x1c:batch_capacity,0x10:BATCH}
        else:
            machine.put('si',4,GOT)
            saved = {0x4c:tree_capacity,0x14:TREE,8:GOT,0x18:batch_capacity,0xc:BATCH}
        for at,value in saved.items():
            machine.store(base+at,word,value)
        store = machine.store

    array = DROP['ARRAY']
    if phase < 3:
        contents = (count,array,count)
        start = base+slots
        if phase == 0:
            store(base+iterator,word,POOL)
    else:
        end = array+stride*count
        contents = (array,end-stride*suffix_len,count,end,count-suffix_len)
        start = base+iterator
        if phase == 5:
            store(base+cell+(24 if power else 0),4,1)
    for i,value in enumerate(contents):
        store(start+i*word,word,value)
    return machine,base


def replay(body,target,width,phase,landing,iterator_body,vector_body,cell_body,
           capacity,batch_capacity,tree_capacity,suffix):
    power = body.power
    word = 8 if power else 4
    machine,base = install_frame(body,target,width,phase,capacity,batch_capacity,tree_capacity,len(suffix))
    iterator,slots,cell = (base+at for at in locals_for(body,width))
    expected = (('guard','slots') if phase == 0 else ('slots',) if phase in (1,2) else
                ('batch','iterator') if phase == 4 and batch_capacity else
                ('cell',) if phase == 5 else ('iterator',))
    expected += ('tree',) if tree_capacity and phase != 5 else ()
    events = []
    protected = []

    def step(pc,nxt,op,args):
        if not body.refs[pc]:
            return machine.step(op,args)
        ((_,ref),) = body.refs[pc]
        is_local = 'drop_glue' in ref.symbol or ref.symbol == '.opd'
        if power:
            stack = machine.get('1')
            require(stack == base and stack%16 == 0 and machine.get('2') == machine.saved[2],
                    'builder unwind drops with a different ELFv1 frame')
            values = tuple(machine.get(str(i)) for i in (3,4,5))
            read = machine.read
        else:
            stack = machine.sp()
            require(stack%16 == 0 and machine.read('%ebx',4) == GOT
                    and stack == (base if is_local else base-16),
                    'builder unwind drops with a different i686 frame or GOT')
            size = 1 if ref.symbol.endswith('_Unwind_Resume') or '9PoolGuard' in ref.symbol else 3
            values = ((machine.read('%ecx',4),) if is_local else
                      tuple(machine.load(stack+4*i,4) for i in range(size)))
            read = machine.load

        if ref.symbol == '_Unwind_Resume':
            body.import_call(pc,'_Unwind_Resume')
            require(events == list(expected) and values[0] == EXCEPTION,
                    'builder resumes another exception or skips owned cleanup')
            raise Resume
        if ref.symbol.endswith(DEALLOC):
            body.import_call(pc,DEALLOC)
            role = 'batch' if values[0] == BATCH else 'tree'
            count = batch_capacity if role == 'batch' else tree_capacity
            require(values == ((BATCH if role == 'batch' else TREE),width*count,1) and count > 0,
                    'builder unwind changes the exact deallocation layout')
        elif '9PoolGuard' in ref.symbol:
            role = 'guard'
            body.import_call(pc,'4Drop4drop')
            require(ref.symbol == PANIC['Join']['name_of'](body.obj)
                    and values[0] == iterator and read(iterator,word) == POOL,
                    'builder unwind joins a different pool guard')
            protected.append(pc)
        else:
            name = local_symbol(body,pc)
            body.local_call(pc,name)
            if name == iterator_body.name:
                role = 'iterator'
                end = DROP['ARRAY']+capacity*4*word
                require(values[0] == iterator and tuple(read(iterator+i*word,word) for i in range(5))
                        == (DROP['ARRAY'],end-len(suffix)*4*word,capacity,end,capacity-len(suffix)),
                        'builder unwind passes a different live iterator suffix')
                DROP['replay'](iterator_body,target,width,capacity,suffix)
            elif name == vector_body.name:
                role = 'slots'
                require(f'Ahj{width:x}_' in name and values[0] == slots and
                        tuple(read(slots+i*word,word) for i in range(3))
                        == (capacity,DROP['ARRAY'],capacity),
                        'builder unwind drops a different whole slot Vec')
                cycle = ((3,0),(0,64),(2,0),(0,0),(0,1))
                live = tuple(cycle[i%len(cycle)] for i in range(capacity))
                DROP['replay'](vector_body,target,width,capacity,live,whole_vector=True)
            else:
                role = 'cell'
                require(name == cell_body.name and values[0] == cell and read(cell+(24 if power else 0),4) == 1,
                        'builder unwind drops a different extracted Once cell')
            protected.append(pc)
        require(len(events) < len(expected) and role == expected[len(events)],
                'builder unwind reorders ownership cleanup')
        events.append(role)
        if role == 'cell':
            raise AbortCleanup
        if power:
            machine.link = nxt
            for i in (0,*range(3,13)):
                machine.put(i,f'clobbered r{i}')
            machine.cr.clear()
        else:
            for reg in ('ax','cx','dx'):
                machine.put(reg,4,tuple(f'clobbered {reg}.{i}' for i in range(4)))
            machine.flags = None
        return True

    code = {pc:instruction for pc,instruction in body.code.items() if pc >= landing}
    refs = {at:(ref.kind,ref.symbol) for entries in body.refs.values() for at,ref in entries}
    try:
        if power:
            machine.run((code,refs),step,entry=landing)
        else:
            machine.run((code,refs),step)
    except Resume:
        return protected
    except AbortCleanup:
        require(phase == 5 and events == list(expected), 'builder aborts outside the running-cell path')
        return protected
    raise ValueError('builder cleanup returned instead of resuming its exception')


def check(objdump,path,obj,instruction_ends,target,builder,width,iterator_drop):
    big = obj.order == 'big'
    decode = DROP['POWER' if big else 'INTEL']['decode']
    body,iterator_body = (Body(objdump,path,obj,decode,instruction_ends,name)
                          for name in (builder,iterator_drop[0]))
    (vector,) = [name for name in obj.symbols if name.startswith('_RI') and '9drop_glue' in name
                 and '3vec3VecINt' in name and f'8OnceLockIBC_Ahj{width:x}_' in name]
    vector_body = Body(objdump,path,obj,decode,instruction_ends,vector)
    (cell_drop,) = [name for name in obj.symbols if name.startswith('_RI') and '9drop_glueINtNtNtCs' in name
                    and '8OnceLockINt' in name and f'3VecAhj{width:x}_' in name]
    cell_body = Body(objdump,path,obj,decode,instruction_ends,cell_drop)
    running_cell(cell_body,width)
    raw = PANIC['frame'](body,'builder',rules_digest=CFI_POWER if big else CFI_I686[width])
    rows = PANIC['call_sites'](body,raw,has_catches=False)
    routes = ROUTES[big][width]
    expected = [(pc,pad,0) for pc,pad in routes]
    PANIC['route'](body,expected,rows)
    claimed,join,direct,missing,batch,cell = (pc for pc,_ in routes)
    closure = local_symbol(body,claimed)
    require(closure.startswith('_RNC') and '9shake_ops21build_leaves_parallel' in closure
            and f'Kj{width:x}_' in closure and local_symbol(body,direct) == closure,
            'builder unwind uses another claimed or direct closure')
    for pc in (claimed,direct):
        body.local_call(pc,closure)
    body.import_call(join,'4Drop4drop')
    require(body.refs[join][0][1].symbol == PANIC['Join']['name_of'](obj),
            'builder unwind explicit join names a different guard')
    body.import_call(missing,'6option13expect_failed')
    body.import_call(batch,'5slice5index16slice_index_fail')
    body.import_call(cell,'9panicking9panic_fmt')

    protected = set()
    executions = 0
    short_tree,long_tree = (31,511) if width == 32 else (15,1023)
    for phase,(_,pad) in enumerate(routes):
        for count,tree,suffix in ((4,short_tree,()),(128,long_tree,((0,64),(3,0),(0,1))),
                                  (4,0,((2,0),(0,0)))):
            require(count in iterator_drop[1], 'builder unwind lacks a matching iterator allocation')
            owned_batches = (0,1,64) if phase == 4 else (0,)
            for batch_capacity in owned_batches:
                protected.update(replay(body,target,width,phase,pad,iterator_body,vector_body,cell_body,
                                        count,batch_capacity,tree,suffix))
                executions += 1
    for pc in sorted(protected):
        (row,) = [row for row in rows if row[0] <= pc < row[1]]
        require(row[2] and row[3] == 1, 'builder unwind allows a second panic to escape cleanup')
        (abort,) = [site for site in body.code if row[2] <= site < row[2]+16
                    and any(ref.symbol.endswith(ABORT) for _,ref in body.refs[site])]
        prefix = [site for site in body.code if row[2] <= site < abort]
        require(not prefix or not big and prefix == [row[2]] and body.ends[row[2]] == abort
                and body.code[row[2]][0] == 'movl' and body.code[row[2]][1][-1] == '%ebx'
                and not body.refs[row[2]], 'builder double-unwind landing pad can bypass panic_in_cleanup')
        body.import_call(abort,ABORT)
        PANIC['route'](body,[(pc,row[2],1)],rows)

    pad_at = PANIC['route'](body,[(missing,routes[3][1],0)],rows)
    mutant = raw[:pad_at]+bytes([raw[pad_at]^4])+raw[pad_at+1:]
    try:
        PANIC['route'](body,expected,PANIC['call_sites'](body,mutant,has_catches=False))
    except ValueError as error:
        require('unwind routing changed' in str(error) or 'invalid or overlapping LSDA' in str(error),
                'builder unwind mutation fails outside the changed landing pad')
    else:
        raise ValueError('builder unwind accepts a changed iterator landing pad')
    (iterator_call,) = [pc for pc in protected if local_symbol(body,pc) == iterator_body.name]
    arg = max(pc for pc in body.code if routes[3][1] <= pc < iterator_call
              and body.code[pc][0] == ('addi' if big else 'leal'))
    original = body.code[arg]
    op,args = original
    if big:
        body.code[arg] = op,[*args[:2],str(int(args[2])+8)]
    else:
        disp,register = args[0].split('(',1)
        body.code[arg] = op,[f'{int(disp,0)+4:#x}({register}',args[1]]
    try:
        replay(body,target,width,3,routes[3][1],iterator_body,vector_body,cell_body,4,0,short_tree,((3,0),))
    except ValueError as error:
        require('different live iterator suffix' in str(error), 'builder unwind mutation misses the iterator argument')
    else:
        raise ValueError('builder unwind accepts a moved iterator argument')
    finally:
        body.code[arg] = original
    print(f'{target}: width-{width} builder unwind checked {executions} cleanup paths '
          f'at {len(routes)} protected call sites and rejected two mutations',flush=True)

    def copy_cleanup(state,call,capacity,suffix,*,owned_batch,running_cell):
        phase = 5 if running_cell else 3 if owned_batch is None else 4
        require(call == routes[phase][0] and state.power == big and state.width == width,
                'copy-out enters a different checked landing pad')
        base,word = state.base,state.word
        tree = type(base)('builder tree')
        batch_capacity = 0
        if big:
            location = 272 if width == 16 else 160
            tree_capacity = state.read(base+264,word) if width == 16 else state.regs['17']
        else:
            location = {16:0x38,24:0x18,32:0x14}[width]
            tree_capacity = state.read(base+(0x34 if width == 16 else 0x4c),word)
            got_reg = {16:'bx',24:'di',32:'si'}[width]
            got = (state.read(base+(0xc if width == 24 else 8),word)
                   if phase in (4,5) and width != 16 else state.regs[got_reg])
            require(got == type(base)('GOT'),
                    'copy-out unwind loses the saved i686 GOT')
        require(state.read(base+location,word) == tree and tree_capacity == state.total,
                'copy-out unwind loses the original tree allocation')
        if running_cell:
            cell_at = locals_for(body,width)[2]
            require(state.read(base+cell_at+(24 if big else 0),4) == 1,
                    'copy-out unwind loses the extracted running cell')
        if owned_batch is not None:
            if big:
                fields = ('23','22') if width == 16 else ('21','24')
                saved_batch = tuple(state.regs[reg] for reg in fields)
            else:
                fields = {16:(4,0xc),24:(0x10,0x1c),32:(0xc,0x18)}[width]
                saved_batch = tuple(state.read(base+offset,word) for offset in fields)
            require(saved_batch == owned_batch, 'copy-out unwind loses the owned batch allocation or capacity')
            _,batch_capacity = saved_batch
        replay(body,target,width,phase,routes[phase][1],iterator_body,vector_body,cell_body,
               capacity,batch_capacity,tree_capacity,suffix)

    return copy_cleanup
