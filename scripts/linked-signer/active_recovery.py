"""Connect each active authentication commit to the XMSS recovery slice and next root."""
import angr
import claripy as c
from cell_drop import prove,walk
from image import require
from cache_seed import check_seed_use
from output_randomizer import argument_locations,track_word
from output_reserve import volatile_return


def check_address_copy(project,code,edges,predecessors,fp_offset,diverging,layer,leaf,call,slot):
    # On SHA-2 the first 28 bytes of the current record are a packed Adrs.
    # Replay the initial vector copy, then track its seven words to recovery.
    sp,row = 0x70000000,0x71000000
    require(0<=slot and slot+28<=fp_offset,'invalid SHA-2 XMSS address slot')
    st = project.factory.blank_state(addr=layer,add_options={
        angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
    st.regs.sp,st.regs.x29 = sp,sp+fp_offset
    record = leaf.reg_name(leaf.operands[1].mem.base)
    setattr(st.regs,record,row)
    data = c.BVS('packed_layer_record',320)
    st.memory.store(row,data,endness='Iend_LE')
    entry = leaf.address+4
    for pc in range(layer,entry,4):
        require(st.addr==pc and edges[pc]==[pc+4] and set(predecessors[pc+4])=={pc},
                'unchecked entry to XMSS address copy')
        children = project.factory.successors(st,num_inst=1)
        require(len(children.flat_successors)==1 and not children.unconstrained_successors,
                'unresolved XMSS address copy')
        st, = children.flat_successors
    prove(st,st.memory.load(sp+slot,28,endness='Iend_LE')==data[223:0],
          'SHA-2 XMSS address differs from the current record')
    for word in range(slot,slot+28,4):
        live = track_word(code,edges,predecessors,entry,word,fp_offset,{call},diverging,4,cut=layer)
        require(word in live[call],'SHA-2 XMSS address overwritten before recovery')


def check_active_recovery(project,code,edges,predecessors,fp_offset,diverging,names,width,start,frame,layer,advance,
                          loops,transitions,origins,forest,signature_header,seed_origin):
    bulk, = [pc for pc,(_,_,r) in transitions.items() if r is not None]
    root_slot, = forest.root_slots
    calls = {}
    for auth in loops:
        todo = [auth.back+4]
        seen = set()
        while todo:
            pc = todo.pop()
            if pc in seen or pc==advance or pc not in code:
                continue
            seen.add(pc)
            i = code[pc]
            if i.mnemonic=='bl':
                name = names.get(i.operands[0].imm,b'')
                if b'16xmss_pk_from_sigK' in name:
                    require(f'Kj{width:x}_'.encode() in name,'incorrect XMSS recovery width')
                    calls.setdefault(auth.head,set()).add(pc)
                    continue
                if i.operands[0].imm in diverging:
                    continue
            todo.extend(edges[pc])
        call, = calls[auth.head]
        leaf, = [i for pc in range(layer,layer+28,4) if (i:=code[pc]).mnemonic=='ldr'
                  and i.op_str.endswith(', #0x20]')]
        def field(ins,target,cut=None,size=4):
            reg = ins.reg_name(ins.operands[0].reg)
            sources = track_word(code,edges,predecessors,ins.address+4,'x'+reg[1:],fp_offset,
                                 {call},diverging,size,cut=cut)
            require(target in sources[call],'XMSS recovery lost the ' + reg + ' field for ' + str(target))
        field(leaf,'x2' if forest.shake else 'x1',layer)
        if forest.shake:
            hp, = [i for pc in range(start,start+192,4) if (i:=code[pc]).mnemonic=='ldr'
                   and i.op_str.startswith('w') and i.op_str.endswith('[x0, #0x18]')]
            field(hp,'x1')
            tree,ordinal = code[layer],code[layer+4]
            record = leaf.reg_name(leaf.operands[1].mem.base)
            require(tree.mnemonic=='ldr' and tree.op_str.endswith(f', [{record}]') and
                    ordinal.mnemonic=='ldr' and ordinal.op_str.endswith(f', [{record}, #8]'),
                    'incorrect recovery tree and layer source')
            field(tree,'x7',layer,8)
            field(ordinal,0,layer)
        arg,target = ('x2','x6') if forest.shake else ('x0','x0')
        borrowed = argument_locations(project,code,edges,predecessors,start,frame,fp_offset,{call},diverging,arg)
        require(target in borrowed[call],'XMSS recovery lost the incoming '+arg+' argument')
        pair, = [pc for pc in range(call-68,call,4) if code[pc].mnemonic=='subs'
                 and code[pc].op_str.startswith(('x4, ' if forest.shake else 'x3, '))]
        at_bulk = track_word(code,edges,predecessors,layer,signature_header+16,fp_offset,{bulk},diverging,8,cut=layer)
        require(transitions[bulk][2] in at_bulk[bulk],'bulk signature length differs from initial layer length')
        before = track_word(code,edges,predecessors,layer,signature_header+16,fp_offset,{pair},diverging,8,cut=layer)
        origin,cap_locs,len_locs = origins[auth.head]
        def carried(locations):
            return track_word(code,edges,predecessors,origin,locations,fp_offset,{pair},diverging,8,
                              cut={layer,auth.head})[pair]
        sp = 0x70000000
        st = project.factory.blank_state(addr=pair,add_options={
            angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
        st.regs.sp,st.regs.x29 = sp,sp+fp_offset
        base,begin,end = [c.BVS(n,64) for n in ('signature_base','layer_begin','layer_end')]
        st.solver.add(c.ULE(begin,end))
        for locations,val in ((before[pair],begin),(carried(cap_locs),base),(carried(len_locs),end)):
            for loc in locations:
                if isinstance(loc,int):
                    st.memory.store(sp+loc,val,endness='Iend_LE')
                else:
                    setattr(st.regs,loc,val)
        def recovered(s):
            s = s.copy()
            ptr,length,message = (s.regs.x3,s.regs.x4,s.regs.x5) if forest.shake else (s.regs.x2,s.regs.x3,s.regs.x4)
            prove(s,c.And(ptr==base+begin,length==end-begin,message==sp+root_slot),
                  'XMSS recovery lost the current layer signature slice or message')
            if not forest.shake:
                check_seed_use(code,edges,predecessors,start,fp_offset,diverging,width,seed_origin,call)
                prove(s,s.regs.x5==sp+seed_origin[1],'SHA-2 XMSS recovery lost its seed context')
                require(s.regs.x6.concrete,'unknown SHA-2 XMSS address pointer')
                check_address_copy(project,code,edges,predecessors,fp_offset,diverging,layer,leaf,call,
                                   s.regs.x6.concrete_value-sp)
            dest = s.regs.x0 if forest.shake else s.regs.x8
            require(dest.concrete and sp<=dest.concrete_value and dest.concrete_value+width<=sp+fp_offset,
                    'XMSS recovery result escaped the caller frame')
            value = c.BVS('recovered_root',width*8)
            s.memory.store(dest,value,endness='Iend_LE')
            volatile_return(s,call+4)
            def next_layer(t):
                prove(t,t.memory.load(sp+root_slot,width,endness='Iend_LE')==value,
                      'next WOTS message differs from returned XMSS root')
            # Both callers copy from the returned digest into the persistent message slot.
            walk(project,s,{advance:next_layer},24)
        walk(project,st,{call:recovered},22)
        for pc in range(pair+4,call+4,4):
            require(set(predecessors[pc])=={pc-4},'unchecked entry to the XMSS recovery arguments')
    require(len(set.union(*calls.values()))==2,'unexpected shared active recovery call')
