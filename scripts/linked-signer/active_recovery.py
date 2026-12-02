"""Connect each active authentication commit to the XMSS recovery slice and next root."""
import angr
import claripy as c
from cell_drop import prove,walk
from image import require
from output_randomizer import track_word
from output_reserve import volatile_return


def check_active_recovery(project,code,edges,predecessors,fp_offset,diverging,names,width,layer,advance,
                          loops,transitions,origins,forest,signature_header):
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
