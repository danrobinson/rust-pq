"""Follow the penultimate cached tree's last node into the next WOTS message."""
import angr
import claripy as c
from cell_drop import prove,walk
from image import require
from output_randomizer import argument_locations,track_word


def check_cached_root(project,code,edges,predecessors,start,frame,fp_offset,diverging,width,first,head,advance,hit,root_slot):
    branch = code[hit.back+4]
    require(branch.mnemonic=='b','unexpected exit from cached penultimate authentication')
    read = code[branch.operands[0].imm]
    mem = read.operands[-1].mem
    require(read.mnemonic=='ldr' and read.reg_name(mem.base)=='sp' and not mem.index and not read.writeback,
            'unexpected saved last-node pointer')
    slot = mem.disp
    def state(pc):
        s = project.factory.blank_state(addr=pc,add_options={
            angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
        s.regs.sp,s.regs.x29 = sp,sp+fp_offset
        return s
    sp = 0x70000000
    s = state(first)
    base,count = c.BVS('cache_pointer',64),c.BVS('cache_nodes',64)
    last = base+count*width-width
    for arg,val in ((0,base),(8,count)):
        locations = argument_locations(project,code,edges,predecessors,start,frame,fp_offset,{first},diverging,arg)
        for dst in locations[first]:
            if isinstance(dst,int):
                s.memory.store(sp+dst,val,endness='Iend_LE')
            else:
                setattr(s.regs,dst,val)
    s.solver.add(base!=0,count!=0)
    size = code[first].operands[-1].mem
    require(code[first].reg_name(size.base)=='sp','unexpected layer count source')
    layers = c.BVS('nonempty_layer_count',64)
    s.solver.add(layers!=0)
    s.memory.store(sp+size.disp,layers,endness='Iend_LE')
    def installed(t):
        prove(t,t.memory.load(sp+slot,8,endness='Iend_LE')==last,
              'saved cached root is not the final node in the incoming tree')
    walk(project,s,{head:installed},56)
    saved = track_word(code,edges,predecessors,head,slot,fp_offset,{read.address,advance},diverging,8,cut=head)
    require(all(slot in v for v in saved.values()),'cached root pointer changed during a layer visit')
    # Recheck the back edge to the next layer as well as all earlier visits.
    continued = track_word(code,edges,predecessors,advance,slot,fp_offset,{head},diverging,8,cut=advance)
    require(slot in continued[head],'cached root pointer lost on next visit')
    s = state(hit.back+4)
    s.memory.store(sp+slot,last,endness='Iend_LE')
    nbytes = c.BVS('last_tree_node',width*8)
    s.memory.store(0x71000000,nbytes,endness='Iend_LE')
    def memory(t,event):
        address,size = getattr(t.inspect,event+'_address'),getattr(t.inspect,event+'_length')
        if address.concrete:
            require(sp<=address.concrete_value and address.concrete_value+size<=sp+fp_offset+16,
                    'cached root copy escaped frame')
        else:
            off = c.simplify(address-last)
            require(event=='mem_read' and off.concrete and off.concrete_value+size<=width,
                    'cached root read outside the final node')
            t.inspect.mem_read_address = c.BVV(0x71000000+off.concrete_value,64)
    for event in ('mem_read','mem_write'):
        s.inspect.b(event,when=angr.BP_BEFORE,action=lambda t,e=event:memory(t,e))
    def copied(t):
        prove(t,t.memory.load(sp+root_slot,width,endness='Iend_LE',inspect=False)==nbytes,
              'cached root was not copied into the next WOTS message')
    walk(project,s,{advance:copied},16)
    for off in range(root_slot,root_slot+width,8):
        preserved = track_word(code,edges,predecessors,advance,off,fp_offset,{head},diverging,8,cut=advance)
        require(off in preserved[head],'next layer lost the copied cached root')
