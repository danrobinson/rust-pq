"""Verify the linked FORS iterator setup, acquire guard and exact back edge."""
import angr
import claripy as c

from cell_drop import prove, walk
from image import require


def loop_registers(code,root,width):
    load = code[root-8]
    require(load.mnemonic=='ldapr' and load.op_str.startswith('x8, [') and not load.writeback,
            'FORS row must use a 64-bit acquire')
    m = load.operands[1].mem
    require(not m.disp and not m.index,'unexpected FORS flag displacement')
    cursor = load.reg_name(m.base)
    back, = [code[pc] for pc in range(root+4,root+160,4) if code[pc].mnemonic=='b.ne'
             and code[pc].operands[0].imm==load.address]
    test = code[back.address-4]
    require(test.mnemonic==('cmp' if width==24 else 'subs'),'unexpected FORS end test')
    bound = test.reg_name(test.operands[1].reg)
    require(cursor!=bound and {cursor,bound}<={f'x{i}' for i in range(19,29)},
            'FORS iterator state must survive a vector reserve')
    return cursor,bound,back.address


def check_fors_loop(project,code,paths,predecessors,transitions,width,header):
    first, = {after for index,after,_ in transitions.values() if index==0}
    root, = [pc for pc,(index,_,_) in transitions.items() if index==1]
    _,after,_ = transitions[root]
    head = root-8
    cursor,bound,back = loop_registers(code,root,width)
    stride = width+8
    flag = 0 if width==24 else width
    sp = 0x70000000
    n,base = c.BVS('fors_length',64),c.BVS('fors_allocation',64)
    def state(pc):
        s = project.factory.blank_state(addr=pc,add_options={
            angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
        s.regs.sp = sp
        return s

    st = state(first)
    for i,value in enumerate((n,base,n)):
        st.memory.store(sp+header+8*i,value,endness='Iend_LE')
    zero = code[first+4]
    require(zero.mnemonic=='cbz','missing FORS empty bypass')
    def entered(s):
        end = base+n*stride if width==24 else n*stride
        prove(s,c.And(n!=0,getattr(s.regs,cursor)==base+flag,getattr(s.regs,bound)==end),
              'FORS iteration did not start at row zero of the captured vector')
    walk(project,st,{head:entered,zero.operands[-1].imm:lambda s:prove(s,n==0,'FORS skipped nonempty vector')},24)

    # Inject the observed word at the result register of the decoded acquire.
    flag_value = c.BVS('observed_fors_flag',64)
    st = state(head+4)
    st.regs.x8 = flag_value
    require(code[head+4].mnemonic=='cbnz' and code[head+4].op_str.startswith('x8,'),
            'FORS acquire must test its result without modifying the loop registers')
    reject = code[head+4].operands[-1].imm
    require(reject not in paths,'incomplete FORS row can reach normal cleanup')
    walk(project,st,{root:lambda s:prove(s,flag_value==0,'FORS consumed an incomplete cell'),
                     reject:lambda s:prove(s,flag_value!=0,'FORS rejected a completed cell')},2)

    # The append proof carries these two registers unchanged across both
    # reserve arms. Check the update and branch for an arbitrary byte cursor.
    cur,limit = c.BVS('fors_cursor',64),c.BVS('fors_limit',64)
    st = state(after)
    setattr(st.regs,cursor,cur)
    setattr(st.regs,bound,limit)
    def step(s,finished):
        new_bound = limit if width==24 else limit-stride
        end = cur+stride==limit if width==24 else new_bound==0
        prove(s,c.And(getattr(s.regs,cursor)==cur+stride,getattr(s.regs,bound)==new_bound,end==finished),
              'FORS back edge lost or repeated a row')
    walk(project,st,{head:lambda s:step(s,False),back+4:lambda s:step(s,True)},8)
    require(set(predecessors[head])=={head-4,back} and set(predecessors[head+4])=={head}
            and set(predecessors[root])=={head+4},'unchecked entry to the FORS acquire or append')
    for pc in [*range(first+4,head,4),*range(after+4,back+4,4)]:
        require(set(predecessors[pc])=={pc-4},'unchecked entry into FORS cursor setup or advance')
