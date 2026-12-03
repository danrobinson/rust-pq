"""Check the counted authentication-row loop over the captured XMSS vector."""
import angr
import claripy as c

from cell_drop import prove, walk
from image import require


class AuthRows:
    def __init__(self,project,code,paths,predecessors,root,header,width):
        self.project,self.width = project,width
        self.predecessors = predecessors
        self.head = root-28
        self.index,self.offset,self.left = [c.BVS(n,64) for n in ('xmss_index','xmss_offset','auth_remaining')]
        self.base,self.count = c.BVS('xmss_base',64),c.BVS('xmss_length',64)
        cmp,add,load,branch = [code[root+i] for i in (-24,-12,-8,-4)]
        require(cmp.mnemonic=='cmp' and add.mnemonic=='add' and branch.mnemonic=='cbnz'
                and branch.op_str.startswith('x8,') and load.mnemonic in ('ldapr','ldapur')
                and load.op_str.startswith('x8, ['),'unrecognized XMSS acquire or index check')
        def reg(ins,i):
            return ins.reg_name(ins.operands[i].reg)
        self.index_reg = reg(cmp,0)
        self.offset_reg = reg(add,2)
        self.base_reg = reg(add,1) if width==24 else reg(add,0)
        back, = [code[p] for p in range(root+4,root+148,4) if code[p].mnemonic=='b.ne'
                 and code[p].operands[0].imm==self.head]
        self.back = back.address
        sub = code[self.back-4]
        self.count_reg = reg(sub,0)
        regs = {self.base_reg,self.index_reg,self.offset_reg,self.count_reg}
        require(len(regs)==4 and regs<={f'x{i}' for i in range(19,29)} and sub.mnemonic=='subs',
                'unexpected XMSS iterator registers')
        s = self.state(self.head)
        s.regs.sp = 0x70000000
        for off,value in enumerate((self.count,self.base,self.count)):
            s.memory.store(0x70000000+header+8*off,value,endness='Iend_LE')
        self.counters(s)
        fail = code[root-20].operands[-1].imm
        reject = branch.operands[-1].imm
        require(fail not in paths and reject not in paths,'XMSS bounds or acquire failure reached cleanup')
        mem = load.operands[1].mem
        require(not mem.index and not load.writeback,'unexpected XMSS acquire addressing')
        def acquired(t):
            addr = getattr(t.regs,load.reg_name(mem.base))+mem.disp
            prove(t,c.And(c.ULT(self.index,self.count),addr==self.base+self.offset+(0 if width==24 else width),
                          getattr(t.regs,self.base_reg)==self.row_base(),self.unchanged(t)),
                  'XMSS flag does not belong to the indexed captured cell')
        walk(project,s,{load.address:acquired,fail:lambda t:prove(t,c.UGE(self.index,self.count),
                                                                  'XMSS discarded an in-range index')},8)
        for pc in range(self.head+4,root+4,4):
            require(set(predecessors[pc])=={pc-4},'unchecked entry before XMSS payload copy')

    def state(self,pc):
        return self.project.factory.blank_state(addr=pc,add_options={
            angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})

    def counters(self,s):
        for reg,value in zip((self.index_reg,self.offset_reg,self.count_reg),(self.index,self.offset,self.left)):
            setattr(s.regs,reg,value)

    def unchanged(self,s):
        return c.And(getattr(s.regs,self.index_reg)==self.index,getattr(s.regs,self.offset_reg)==self.offset,
                     getattr(s.regs,self.count_reg)==self.left)

    def row_base(self):
        return self.base if self.width==24 else self.base+self.offset

    def seed(self,s):
        self.counters(s)
        setattr(s.regs,self.base_reg,self.row_base())

    def copied(self,s,address):
        prove(s,c.And(self.unchanged(s),address==self.base+self.offset+(8 if self.width==24 else 0)),
              'XMSS append lost its iterator or selected another payload')

    def step(self,after):
        s = self.state(after)
        self.counters(s)
        def done(t,finished):
            prove(t,c.And(getattr(t.regs,self.index_reg)==self.index+1,
                          getattr(t.regs,self.offset_reg)==self.offset+self.width+8,
                          getattr(t.regs,self.count_reg)==self.left-1,(self.left==1)==finished),
                  'XMSS back edge lost or repeated an authentication row')
        walk(self.project,s,{self.head:lambda t:done(t,False),self.back+4:lambda t:done(t,True)},6)
        for pc in range(after,self.back+4,4):
            require(set(self.predecessors[pc])=={pc-4},'unchecked entry into XMSS iterator advance')
