"""Verify one native cached-tree sibling calculation, append and height step."""
import angr
import claripy as c

from cell_drop import prove, walk
from image import require


class CachedRows:
    def __init__(self,project,code,paths,predecessors,root,header,fp_offset,width):
        self.project,self.predecessors,self.width = project,predecessors,width
        guard = root+12
        self.head, = [p for p in range(root-64,root,4) if code[p].mnemonic=='lsr'
                      and code[p].op_str.startswith('w8,')]
        back, = [code[p] for p in range(guard+8,guard+144,4) if code[p].mnemonic=='b.ne'
                 and code[p].operands[0].imm==self.head]
        self.back = back.address
        shift, = [code[p] for p in range(self.head,root,4) if code[p].mnemonic=='lsl']
        def reg(ins,i):
            return ins.reg_name(ins.operands[i].reg)
        self.hreg,self.leafreg = [reg(code[self.head],i) for i in (2,1)]
        self.leftreg = reg(shift,2)
        self.minusreg = reg(shift,1)
        self.upperreg = reg(code[shift.address+4],2)
        cmp = code[root-8]
        require(cmp.mnemonic=='cmp' and code[root-4].mnemonic=='b.hs','missing cached-tree bounds check')
        self.idxreg = reg(cmp,0)
        self.lengthreg = reg(cmp,1)
        self.stable = {}
        self.left,self.height,self.leaf = [c.BVS(n,32) for n in ('tree_exponent','tree_height','tree_leaf')]
        self.ptr,self.length,self.upper = [c.BVS(n,64) for n in ('tree_nodes','tree_length','tree_level_base')]
        self.stable[self.leafreg] = self.leaf
        self.stable[self.upperreg] = self.upper
        if self.minusreg!='x9':
            self.stable[self.minusreg] = c.BVV(-1,64)
        mul = [code[p] for p in range(guard+8,back.address,4) if code[p].mnemonic=='madd']
        if width==24:
            madd, = mul
            self.widthreg = reg(madd,2)
            self.stable[self.widthreg] = c.BVV(width,64)
        def frame(ins):
            mem = ins.operands[-1].mem
            base = ins.reg_name(mem.base)
            if base not in ('sp','fp','x29') or mem.index:
                return None
            return mem.disp+(0 if base=='sp' else fp_offset)
        locations = [frame(code[p]) for p in range(guard+8,back.address,4) if code[p].mnemonic in ('ldr','ldur')
                     and code[p].op_str.startswith('x')]
        self.slot, = [off for off in locations if off is not None and not header<=off<header+24]
        self.index = (c.ZeroExt(32,c.LShR(self.leaf,self.height & 31)^1)+self.upper+
                      (c.BVV(-1,64) << (c.ZeroExt(32,self.left)&63)))
        st = self.state(self.head)
        st.regs.sp,st.regs.x29 = 0x70000000,0x70000000+fp_offset
        previous = code[root-12]
        if previous.mnemonic=='ldr' and reg(previous,0)==self.lengthreg:
            self.bound_location = frame(previous)
            st.memory.store(0x70000000+self.bound_location,self.length,endness='Iend_LE')
        else:
            self.bound_location = self.lengthreg
            self.stable[self.lengthreg] = self.length
        self.registers(st)
        fail = code[root-4].operands[0].imm
        require(fail not in paths,'cache bounds failure reaches normal cleanup')
        walk(project,st,{root:lambda s:prove(s,c.And(getattr(s.regs,self.idxreg)==self.index,
              c.ULT(self.index,self.length),self.preserved(s,self.height)),
              'cached sibling index or length is incorrect'),
              fail:lambda s:prove(s,c.UGE(self.index,self.length),'cached sibling index or length is incorrect')},16)
        for p in range(self.head+4,root+4,4):
            require(set(predecessors[p])=={p-4},'unchecked entry into cached sibling calculation')

    def state(self,pc):
        return self.project.factory.blank_state(addr=pc,add_options={
            angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})

    def registers(self,s):
        for reg,value in self.stable.items():
            setattr(s.regs,reg,value)
        setattr(s.regs,self.leftreg,c.ZeroExt(32,self.left))
        setattr(s.regs,self.hreg,self.height)

    def preserved(self,s,h):
        return c.And(getattr(s.regs,self.hreg)==h,getattr(s.regs,self.leftreg)==c.ZeroExt(32,self.left),
                     *[getattr(s.regs,reg)==value for reg,value in self.stable.items()])

    def seed(self,s,scratch):
        self.registers(s)
        setattr(s.regs,self.idxreg,self.index)
        s.memory.store(scratch+self.slot,self.ptr,endness='Iend_LE')

    def copied(self,s,address):
        prove(s,c.And(address==self.ptr+self.index*self.width,self.preserved(s,self.height+1)),
              'cached append used another sibling or lost its height')

    def step(self,after):
        s = self.state(after)
        self.registers(s)
        def stopped(t,finished):
            prove(t,c.And(getattr(t.regs,self.leftreg)==c.ZeroExt(32,self.left-1),
                          (self.left==2)==finished,getattr(t.regs,self.hreg)==self.height,
                          *[getattr(t.regs,r)==v for r,v in self.stable.items()]),
                  'cached sibling loop stopped at the wrong height')
        walk(self.project,s,{self.head:lambda t:stopped(t,False),self.back+4:lambda t:stopped(t,True)},8)
        for pc in range(after,self.back+4,4):
            require(set(self.predecessors[pc])=={pc-4},'unchecked entry into cached height advance')
