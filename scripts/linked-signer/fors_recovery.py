"""Connect both FORS loop exits to the linked recovery function's input slice."""
import angr
import claripy as c

from cell_drop import prove
from fors_output import loop_registers
from image import require
from output_reserve import volatile_return


class RecoverySlice:
    def __init__(self,code,names,paths,head,width):
        _,_,back = loop_registers(code,head+8,width)
        branch = code[back+4]
        require(branch.mnemonic=='b','unrecognized FORS loop exit')
        guard = code[branch.operands[0].imm]
        require(guard.mnemonic=='cmp','expected checked FORS slice boundary')
        self.zero = guard.reg_name(guard.operands[0].reg)
        targets = [(pc,names.get(i.operands[0].imm,b'')) for pc,i in code.items()
                   if pc in paths and i.mnemonic=='bl' and head<pc<head+512]
        (self.call,symbol), = [(pc,name) for pc,name in targets if b'16fors_pk_from_sigK' in name
                                or b'4fors3arm11pk_from_sigK' in name]
        require(f'Kj{width:x}_'.encode() in symbol,'FORS recovery digest width mismatch')
        self.shake = b'16fors_pk_from_sigK' in symbol
        self.decode = {pc for pc,name in targets if name.endswith(b'4util7base_2b')}
        self.ptr,self.length = ('x3','x4') if self.shake else ('x1','x2')
        sub, = [i for pc,i in code.items() if self.call-48<=pc<self.call and i.mnemonic=='sub'
                and i.op_str.startswith(self.length+', ')]
        self.prefix = sub.reg_name(sub.operands[2].reg)
        require({self.zero,self.prefix} <= {f'x{i}' for i in range(19,29)} and self.zero!=self.prefix,
                'FORS slice boundary must survive normal calls')
        self.code,self.paths = code,paths
        self.head,self.width = head,width
        self.visited = set()
        self.root_slots = set()

    def seed(self,s):
        setattr(s.regs,self.zero,0)
        setattr(s.regs,self.prefix,self.width)

    def returned(self,project,s,sp,fp_offset,scratch,ptr,length):
        # Continue each actual append return, retaining its data registers,
        # stack bytes and path constraints. The append hooks apply only up
        # through the committed length store.
        s = s.copy()
        for event in ('mem_read','mem_write'):
            s.inspect.remove_breakpoint(event,filter_func=lambda _:True)
            def frame(st,ev=event):
                delta = c.simplify(getattr(st.inspect,ev+'_address')-sp)
                size = getattr(st.inspect,ev+'_length')
                require(delta.concrete and delta.concrete_value+size<=fp_offset+16,
                        'FORS recovery preparation accesses outside the caller frame')
                setattr(st.inspect,ev+'_address',c.BVV(scratch+delta.concrete_value,64))
            s.inspect.b(event,when=angr.BP_BEFORE,action=frame)
        digits,count = c.BVS('decoded_fors_indices',64),c.BVS('decoded_fors_count',64)
        pending = [(s,0)]
        outcomes = set()
        while pending:
            t,steps = pending.pop()
            pc = t.addr
            if pc==self.head:
                prove(t,c.And(getattr(t.regs,self.zero)==0,getattr(t.regs,self.prefix)==self.width),
                      'FORS loop lost the initial randomizer length')
                outcomes.add(pc)
                continue
            if pc==self.call:
                root = c.simplify(t.regs.x8-sp)
                require(root.concrete and root.concrete_value+self.width<=fp_offset+16,
                        'FORS root result escaped the frame')
                self.root_slots.add(root.concrete_value)
                if self.shake:
                    prove(t,c.And(t.regs.x1==digits,t.regs.x2==count),'FORS recovery lost decoded index slice')
                prove(t,c.And(getattr(t.regs,self.ptr)==ptr+self.width,
                              getattr(t.regs,self.length)==length-self.width,c.UGE(length,self.width)),
                      'FORS recovery did not receive the committed signature suffix')
                outcomes.add(pc)
                continue
            self.visited.add(pc)
            require(pc in self.paths and steps<60,'FORS recovery preparation escaped its checked path')
            if pc in self.decode:
                ret = c.simplify(t.regs.x8-sp)
                require(ret.concrete and ret.concrete_value+24<=fp_offset+16,'invalid base_2b return slot')
                t.memory.store(scratch+ret.concrete_value,c.Concat(count,digits,c.BVS('decoded_capacity',64)),
                               endness='Iend_LE',inspect=False)
                volatile_return(t,pc+4)
                pending.append((t,steps+1))
            else:
                require(self.code[pc].mnemonic!='bl','unexpected call before FORS recovery')
                out = project.factory.successors(t,num_inst=1)
                require(out.flat_successors and not out.unconstrained_successors,'unresolved FORS recovery transition')
                pending.extend((child,steps+1) for child in out.flat_successors)
        require(outcomes=={self.head,self.call},'missing FORS recovery or loop continuation')
