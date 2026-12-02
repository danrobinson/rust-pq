"""Identify the two layer comparisons and the Option slice test dispatching authentication."""
from output_randomizer import argument_locations
from image import require


class LayerChoice:
    def __init__(self,project,code,edges,predecessors,start,frame,fp_offset,diverging,loops,bulk,advance):
        heads = {loop.head:i for i,loop in enumerate(loops)}
        def outcomes(entry):
            pending = [entry]
            seen,ends = set(),set()
            while pending:
                pc = pending.pop()
                if pc in seen or pc==advance or pc not in code:
                    continue
                seen.add(pc)
                if pc in heads:
                    ends.add(heads[pc])
                elif not (code[pc].mnemonic=='bl' and code[pc].operands[0].imm in diverging):
                    pending.extend(edges[pc])
            return seen,ends
        live,all_rows = outcomes(bulk)
        require(all_rows==set(range(4)),'missing authentication dispatch route')
        self.branches = []
        for pc in sorted(live):
            if len(edges[pc])!=2 or pc in heads:
                continue
            sides = [outcomes(q)[1] for q in edges[pc]]
            if not all(sides) or sides[0]==sides[1]:
                continue
            require(sides[0].isdisjoint(sides[1]),'ambiguous authentication dispatch branches')
            i = code[pc]
            at = pc
            if i.mnemonic in ('cbz','cbnz'):
                locations = argument_locations(project,code,edges,predecessors,start,frame,fp_offset,{pc},diverging,0)
                opt = i.reg_name(i.operands[0].reg)
                require(opt in locations[pc],'layer decision lost incoming optional cache pointer')
                operands = None
            else:
                while code[at-4].mnemonic in ('ldr','ldp'):
                    require(set(predecessors[at])=={at-4},'unchecked entry after dispatch flags')
                    at -= 4
                cmp = code[at-4]
                require(i.mnemonic in ('b.ne','b.eq') and cmp.mnemonic=='cmp' and
                        set(predecessors[at])=={at-4},'unexpected authentication layer comparison')
                operands = [cmp.reg_name(op.reg) for op in cmp.operands]
                require(all(r.startswith('x') for r in operands),'truncated layer decision')
            self.branches.append((at,i.mnemonic,operands,sides))
        require(len(self.branches)==3 and sum(regs is None for _,_,regs,_ in self.branches)==1,
                'unexpected number of authentication dispatch conditions')

    def check(self,states,layer,depths):
        for pc,op,regs,sides in self.branches:
            if regs:
                left,right = [states[pc-4].get(r) for r in regs]
                require(left is not None and right is not None,'lost layer or depth at native dispatch')
            for lane,depth in enumerate(depths):
                if layer>=depth:
                    continue
                for hit in (False,True):
                    desired = 0 if layer+1==depth else (1 if hit else 3) if layer+2==depth else 2
                    if desired not in sides[0]|sides[1]:
                        continue
                    taken = ((left[lane]==right[lane])==(op=='b.eq') if regs else (not hit)==(op=='cbz'))
                    require(desired in sides[int(taken)],'incorrect top, penultimate, or active layer dispatch')

    @staticmethod
    def check_recovery(code,states,layer,depths,back,advance,predecessors):
        pc = back+4
        for _ in range(10):
            ins = code[pc]
            if ins.mnemonic=='b.hs':
                break
            require(ins.mnemonic in ('b','ldr','ldp','mov','cmp'),'unexpected ordinary layer recovery guard')
            pc = ins.operands[0].imm if ins.mnemonic=='b' else pc+4
        at = pc
        while code[at-4].mnemonic in ('ldr','ldp'):
            require(set(predecessors[at])=={at-4},'unchecked entry after recovery flags')
            at -= 4
        cmp = code[at-4]
        require(code[pc].mnemonic=='b.hs' and cmp.mnemonic=='cmp' and set(predecessors[at])=={at-4}
                and code[pc].operands[0].imm<=advance,'unexpected active recovery skip')
        left,right = [states[cmp.address].get(cmp.reg_name(op.reg)) for op in cmp.operands]
        require(left is not None and right is not None,'unknown active recovery comparator')
        for lane,d in enumerate(depths):
            if layer+2<d:
                require(left[lane]<right[lane],'nonfinal active layer skipped root recovery')
