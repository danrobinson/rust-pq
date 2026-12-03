"""Bind the native weighted queue projection and returned descriptor to JobCollect."""
from wots_chains import STACK,agrees,blob,c,integer,put,require,return_call,unsigned
from capstone import Cs,CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN


def verify(env,shake):
    n = env.n
    stem = b'9shake_ops' if shake else b'8sha2_ops'
    pc,words = env.image.function(f'16sign_from_digestKj{n:x}_EB6_'.encode(),stem)
    dis = Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    dis.detail = True
    code = list(dis.disasm(b''.join(w.to_bytes(4,'little') for w in words),pc))
    h = next(j for j,i in enumerate(code) if i.mnemonic=='umulh')
    head = h+7
    entry = h-(5 if shake else 6)
    endloop = head+7
    def reg(i,j):
        return code[i].reg_name(code[i].operands[j].reg)
    def expect(i,op,args):
        require((code[i].mnemonic,code[i].op_str)==(op,args),'wrong native job projection at '+str(i))
    orig = code[entry].operands[-1].mem.disp-(0 if shake else 8)
    result = orig+24
    basereg,cursor = reg(h+2,1),reg(h+2,0)
    oldsize = reg(h-3,0)
    # packedCapacity proves the quotient returned by these three instructions.
    expect(h-3,'lsl',f'{oldsize}, x8, #5')
    expect(h-2,'mov','x10, #-0x5555555555555556')
    expect(h-1,'movk','x10, #0xaaab')
    expect(h,'umulh',f'x10, {oldsize}, x10')
    expect(h+1,'lsr','x19, x10, #4')
    require(code[h+3].mnemonic=='cbz' and code[h+3].operands[1].imm==pc+endloop*4,'wrong empty-queue branch')
    # Both source loads precede the overlapping destination stores. This is
    # precisely the old-buffer operation ParallelCached.JobCollect.move.
    expect(head,'ldr','q0, [x10]')
    expect(head+1,'ldr','x11, [x10, #0x10]')
    expect(head+2,'str',f'x11, [{cursor}, #0x10]')
    expect(head+3,'str',f'q0, [{cursor}], #0x18')
    expect(head+4,'add','x10, x10, #0x20')
    expect(head+5,'subs','x9, x9, #0x20')
    require(code[head+6].mnemonic=='b.ne' and code[head+6].operands[0].imm==pc+4*head,'incorrect compaction back edge')
    # A descriptor at orig and a count of zero or more live rows determine
    # both cursors and the number of bytes left at entry to the checked loop.
    base = blob('weighted_row_base',8)
    count = c.BVS('weighted_rows',58).zero_extend(6)
    cap = c.BVS('weighted_capacity',58).zero_extend(6)
    def state(i):
        s = env.blank(pc+4*i)
        s.regs.sp = STACK-4096
        return s
    s = state(entry)
    s.add_constraints(c.ULE(count,cap),base!=0)
    for j,v in enumerate((cap,base,count)):
        put(s,STACK-4096+orig+j*8,v,8)
    def walk(origin,stops,hook=None):
        pending,ends = [(origin,0)],[]
        while pending:
            st,i = pending.pop()
            if st.addr in stops:
                ends.append(st)
                continue
            require(i<100,'native queue projection did not reach cut')
            if hook and hook(st):
                pending.append((st,i+1))
                continue
            require(pc<=st.addr<pc+4*len(words),'queue entered unexpected callee')
            nx = env.project.factory.successors(st,extra_stop_points=stops)
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved queue projection branch')
            pending.extend((k,i+1) for k in nx.flat_successors)
        require(not c.Solver().satisfiable(extra_constraints=[*origin.solver.constraints,
                ~c.Or(*(c.And(*x.solver.constraints) for x in ends))]),'restricted queue inputs')
        return ends
    new = ((cap*32).zero_extend(64)*c.BVV(12297829382473034411,128))[127:68].zero_extend(4)
    for st in walk(s,{pc+4*j for j in (head,endloop)}):
        copying = st.addr==pc+4*head
        agrees(st,count!=0,copying,'wrong job projection entry')
        agrees(st,st.regs.x19,new,'wrong native destination capacity')
        agrees(st,getattr(st.regs,oldsize),cap*32,'wrong old allocation layout')
        agrees(st,getattr(st.regs,basereg),base,'wrong input queue pointer')
        agrees(st,getattr(st.regs,cursor),base,'wrong output cursor')
        if copying:
            agrees(st,st.regs.x10,base+8,'wrong weighted payload start')
            agrees(st,st.regs.x9,count*32,'wrong number of source bytes')

    realloc, = [a for name,a in env.image.symbols if name.endswith(b'___rust_realloc')]
    length_store = next(i for i in range(endloop,len(code)) if code[i].mnemonic=='str' and
                        code[i].op_str==f'x8, [sp, #{result+16:#x}]')
    length_sub = next(i for i in range(length_store-10,length_store) if code[i].mnemonic=='sub' and
                      code[i].op_str==f'x8, {cursor}, {basereg}')
    expect(length_sub+1,'lsr','x8, x8, #3')
    expect(length_sub+2,'mov','x9, #-0x5555555555555556')
    expect(length_sub+3,'movk','x9, #0xaaab')
    expect(length_sub+4,'mul','x8, x8, x9')
    # Generalize the prior capacity by its residue modulo three. Exactly
    # 4*q+r packed rows fit in the allocation for 3*q+r weighted rows.
    for r in range(3):
        q = c.BVS('capacity_quotient',57).zero_extend(7)
        oldcap,newcap = 3*q+r,4*q+r
        st = state(endloop)
        st.add_constraints(c.ULT(oldcap,1<<58),c.ULE(count,oldcap),base!=0)
        setattr(st.regs,basereg,base)
        setattr(st.regs,cursor,base+count*24)
        setattr(st.regs,oldsize,oldcap*32)
        st.regs.x19,st.regs.x8 = newcap,oldcap
        fresh = blob('resized_allocation',8)
        st.add_constraints(fresh!=0)
        st.globals['resized'] = False
        def resize(t):
            if t.addr!=realloc:
                return False
            require(not t.globals['resized'],'duplicate queue resize')
            for j,v in enumerate((base,oldcap*32,8,newcap*24)):
                agrees(t,getattr(t.regs,f'x{j}'),v,'wrong job vector resize argument')
            t.globals['resized'] = True
            return_call(t,fresh)
            return True
        for t in walk(st,{pc+4*(length_store+1)},resize):
            require(t.globals['resized']==bool(r),'incorrect shrink path')
            agrees(t,unsigned(t,t.regs.sp+result),newcap,'wrong job vector capacity')
            agrees(t,unsigned(t,t.regs.sp+result+8),fresh if r else base,'wrong job vector storage')
            # packedLength establishes this expression equals the source length.
            value = c.LShR(count*24,3)*12297829382473034411
            agrees(t,unsigned(t,t.regs.sp+result+16),value,'wrong job vector length')
    return result
