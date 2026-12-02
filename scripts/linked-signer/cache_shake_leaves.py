"""Check every Keccak input in the fused eight-key leaf generator against WOTS and SHAKE256."""
from reject import branch
from wots_chains import (KEY,STACK,RETURN,RESULT,agrees,angr,blob,c,integer,load,matrix,padded,
                         require,return_call,wrbytes)


def permutations(n,seed,secret,native,keys):
    """Yield a permutation's inputs and resume with eight independent results."""
    tree,layer = native.get_bytes(0,8).reversed,native.get_bytes(8,4).reversed
    def address(i,typ,chain,step):
        return c.Concat(layer,c.BVV(0,32),tree,c.BVV(typ,32),keys[i],c.BVV(chain,32),c.BVV(step,32))
    sponges = [(c.Concat(seed,address(i,1,0,0),c.BVV(0,(200-n-32)*8))).chop(64) for i in range(8)]
    pos = n//8+4
    for chain in range(2*n+3):
        states = yield [padded(c.Concat(seed,address(i,5,chain,0),secret)) for i in range(8)]
        for step in range(15):
            states = yield [padded(c.Concat(seed,address(i,0,chain,step),v.get_bytes(0,n))) for i,v in enumerate(states)]
        for w in range(0,n,8):
            for sponge,v in zip(sponges,states,strict=True):
                sponge[pos] ^= v.get_bytes(w,8)
            pos += 1
            if pos==17:
                new = yield [c.Concat(*sponge) for sponge in sponges]
                sponges = [v.chop(64) for v in new]
                pos = 0
    for sponge in sponges:
        sponge[pos] ^= c.BVV(b'\x1f'+bytes(7))
        sponge[16] ^= c.BVV(bytes(7)+b'\x80')
    states = yield [c.Concat(*sponge) for sponge in sponges]
    return [v.get_bytes(0,n) for v in states]


def verify(env,count,zero):
    n = env.n
    suffix = f'Kj{n:x}_EB8_'.encode()
    def fn(stem):
        return env.fun(b'4simd'+stem+suffix,b'5cache9shake_ops')
    begin,end = fn(b'16fill_xmss_leaves')
    # Translate an arbitrary iteration to one concrete output slice. A final
    # group can have any number of lanes, including after previous full groups.
    require(1<=count<=8,'invalid active WOTS lane count')
    loop_idx,offset_reg,live_regs,local_spans = {
        16:(44,9,(18,19,20,21,22,23,24,25,27,29),((0,32),(40,144),(152,176))),
        24:(42,23,(18,19,22,24,26,27,28,29),((0,128),(136,168))),
        32:(46,9,(18,19,20,22,23,24,26,27,28,29),((0,32),(40,192))),
    }[n]
    loop = begin+4*loop_idx
    off0 = c.BVS('preceding_groups',6).zero_extend(58)*8
    after = c.BVS('following_leaves',9).zero_extend(55) if count==8 else c.BVV(0,64)
    length = off0+count+after
    allowed = [(begin,end),fn(b'6header')]
    for pc in range(begin,end,4):
        word = int.from_bytes(env.image.read(b'__text',pc,4),'little')
        if word>>26==37:
            target = branch(pc,word)
            for name,addr in env.image.symbols:
                if addr==target and b'7try_map' in name:
                    allowed.append(env.fun(name,b''))
    sk,pk,ad = [KEY+0x810000+j*65536 for j in range(3)]
    seed,secret,native,base = blob('pk_seed',n),blob('sk_seed',n),blob('tree_address',32),blob('start',8)
    s = env.blank(begin)
    for at,v in ((sk,secret),(pk,seed),(ad,native)):
        wrbytes(s,at,v)
    for j,v in enumerate((sk,pk,ad,base,RESULT-off0*n,length)):
        setattr(s.regs,f'x{j}',v)
    abi = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    def guard(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),STACK),(RESULT,RESULT+n*count)]
        if event=='mem_read':
            cp,cs = env.const
            spans += [(cp,cp+cs),(sk,sk+n),(pk,pk+n),(ad,ad+32)]
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'fused WOTS leaf memory extent')
    for event in ('mem_read','mem_write'):
        s.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:guard(st,e))
    invariant = None
    head_seen = False
    def capture(st):
        sp = integer(st,st.regs.sp)
        return [st.regs.sp,*(getattr(st.regs,f'x{j}') for j in live_regs),
                *(getattr(st.regs,f'q{j}')[63:0] for j in range(8,16)),
                load(st,STACK-96,96),*(load(st,sp+a,b-a) for a,b in local_spans)]
    def finish(st,backedge):
        require(len(outputs)==count and episode is None,'incomplete fused WOTS leaf range')
        for j,v in enumerate(outputs):
            agrees(st,load(st,RESULT+j*n,n),v,'returned fused WOTS leaf')
        if backedge:
            agrees(st,after!=0,True,'extra WOTS leaf iteration')
            agrees(st,getattr(st.regs,f'x{offset_reg}'),off0+8,'WOTS leaf iteration stride')
            for actual,expected in zip(capture(st),invariant,strict=True):
                agrees(st,actual,expected,'WOTS leaf back-edge invariant')
        else:
            agrees(st,after==0,True,'early WOTS leaf return')
            agrees(st,st.regs.sp,STACK,'fused leaf SP')
            for j,v in enumerate(abi,18):
                agrees(st,getattr(st.regs,f'x{j}'),v,'fused leaf ABI')
            for j,v in enumerate(simd,8):
                agrees(st,getattr(st.regs,f'q{j}')[63:0],v,'fused leaf SIMD ABI')
    outputs,episode = [],None
    coverage = []
    pending = []
    for _ in range(6000*((count+7)//8)):
        pc = s.addr
        if pc==RETURN or (pc==loop and head_seen):
            finish(s,pc==loop)
            coverage.append(c.And(*s.solver.constraints))
            if not pending:
                require(not c.Solver().satisfiable(extra_constraints=[~c.Or(*coverage)]),'uncovered WOTS group')
                return
            s = pending.pop()
            continue
        if pc==loop:
            head_seen = True
            agrees(s,getattr(s.regs,f'x{offset_reg}'),0,'initial WOTS group offset')
            sp = integer(s,s.regs.sp)
            invariant = capture(s)
            # The induction hypothesis supplies only the live bytes listed
            # above. Every other scratch value is arbitrary on re-entry.
            frame = [(sp+a,sp+b) for a,b in local_spans]+[(STACK-96,STACK)]
            for (_,a),(b,_) in zip([(sp,sp),*frame],frame):
                if a<b:
                    wrbytes(s,a,blob('previous_group_scratch',b-a))
            for j in range(31):
                if j not in live_regs:
                    setattr(s.regs,f'x{j}',blob('previous_group_reg',8))
            for j in range(32):
                old = getattr(s.regs,f'q{j}')
                setattr(s.regs,f'q{j}',c.Concat(blob('old_upper',8),old[63:0]) if 8<=j<16 else blob('old_vector',16))
            s.regs.cc_op,s.regs.cc_dep1,s.regs.cc_dep2,s.regs.cc_ndep = 0,blob('old_nzcv',8),0,0
            setattr(s.regs,f'x{offset_reg}',off0)
        if pc==env.permute:
            if episode is None:
                off = len(outputs)
                require(off<count,'extra fused leaf batch')
                active = min(8,count-off)
                keys = [(base+off0+off+min(j,active-1))[31:0] for j in range(8)]
                episode = permutations(n,seed,secret,native,keys)
                expected = next(episode)
            p = integer(s,s.regs.x0)
            agrees(s,load(s,p,1600),matrix(expected),'fused WOTS permutation input')
            out = [blob('permutation_result',200) for j in range(8)]
            wrbytes(s,p,matrix(out))
            try:
                expected = episode.send(out)
            except StopIteration as complete:
                outputs.extend(complete.value[:active])
                episode = None
            return_call(s)
        elif pc==zero:
            length = integer(s,s.regs.x1)
            require(0<length<=1600,'fused leaf bzero length')
            wrbytes(s,integer(s,s.regs.x0),c.BVV(0,8*length))
            return_call(s)
        elif pc in env.stubs:
            env.library(s)
        else:
            require(any(lo<=pc<hi for lo,hi in allowed),f'unknown fused WOTS callee {pc:#x}')
            nx = env.project.factory.successors(s,extra_stop_points={loop})
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved fused leaf path')
            if len(nx.flat_successors)>1:
                require(count==8 and len(outputs)==8 and not pending and len(nx.flat_successors)==2,
                        'unexpected branch inside WOTS leaf computation')
                pending.append(nx.flat_successors[1])
            s = nx.flat_successors[0]
    raise ValueError('fused WOTS leaf batch failed to return')
