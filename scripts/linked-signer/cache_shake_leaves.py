"""Check every Keccak input in the fused eight-key leaf generator against WOTS and SHAKE256."""
from copy import copy
from dataclasses import dataclass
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


@dataclass(frozen=True)
class LeafLayout:
    stack: int
    resume: int
    sk: int
    pk: int
    address: int
    dst: int
    total: int


def verify(env,count,zero,*,layout=None,offset=0):
    from driver import load_blocks,retire_frame,store_blocks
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
    sk,pk,ad = (layout.sk,layout.pk,layout.address) if layout else [KEY+0x810000+j*65536 for j in range(3)]
    seed,secret,native,base = blob('pk_seed',n),blob('sk_seed',n),blob('tree_address',32),blob('start',8)
    s = env.blank(begin)
    if layout:
        require(offset%8==0 and 0<=offset<layout.total and count==min(8,layout.total-offset),
                'incomplete induction group')
        s.regs.sp,s.regs.lr = layout.stack,layout.resume
        off0,after = c.BVV(offset,64),c.BVV(layout.total-offset-count,64)
        length = layout.total
    for at,v in ((sk,secret),(pk,seed),(ad,native)):
        wrbytes(s,at,v)
    dst = layout.dst+offset*n if layout else RESULT
    for j,v in enumerate((sk,pk,ad,base,dst-off0*n,length)):
        setattr(s.regs,f'x{j}',v)
    stack,resume = integer(s,s.regs.sp),integer(s,s.regs.lr)
    floor = stack
    domain = tuple(s.solver.constraints)
    abi = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    def guard(st,event):
        nonlocal floor
        sp = integer(st,st.regs.sp)
        floor = min(floor,sp)
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        spans = [(sp,stack),(dst,dst+n*count)]
        if event=='mem_read':
            cp,cs = env.const
            spans += [(cp,cp+cs),(sk,sk+n),(pk,pk+n),(ad,ad+32)]
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'fused WOTS leaf memory extent')
    guards = [(ev,s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda t,e=ev:guard(t,e)))
              for ev in ('mem_read','mem_write')]
    invariant = None
    head_seen = False
    def capture(st):
        sp = integer(st,st.regs.sp)
        return [st.regs.sp,*(getattr(st.regs,f'x{j}') for j in live_regs),
                *(getattr(st.regs,f'q{j}')[63:0] for j in range(8,16)),
                load(st,stack-96,96),*(load(st,sp+a,b-a) for a,b in local_spans)]
    def finish(st,backedge):
        require(len(outputs)==count and episode is None,'incomplete fused WOTS leaf range')
        for j,v in enumerate(outputs):
            agrees(st,load(st,dst+j*n,n),v,'returned fused WOTS leaf')
        if backedge:
            agrees(st,after!=0,True,'extra WOTS leaf iteration')
            agrees(st,getattr(st.regs,f'x{offset_reg}'),off0+8,'WOTS leaf iteration stride')
            for actual,expected in zip(capture(st),invariant,strict=True):
                agrees(st,actual,expected,'WOTS leaf back-edge invariant')
        else:
            agrees(st,after==0,True,'early WOTS leaf return')
            agrees(st,st.regs.sp,stack,'fused leaf SP')
            for j,v in enumerate(abi,18):
                agrees(st,getattr(st.regs,f'x{j}'),v,'fused leaf ABI')
            for j,v in enumerate(simd,8):
                agrees(st,getattr(st.regs,f'q{j}')[63:0],v,'fused leaf SIMD ABI')
    outputs,episode = [],None
    coverage = []
    pending = []
    for _ in range(6000*((count+7)//8)):
        pc = s.addr
        if pc==resume or (pc==loop and head_seen):
            finish(s,pc==loop)
            coverage.append(c.And(*s.solver.constraints))
            if not pending:
                require(not c.Solver().satisfiable(extra_constraints=[*domain,~c.Or(*coverage)]),'uncovered WOTS group')
                for ev,bp in guards:
                    s.inspect.remove_breakpoint(ev,bp=bp)
                return floor
            s = pending.pop()
            continue
        if pc==loop:
            head_seen = True
            agrees(s,getattr(s.regs,f'x{offset_reg}'),0,'initial WOTS group offset')
            sp = integer(s,s.regs.sp)
            invariant = capture(s)
            # The induction hypothesis supplies only the live bytes listed
            # above. Every other scratch value is arbitrary on re-entry.
            frame = [(sp+a,sp+b) for a,b in local_spans]+[(stack-96,stack)]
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
            agrees(s,load_blocks(s,p,1600),matrix(expected),'fused WOTS permutation input')
            top = integer(s,s.regs.sp)
            bottom = env.packed_lanes.frame(top,p)
            floor = min(floor,bottom)
            retire_frame(s,bottom,top)
            out = [env.packed_lanes.apply(v) for v in expected]
            if layout is not None:
                # The isolated step proof quantifies over these eight results.
                # The generator carries every live value into the next call.
                # Only its public application needs deferred leaf definitions.
                env.packed_lanes.inputs.clear()
                env.packed_lanes.definitions.clear()
            store_blocks(s,p,matrix(out))
            try:
                expected = episode.send(out)
            except StopIteration as complete:
                outputs.extend(complete.value[:active])
                episode = None
            return_call(s)
            s.history.trim()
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


def fill_certified(env,s,count):
    """Compose eight-leaf steps at their actual caller addresses and back edges."""
    from driver import retire_frame
    n = env.n
    begin = env.fun(b'4simd16fill_xmss_leaves'+f'Kj{n:x}_EB8_'.encode(),b'5cache9shake_ops')[0]
    require(s.addr==begin and 0<count<=512,'unsupported fused leaf induction entry')
    sk,pk,ad,dst = [integer(s,getattr(s.regs,f'x{i}')) for i in (0,1,2,4)]
    stack,resume = integer(s,s.regs.sp),integer(s,s.regs.lr)
    agrees(s,s.regs.x5,count,'wrong length at certified leaf fill')
    layout = LeafLayout(stack,resume,sk,pk,ad,dst,count)
    if layout not in env.leaf_frames:
        proof = copy(env)
        bindings = copy(env.packed_lanes)
        proof.packed_lanes = bindings
        low = stack
        for offset in range(0,count,8):
            # Each step starts with arbitrary seeds, base keypair and scratch.
            # Its result is quantified over all the local permutation bindings.
            bindings.inputs,bindings.definitions = {},{}
            low = min(low,verify(proof,min(8,count-offset),proof.zero,layout=layout,offset=offset))
        spans = [(low,stack),(dst,dst+count*n),(sk,sk+n),(pk,pk+n),(ad,ad+32)]
        require(all(0<=a<b<=2**64 for a,b in spans) and
                all(b<=x or y<=a for i,(a,b) in enumerate(spans) for x,y in spans[i+1:]),
                'overlapping leaf fill stack or operands')
        require(all(b<=base or base+length<=a for a,b in spans for base,length,_ in env.image.sections.values()),
                'leaf fill overlaps the image')
        env.leaf_frames[layout] = low
    low = env.leaf_frames[layout]
    if 'stack_top' in s.globals:
        require(s.globals['stack_top']-65536<=low<=stack<=s.globals['stack_top'],
                'leaf fill escaped the private helper stack')
    seed,secret,native,first = load(s,pk,n),load(s,sk,n),load(s,ad,28),s.regs.x3
    retire_frame(s,low,stack)
    leaves = []
    for j in range(count):
        # Projection of the certified group. Each packed lane's complete WOTS
        # computation depends only on the keypair index for that lane.
        value = blob('certified_wots_leaf',n)
        name, = value.variables
        env.wots_leaf_calls[name] = (value,seed,secret,native,(first+j)[31:0])
        wrbytes(s,dst+j*n,value)
        leaves.append(value)
    return_call(s)
    return s,leaves
