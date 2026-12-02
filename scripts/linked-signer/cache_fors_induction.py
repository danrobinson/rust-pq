"""Prove recursive FORS calls on the concrete ABI layouts reached in the image."""
from copy import copy
from dataclasses import dataclass

from driver import page_chunks
from wots_chains import agrees,angr,blob,c,integer,require,unsigned,wrbytes


@dataclass(frozen=True)
class NodeFrame:
    entry: int
    stack: int
    resume: int
    output: int
    address: int
    indices: int
    seeds: tuple[int, ...]
    height: int


def certify(env,state,a,k):
    from cache_fors_producers import check,subtree_fits
    n = env.n
    j = 5 if n==16 else 3
    def reg(i):
        return integer(state,getattr(state.regs,f'x{i}'))
    frame = NodeFrame(state.addr,integer(state,state.regs.sp),integer(state,state.regs.lr),
                      reg(0),reg(j),reg(j+1),() if n==16 else (reg(1),reg(2)),reg(j+2))
    require(0<=frame.height<a<=14,'uncertifiable FORS height')
    if frame in env.fors_frames:
        return env.fors_frames[frame]

    # Every register and every byte outside the explicit input operands starts
    # arbitrary. Keep the actual addresses and return PC, including stack aliases.
    proof = copy(env)
    proof.fors_child_calls = {}
    bindings = copy(env.packed_lanes)
    bindings.inputs,bindings.definitions = {},{}
    proof.packed_lanes = bindings
    s = proof.blank(frame.entry)
    s.regs.sp,s.regs.lr,s.regs.x0 = frame.stack,frame.resume,frame.output
    seeds = [blob('induction_seed',n) for _ in range(2)]
    if n==16:
        args = [w.reversed for seed in seeds for w in seed.chop(64)]
    else:
        args = list(frame.seeds)
        for at,seed in zip(args,seeds):
            wrbytes(s,at,seed)
    for i,value in enumerate([*args,frame.address,frame.indices,frame.height],1):
        setattr(s.regs,f'x{i}',value)
    wrbytes(s,frame.address,blob('induction_address',32))
    height = c.BVV(frame.height,32)
    indices = [blob('induction_index',4) for _ in range(8)]
    for i,idx in enumerate(indices):
        s.add_constraints(subtree_fits(idx,height))
        wrbytes(s,frame.indices+4*i,idx.reversed)

    regions = [(frame.output,8*n),(frame.address,32),(frame.indices,32),*((p,n) for p in frame.seeds)]
    low = frame.stack
    def track(st):
        nonlocal low
        low = min(low,integer(st,st.regs.sp))
    for event in ('mem_read','mem_write'):
        s.inspect.b(event,when=angr.BP_BEFORE,action=track)
    s.globals['fors_proof_floor'] = frame.stack
    ret,_ = check(proof,proof.zero,a,k,'node',state=s,induction=True)
    low = min(low,ret.globals['fors_proof_floor'])
    spans = [(lo,lo+size) for lo,size in regions]+[(low,frame.stack)]
    require(all(0<=lo<=hi<=2**64 for lo,hi in spans) and
            all(end<=start2 or end2<=start for i,(start,end) in enumerate(spans)
                for start2,end2 in spans[i+1:]),'overlapping FORS induction operands or scratch')
    require(all(hi<=base or base+size<=lo for lo,hi in spans
                for base,size,_ in env.image.sections.values()),'FORS frame overlaps the image')
    env.fors_frames[frame] = low
    return low


def apply_frame(env,state,a,k):
    from cache_fors_producers import subtree_fits
    j = 5 if env.n==16 else 3
    ids = integer(state,getattr(state.regs,f'x{j+1}'))
    height = getattr(state.regs,f'w{j+2}')
    for lane in range(8):
        agrees(state,subtree_fits(unsigned(state,ids+4*lane,4),height),True,
               'recursive FORS call does not meet the certified index bound')
    low = certify(env,state,a,k)
    stack = integer(state,state.regs.sp)
    if 'fors_proof_floor' in state.globals:
        state.globals['fors_proof_floor'] = min(state.globals['fors_proof_floor'],low)
    if 'stack_top' in state.globals:
        top = state.globals['stack_top']
        require(top-65536<=low<=stack<=top,'recursive FORS call escaped the private helper stack')
    if low<stack:
        # The callee may clobber its complete private stack. Its checked memory
        # footprint and output interval bound all writes in a returning call.
        for off,width in page_chunks(low,stack-low):
            state.memory.store(low+off,blob('retired_FORS_scratch',width),endness='Iend_BE',inspect=False)
