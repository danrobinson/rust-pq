"""Replay packed XMSS parent hashes, including the short final groups."""
from reject import branch
from wots_chains import (KEY,STACK,RESULT,RETURN,agrees,angr,blob,c,integer,load,matrix,padded,
                         require,return_call,wrbytes)


def verify(env,count,zero,*,caller=None):
    from driver import load_blocks,retire_frame,store_blocks
    n = env.n
    def fn(stem):
        return env.fun(b'4simd'+stem+f'Kj{n:x}_EB8_'.encode(),b'5cache9shake_ops')
    begin,end = fn(b'10hash_pairs')
    allowed = [(begin,end),fn(b'6header'),fn(b'4pair')]
    for pc in range(begin,end,4):
        word = int.from_bytes(env.image.read(b'__text',pc,4),'little')
        if word>>26==37:
            target = branch(pc,word)
            for name,addr in env.image.symbols:
                if addr==target and b'7try_map' in name:
                    allowed.append(env.fun(name,b''))
    if caller is None:
        s = env.blank(begin)
        pk,ad,src = [KEY+0x170000+j*65536 for j in range(3)]
        seed,native,base,height = blob('public_seed',n),blob('native_address',32),blob('base',8),blob('height',4)
        children = [blob('child',n) for _ in range(2*count)]
        wrbytes(s,pk,seed)
        wrbytes(s,ad,native)
        for j,child in enumerate(children):
            wrbytes(s,src+j*n,child)
        for j,v in enumerate((pk,ad,height.zero_extend(32),base,src,2*count,RESULT,count)):
            setattr(s.regs,f'x{j}',v)
    else:
        s = caller
        require(s.addr==begin,'incorrect live SHAKE parent entry')
        pk,ad,src = [integer(s,v) for v in (s.regs.x0,s.regs.x1,s.regs.x4)]
        agrees(s,s.regs.x5,2*count,'incorrect live child count')
        agrees(s,s.regs.x7,count,'incorrect live parent count')
        seed,native = load(s,pk,n),load(s,ad,28)
        height,base = s.regs.w2,s.regs.x3
        children = [load(s,src+j*n,n) for j in range(2*count)]
    tree,layer = native.get_bytes(0,8).reversed,native.get_bytes(8,4).reversed
    stack,dst,resume = [integer(s,v) for v in (s.regs.sp,s.regs.x6,s.regs.lr)]
    domain = tuple(s.solver.constraints)
    abi = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    def guard(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),stack),(dst,dst+count*n)]
        if event=='mem_read':
            cp,cs = env.const
            spans += [(cp,cp+cs),(ad,ad+32),(pk,pk+n),(src,src+n*2*count)]
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'SHAKE XMSS parent memory extent')
    guards = [(ev,s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda t,e=ev:guard(t,e)))
              for ev in ('mem_read','mem_write')]
    outputs = []
    for _ in range(170*(count//8+1)):
        pc = s.addr
        if pc==resume:
            require(len(outputs)==count,'missing SHAKE parent')
            expected = c.Concat(*outputs) if count>1 else outputs[0]
            agrees(s,load_blocks(s,dst,count*n),expected,'returned SHAKE parent array')
            agrees(s,s.regs.sp,stack,'SHAKE parent SP')
            for j,v in enumerate(abi,18):
                agrees(s,getattr(s.regs,f'x{j}'),v,'SHAKE parent ABI')
            for j,v in enumerate(simd,8):
                agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'SHAKE parent SIMD ABI')
            require(not c.Solver().satisfiable(extra_constraints=[*domain,~c.And(*s.solver.constraints)]),
                    'SHAKE parent replay restricted its inputs')
            for ev,bp in guards:
                s.inspect.remove_breakpoint(ev,bp=bp)
            return s,expected
        if pc==env.permute:
            off = len(outputs)
            require(off<count,'extra parent permutation')
            active = min(8,count-off)
            lanes = []
            for j in range(8):
                idx = off+min(j,active-1)
                adr = c.Concat(layer,c.BVV(0,32),tree,c.BVV(2,32),c.BVV(0,32),height,(base+idx)[31:0])
                lanes.append(padded(c.Concat(seed,adr,children[2*idx],children[2*idx+1])))
            p = integer(s,s.regs.x0)
            packed = matrix(lanes)
            for offset in range(0,1600,8):
                agrees(s,load(s,p+offset,8),packed.get_bytes(offset,8),'XMSS packed parent permutation word')
            top = integer(s,s.regs.sp)
            retire_frame(s,env.packed_lanes.frame(top,p),top)
            hashes = [env.packed_lanes.apply(lane) for lane in lanes]
            store_blocks(s,p,matrix(hashes))
            outputs.extend(v.get_bytes(0,n) for v in hashes[:active])
            return_call(s)
        elif pc==zero:
            length = integer(s,s.regs.x1)
            require(0<length<=1600,'SHAKE parent bzero length')
            wrbytes(s,integer(s,s.regs.x0),c.BVV(0,8*length))
            return_call(s)
        elif pc in env.stubs:
            env.library(s)
        else:
            require(any(lo<=pc<hi for lo,hi in allowed),f'unknown SHAKE parent callee {pc:#x}')
            nx = env.project.factory.successors(s)
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'input-dependent parent branch')
            s = nx.flat_successors[0]
    raise ValueError('SHAKE parent group failed to return')
