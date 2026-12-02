"""Check all SHA-256 compression rounds in linked FORS leaf recovery at each width."""
from wots_chains import (KEY, STACK, RESULT, RETURN, agrees, b32, blob, c, integer, load,
                         put, require, wrbytes, angr)
from segmented import Compression


def verify(env,path,height,count,level=None):
    n = env.n
    hctx,addr,sig,ids = [KEY+0x100000+i*65536 for i in range(4)]
    suffix = f'Kj{n:x}_EB6_'.encode()
    parent = level is not None
    if parent:
        require(n==16 and 0<=level<height,'invalid SHA-256 parent level')
    body = b'18fors_path_level_16' if parent else b'18fors_verify_leaves'+suffix
    step = b'17step4_shared_head'+(b'Kj20_EB6_' if parent else suffix)
    funcs = [env.image.function(stem,b'8arm_wide') for stem in (body,step)]
    s = env.blank(funcs[0][0])
    length = count*(height+1)*n
    for j,v in enumerate((hctx,addr,sig,length,ids,count,RESULT,count)):
        setattr(s.regs,f'x{j}',v)
    put(s,STACK,height,8)
    if parent:
        put(s,STACK+8,level,8)
    tree,layer,kp = blob('tree',8),blob('layer',4),blob('keypair',4)
    put(s,addr,c.Concat(b32(0),b32(0),kp,b32(3),layer,tree),28)
    initial = [blob('sha256_seed_word',4) for _ in range(8)]
    wrbytes(s,hctx,c.Concat(*(v.reversed for v in initial)))
    circuit = Compression(16,None)
    expected = []
    indices = []
    for j in range(count):
        idx,secret = blob('fors_leaf_index',4),blob('fors_secret',n)
        put(s,ids+j*4,idx,4)
        if parent:
            sibling = blob('fors_sibling',n)
            wrbytes(s,sig+(j*(height+1)+1+level)*n,sibling)
            wrbytes(s,RESULT+j*n,secret)
            data = c.If(idx[0:0]==0,c.Concat(secret,sibling),c.Concat(sibling,secret))
            idx = c.LShR(idx,1)
        else:
            data = secret
            wrbytes(s,sig+j*n*(height+1),secret)
        indices.append(idx)
        msg = c.Concat(layer[7:0],tree,c.BVV(3,8),kp,b32(level+1 if parent else 0),idx,data)
        used = msg.size()//8
        padding = bytes([128])+bytes(61-used)+((64+used)*8).to_bytes(2,'big')
        expected.append(c.Concat(*circuit.block(initial,c.Concat(msg,c.BVV(padding)))).get_bytes(0,n))
    for pc,words in funcs:
        circuit.hooks(env.project,path,pc,words)
    regs = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    vec = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    const,extent = env.const
    def access(st,ev):
        p = integer(st,getattr(st.inspect,ev+'_address'))
        length = getattr(st.inspect,ev+'_length')
        if length is None:
            length = getattr(st.inspect,ev+'_expr').size()//8
        ranges = [(integer(st,st.regs.sp),STACK),(RESULT,RESULT+count*n)]
        if parent:
            ranges.append((ids,ids+count*4))
        if ev=='mem_read':
            ranges.extend(((STACK,STACK+(16 if parent else 8)),(hctx,hctx+32),(addr,addr+32),(sig,sig+count*(height+1)*n),
                           (ids,ids+count*4),(const,const+extent)))
        require(any(a<=p and p+length<=b for a,b in ranges),'FORS leaf native memory extent')
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:access(st,e))
    for _ in range(20000):
        if s.addr==RETURN:
            break
        require(any(a<=s.addr<a+4*len(w) for a,w in funcs),'unexpected FORS leaf callee')
        nxt = env.project.factory.successors(s)
        require(len(nxt.flat_successors)==1 and not nxt.unconstrained_successors,'unresolved FORS leaf control')
        s, = nxt.flat_successors
    require(s.addr==RETURN and not s.solver.constraints,'incomplete FORS leaf recovery')
    for j,val in enumerate(expected):
        agrees(s,load(s,RESULT+j*n,n),val,'FORS path digest')
        agrees(s,load(s,ids+4*j,4).reversed,indices[j],'FORS path index')
    agrees(s,s.regs.sp,STACK,'FORS leaf stack')
    for j,v in enumerate(regs,18):
        agrees(s,getattr(s.regs,f'x{j}'),v,'FORS leaf preserved register')
    for j,v in enumerate(vec,8):
        agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'FORS leaf preserved SIMD')
