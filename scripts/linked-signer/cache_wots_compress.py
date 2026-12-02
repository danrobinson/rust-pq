"""Check the linked SHA-2 WOTS final digest against the iterated SHA compression circuit."""
from wots_chains import (KEY, ADDRESS, STACK, RETURN, RESULT, agrees, b32, blob, c, integer,
                         load, put, require, wrbytes, angr)
from segmented import Compression


def verify(env,path):
    image,n = env.image,env.n
    count = 2*n+3
    total = {16:640,24:1280,32:2304}[n]
    buf = KEY+0x10000
    suffix = f'Kj{n:x}_EB6_'.encode()
    inner,words = image.function(b'8arm_wide16compress_multi_1' if n==16 else b'6paired16compress_multi_1'+suffix,
                                 b'6slhdsa')
    body = (inner,words) if n==16 else image.function(b'3arm15compress_tlen_1'+suffix,b'4wots')
    s = env.blank(body[0])
    circuit = Compression(n,None)
    bits = 32 if n==16 else 64
    block = 2*bits
    initial = [c.BVS('seed_state',bits) for _ in range(8)]
    wrbytes(s,KEY,c.Concat(*(v.reversed for v in initial)))
    if n==16:
        message = blob('padded_sha256_blocks',total)
        wrbytes(s,buf,message)
        s.regs.x0,s.regs.x1,s.regs.x2,s.regs.x8 = KEY,buf,total,RESULT
    else:
        s.regs.x0,s.regs.x1,s.regs.x2,s.regs.x3 = RESULT,KEY,ADDRESS,buf
        tree,layer,keypair = blob('tree',8),blob('layer',4),blob('keypair',4)
        for off,data in ((0,tree),(8,layer),(12,b32(0)),(16,keypair),(20,blob('w2',4)),(24,blob('w3',4))):
            put(s,ADDRESS+off,data,data.size()//8)
        values = blob('chain_endpoints',count*n)
        tail = total-count*n-22
        wrbytes(s,buf,c.Concat(c.BVV(0,176),values,c.BVV(0,8*tail)))
        header = c.Concat(layer[7:0],tree,c.BVV(1,8),keypair,c.BVV(0,64))
        size = 22+count*n
        padding = bytes([128])+bytes(tail-3)+((block+size)*8).to_bytes(2,'big')
        message = c.Concat(header,values,c.BVV(padding))
    digest = initial
    for off in range(0,total,block):
        digest = circuit.block(digest,message.get_bytes(off,block))
    expected = c.Concat(*digest).get_bytes(0,n)
    circuit.hooks(env.project,path,inner,words)
    run_digest(env,s,[(inner,words),body],expected,[(KEY,KEY+bits),(ADDRESS,ADDRESS+28),(buf,buf+total)],
               [(buf,buf+total)] if n>16 else [])


def replay_digest(env,s,message):
    from sha2_tree_hash import round_hooks
    n = env.n
    total = {16:640,24:1280,32:2304}[n]
    require(message.size()==8*total,'wrong single WOTS digest extent')
    suffix = f'Kj{n:x}_EB6_'.encode()
    inner,words = env.image.function(b'8arm_wide16compress_multi_1' if n==16 else b'6paired16compress_multi_1'+suffix,
                                     b'6slhdsa')
    body = (inner,words) if n==16 else env.image.function(b'3arm15compress_tlen_1'+suffix,b'4wots')
    require(s.addr==body[0],'wrong single WOTS digest entry')
    reads,writes = [],[]
    if n==16:
        key,buf,result = [integer(s,v) for v in (s.regs.x0,s.regs.x1,s.regs.x8)]
        agrees(s,s.regs.x2,total,'single WOTS digest byte count')
    else:
        result,key,addr,buf = [integer(s,v) for v in (s.regs.x0,s.regs.x1,s.regs.x2,s.regs.x3)]
        reads.append((addr,addr+28))
        writes.append((buf,buf+total))
    block = 64 if n==16 else 128
    reads.extend(((key,key+block//2),(buf,buf+total)))
    digest = [w.reversed for w in load(s,key,block//2).chop(block//2)]
    circuit = Compression(n,None)
    for off in range(0,total,block):
        digest = circuit.block(digest,message.get_bytes(off,block))
    expected = c.Concat(*digest).get_bytes(0,n)
    with round_hooks(env,inner,words,(circuit,)):
        return run_digest(env,s,[(inner,words),body],expected,reads,writes,result),expected


def run_digest(env,s,funcs,expected,reads,writes,result=RESULT):
    const,extent = env.const
    stack,resume = integer(s,s.regs.sp),integer(s,s.regs.lr)
    domain = tuple(s.solver.constraints)
    def access(st,kind):
        p = integer(st,getattr(st.inspect,kind+'_address'))
        k = getattr(st.inspect,kind+'_length')
        if k is None:
            k = getattr(st.inspect,kind+'_expr').size()//8
        ranges = [(integer(st,st.regs.sp),stack),(result,result+expected.size()//8)]
        ranges.extend(writes)
        if kind=='mem_read':
            ranges.extend([*reads,(const,const+extent)])
        require(any(a<=p and p+k<=b for a,b in ranges),'WOTS compression memory extent')
    guards = [(ev,s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:access(st,e)))
              for ev in ('mem_read','mem_write')]
    saved = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    vec = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    for _ in range(25000):
        if s.addr==resume:
            break
        require(any(a<=s.addr<a+4*len(w) for a,w in funcs),'unexpected WOTS compression call')
        nx = env.project.factory.successors(s)
        require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'unresolved WOTS compression control')
        s, = nx.flat_successors
    require(s.addr==resume and not c.Solver().satisfiable(extra_constraints=[*domain,~c.And(*s.solver.constraints)]),
            'incomplete WOTS compression')
    agrees(s,load(s,result,expected.size()//8),expected,'WOTS compressed public key')
    agrees(s,s.regs.sp,stack,'WOTS compression SP')
    for j,v in enumerate(saved,18):
        agrees(s,getattr(s.regs,f'x{j}'),v,'WOTS compression preserved register')
    for j,v in enumerate(vec,8):
        agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'WOTS compression preserved SIMD')
    for ev,bp in guards:
        s.inspect.remove_breakpoint(ev,bp=bp)
    return s


def verify_fors(env,path,count,lanes=0):
    """Check the native final compression or the packed two/four-parent call."""
    n = env.n
    suffix = f'Kj{n:x}_EB6_'.encode()
    if lanes:
        stem = {2:b'16compress_parents',4:b'25compress_parents_4_active'}[lanes]
        name,family = stem+suffix,b'6paired'
    elif n==16:
        name,family = b'16compress_multi_1',b'8arm_wide'
    else:
        name,family = b'16compress_multi_1'+suffix,b'6paired'
    pc,words = env.image.function(name,family)
    buf = KEY+0x10000
    s = env.blank(pc)
    circuit = Compression(n,None)
    block = 64 if n==16 else 128
    initial = [blob('seed_word',block//16) for _ in range(8)]
    wrbytes(s,KEY,c.Concat(*(v.reversed for v in initial)))
    total = (22+count*n+1+block//8+block-1)//block*block if not lanes else lanes*block
    data = blob('native_sha_blocks',total)
    wrbytes(s,buf,data)
    s.regs.x0,s.regs.x1 = KEY,buf
    out = []
    h = initial
    for off in range(0,total,block):
        h = circuit.block(initial if lanes else h,data.get_bytes(off,block))
        if lanes or off+block==total:
            out.append(c.Concat(*h).get_bytes(0,n))
    if lanes:
        s.regs.x2,s.regs.x3 = RESULT,lanes
    else:
        s.regs.x2,s.regs.x8 = total,RESULT
        if n!=16:
            out.insert(0,c.BVV(1,8))
    circuit.hooks(env.project,path,pc,words)
    run_digest(env,s,[(pc,words)],c.Concat(*out) if len(out)>1 else out[0],
               [(KEY,KEY+block//2),(buf,buf+total)],[])
