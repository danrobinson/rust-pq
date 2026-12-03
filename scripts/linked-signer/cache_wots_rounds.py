"""Check four native SHA-256 WOTS lanes against independent FIPS compression chains."""
from segmented import Compression
from sha256_seed import vector,add4
from wots_chains import KEY,c,integer,load,put,require,wrbytes,agrees,blob,angr


def verify(env,path,steps,mixed=False,*,caller=None,circuit=None):
    n = env.n
    stem = b'20step4_distinct_heads' if mixed else b'17run_shared4_steps'
    pc,words = env.image.function(stem+f'Kj{n:x}_EB6_'.encode(),b'8arm_wide')
    s = env.blank(pc) if caller is None else caller
    require(s.addr==pc,'wrong live WOTS round kernel')
    stack,resume = integer(s,s.regs.sp),integer(s,s.regs.lr)
    domain = tuple(s.solver.constraints)
    state,head,ids,starts,lo,hi = [KEY+i*256 for i in range(6)]
    if mixed:
        require(steps==1,'one distinct-head SHA round batch')
    if caller is None:
        s.regs.x0,s.regs.x1,s.regs.x2 = state,head,ids
        if mixed:
            s.regs.x3,s.regs.x4 = lo,hi
        else:
            s.regs.x3,s.regs.x4,s.regs.x5,s.regs.x6 = starts,steps,lo,hi
        initial = [blob('seed_word',4) for _ in range(8)]
        wrbytes(s,state,c.Concat(*(w.reversed for w in initial)))
        heads = [blob('compressed_address_prefix',16) for _ in range(4 if mixed else 1)]
    else:
        state,head,ids = [integer(s,getattr(s.regs,f'x{i}')) for i in range(3)]
        if mixed:
            lo,hi = integer(s,s.regs.x3),integer(s,s.regs.x4)
        else:
            starts,lo,hi = [integer(s,getattr(s.regs,f'x{i}')) for i in (3,5,6)]
            agrees(s,s.regs.x4,steps,'live WOTS round count')
        initial = [word.reversed for word in load(s,state,32).chop(32)]
        heads = [c.Concat(*reversed(load(s,head+48*j,16).reversed.chop(32))) for j in range(4 if mixed else 1)]
    sha = Compression(16,None) if circuit is None else circuit
    for j,prefix in enumerate(heads):
        m0 = vector(prefix.chop(32))
        a,e = vector(initial[:4]),vector(initial[4:])
        wk = add4(m0,vector(sha.k[:4]))
        vals = [m0,sha.op('H',a,e,wk),sha.op('H2',e,a,wk)]
        for k,v in enumerate(vals):
            if caller is None:
                put(s,head+j*48+16*k,v,16)
            else:
                agrees(s,load(s,head+j*48+16*k,16).reversed,v,'live WOTS kernel head')
    expected = []
    def packed(data):
        return c.Concat(*(w.reversed for w in data.chop(32)))
    for j in range(4):
        if caller is None:
            chain = blob('chain_low_half',2)
            counter = blob('initial_step',4)
            if mixed:
                # make_hdr places the chain low half and the two big-endian
                # counter halves in the last three native halfword lanes.
                header = c.Concat(counter[15:0],counter[31:16],chain,c.BVV(0,80))
                put(s,ids+16*j,header,16)
            else:
                put(s,ids+4*j,c.ZeroExt(16,chain),4)
                put(s,starts+4*j,counter,4)
            value = blob('chain_value',n)
            wrbytes(s,lo+j*16,packed(value.get_bytes(0,16)))
            if n>16:
                wrbytes(s,hi+j*16,packed(value.get_bytes(16,n-16)))
        else:
            if mixed:
                header = load(s,ids+16*j,16).reversed
                chain = header[95:80]
                counter = c.Concat(header[111:96],header[127:112])
                agrees(s,header[79:0],0,'live WOTS mixed header padding')
            else:
                ident = load(s,ids+4*j,4).reversed
                agrees(s,ident[31:16],0,'live WOTS chain id exceeds the header')
                chain,counter = ident[15:0],load(s,starts+4*j,4).reversed
            data = load(s,lo+j*16,16)
            if n>16:
                data = c.Concat(data,load(s,hi+j*16,n-16))
            value = packed(data)
        for k in range(steps):
            message = c.Concat(heads[j if mixed else 0],chain,counter+k,value)
            used = message.size()//8
            padding = bytes([128])+bytes(61-used)+((64+used)*8).to_bytes(2,'big')
            digest = sha.block(initial,c.Concat(message,c.BVV(padding)))
            value = c.Concat(*digest).get_bytes(0,n)
        expected.append(packed(value))
    const,extent = env.const
    def guard(st,ev):
        p = integer(st,getattr(st.inspect,ev+'_address'))
        size = getattr(st.inspect,ev+'_length')
        if size is None:
            size = getattr(st.inspect,ev+'_expr').size()//8
        ranges = [(integer(st,st.regs.sp),stack),(lo,lo+64),(hi,hi+64)]
        if ev=='mem_read':
            ranges += [(state,state+32),(head,head+48*len(heads)),(ids,ids+(64 if mixed else 16)),
                       (const,const+extent)]
            if not mixed:
                ranges.append((starts,starts+16))
        require(any(a<=p and p+size<=b for a,b in ranges),'SHA-256 lane kernel access outside arguments')
    guards = [(ev,s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:guard(st,e)))
              for ev in ('mem_read','mem_write')]
    regs = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    vec = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    from sha2_tree_hash import round_hooks
    with round_hooks(env,pc,words,(sha,)):
        for _ in range(14000):
            if s.addr==resume:
                break
            require(pc<=s.addr<pc+4*len(words),'unexpected WOTS lane helper')
            nx = env.project.factory.successors(s)
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'unresolved SHA-256 control')
            s, = nx.flat_successors
    require(s.addr==resume and s.solver.satisfiable() and
            not c.Solver().satisfiable(extra_constraints=[*domain,~c.And(*s.solver.constraints)]),
            'incomplete WOTS lane execution')
    outputs = []
    for j,value in enumerate(expected):
        actual = load(s,lo+16*j,16)
        if n>16:
            actual = c.Concat(actual,load(s,hi+16*j,n-16))
        agrees(s,actual,value,'SHA-256 WOTS chain value')
        outputs.append(packed(actual))
    agrees(s,s.regs.sp,stack,'WOTS lane SP')
    for j,v in enumerate(regs,18):
        agrees(s,getattr(s.regs,f'x{j}'),v,'WOTS lane saved register')
    for j,v in enumerate(vec,8):
        agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'WOTS lane saved SIMD')
    for ev,bp in guards:
        s.inspect.remove_breakpoint(ev,bp=bp)
    return s,outputs
