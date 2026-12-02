"""Verify WOTS public-key framing, interleaved digest blocks and the small XMSS tree."""
from wots_chains import (KEY,STACK,RETURN,RESULT,agrees,angr,blob,c,integer,load,require,
                         return_call,wrbytes)


def verify(env,height,zero,*,caller=None):
    n = env.n
    block = 64 if n==16 else 128
    total = {16:640,24:1280,32:2304}[n]
    suffix = f'Kj{n:x}_EB6_'.encode()
    if height:
        name = b'4xmss3arm13batch_root_16' if n==16 else b'4xmss3arm10batch_root'+suffix
    else:
        name = b'4wots3arm6pk_gen'+suffix if n==16 else b'4wots11wots_pk_gen'+f'Kj{n:x}_EB4_'.encode()
    body = env.fun(name,b'6slhdsa')
    k = 1 if height==0 else 2 if height==1 else 4
    endpoint = env.fun(f'16wots_endpoints_{k}Kj{n:x}_'.encode()+
                       (f'Kj{total:x}_'.encode() if height else b'')+b'EB6_',b'8arm_wide')[0]
    allowed = [body]
    family = b'8arm_wide' if n==16 else b'6paired'
    if height:
        kernel = env.fun(f'29compress_block_lanes_in_placeKj{k}_Kj{total:x}_EB6_'.encode(),family)[0]
        if n==32:
            allowed.append(env.fun(f'16compress_multi_{k}Kj20_Kj900_EB6_'.encode(),family))
    else:
        kernel = env.fun(b'16compress_multi_1' if n==16 else b'3arm15compress_tlen_1'+suffix,
                         family if n==16 else b'4wots')[0]
    parents = env.fun(b'10parents_16' if n==16 else b'13parents_batch'+suffix,family)[0]
    scalar = env.fun(b'4hash10thash_pair'+f'Kj{n:x}_EB4_'.encode(),b'6slhdsa')[0]
    sk,ctx,ad = [KEY+0x220000+j*65536 for j in range(3)]
    native,idx = blob('node_address',32),blob('node_index',4)
    init = [blob('seed_word',block//16) for _ in range(8)]
    if caller is None:
        s = env.blank(body[0])
        wrbytes(s,ctx,c.Concat(*(v.reversed for v in init)))
        wrbytes(s,ad,native)
        args = (sk,idx.zero_extend(32),height,ctx,ad) if height else (sk,ctx,ad)
        for j,v in enumerate(args):
            setattr(s.regs,f'x{j}',v)
        s.regs.x8 = RESULT
    else:
        s = caller
        require(0<=height<=4 and s.addr==body[0],'incorrect live SHA-2 XMSS mini-tree entry')
        if height:
            idx = s.regs.w1
            agrees(s,s.regs.x2,height,'live SHA-2 mini-tree height')
            sk,ctx,ad = [integer(s,v) for v in (s.regs.x0,s.regs.x3,s.regs.x4)]
            init = [w.reversed for w in load(s,ctx,block//2).chop(block//2)]
        else:
            sk,ctx,ad = [integer(s,v) for v in (s.regs.x0,s.regs.x1,s.regs.x2)]
        native = load(s,ad,28)
    tree,layer,kp = [native.get_bytes(o,l).reversed for o,l in ((0,8),(8,4),(16,4))]
    stack,resume,dst = [integer(s,v) for v in (s.regs.sp,s.regs.lr,s.regs.x8)]
    domain = tuple(s.solver.constraints)
    abi = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    def guard(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),stack),(dst,dst+n)]
        if event=='mem_read':
            cp,cs = env.const
            spans += [(cp,cp+cs),(ad,ad+32),(ctx,ctx+block//2)]
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'XMSS mini-tree memory extent')
    def watch(st):
        return [(event,st.inspect.b(event,when=angr.BP_BEFORE,action=lambda t,e=event:guard(t,e)))
                for event in ('mem_read','mem_write')]
    guards = watch(s)
    first = idx<<height
    roots = []
    level,off = 0,total
    tail = False
    payload = n*(2*n+3)
    size = 22+payload
    pad = c.BVV(b'\x80'+bytes(total-size-3)+((block+size)*8).to_bytes(2,'big'))
    for _ in range(3000):
        pc = s.addr
        x = [getattr(s.regs,f'x{j}') for j in range(9)]
        if pc==resume:
            require(level==height and len(roots)==1 and not tail and off==total,'incomplete XMSS mini-tree')
            agrees(s,load(s,dst,n),roots[0],'returned XMSS mini-tree root')
            agrees(s,s.regs.sp,stack,'XMSS mini-tree SP')
            for j,v in enumerate(abi,18):
                agrees(s,getattr(s.regs,f'x{j}'),v,'XMSS mini-tree ABI')
            for j,v in enumerate(simd,8):
                agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'XMSS mini-tree SIMD ABI')
            require(not c.Solver().satisfiable(extra_constraints=[*domain,~c.And(*s.solver.constraints)]),
                    'SHA-2 XMSS mini-tree restricted its inputs')
            for event,bp in guards:
                s.inspect.remove_breakpoint(event,bp=bp)
            return s,roots[0]
        if pc==endpoint:
            require(off==total and level==0 and len(roots)+k<=1<<height,'misplaced WOTS leaf batch')
            seed256 = ctx if height and n==16 else ctx+(96 if n==32 else 64)
            agrees(s,x[0],seed256,'WOTS endpoint seed context')
            agrees(s,x[1],sk,'WOTS endpoint secret seed')
            agrees(s,load(s,x[2],28),native.get_bytes(0,28),'WOTS endpoint address')
            if height:
                agrees(s,x[3][31:0],first+len(roots),'WOTS batch first key')
            else:
                agrees(s,x[4],total,'WOTS single-key buffer length')
            buf = integer(s,x[4] if height else x[3])
            headers,states = [],[init]*k
            for j in range(k):
                key = first+len(roots)+j if height else kp
                header = c.Concat(layer[7:0],tree,c.BVV(1,8),key,c.BVV(0,64))
                leafbuf = buf+j*total
                if height:
                    agrees(s,load(s,leafbuf,22),header,'XMSS T_len header')
                    agrees(s,load(s,leafbuf+size,total-size),pad,'XMSS T_len padding')
                else:
                    agrees(s,load(s,leafbuf,total),0,'WOTS single-key empty buffer')
                headers.append(header)
            from cache_sha2_endpoints import verify as compute_endpoints
            for event,bp in guards:
                s.inspect.remove_breakpoint(event,bp=bp)
            s,batches = compute_endpoints(env,env.path,k,caller=s)
            guards = watch(s)
            messages = [c.Concat(header,values,pad) for header,values in zip(headers,batches,strict=True)]
            endpoints = batches[0]
            off = 0
        elif pc==kernel:
            require(off<total and level==0,'misplaced WOTS block')
            if height:
                agrees(s,x[2],off,'WOTS lane block offset')
                agrees(s,x[1],buf,'WOTS lane messages')
                for j in range(k):
                    agrees(s,load(s,buf+j*total+off,block),messages[j].get_bytes(off,block),'WOTS lane block bytes')
                    p = integer(s,x[0])+j*block//2
                    agrees(s,load(s,p,block//2),c.Concat(*(v.reversed for v in states[j])),'WOTS lane state input')
                from cache_sha2_lane_block import verify as compress_block
                for event,bp in guards:
                    s.inspect.remove_breakpoint(event,bp=bp)
                s,words = compress_block(env,env.path,k,off,caller=s)
                states = [words[8*j:8*(j+1)] for j in range(k)]
                guards = watch(s)
                off += block
                if off==total:
                    roots.extend(c.Concat(*row).get_bytes(0,n) for row in states)
                continue
            else:
                if n==16:
                    agrees(s,x[0],ctx+64,'single T_len context')
                    agrees(s,load(s,x[1],total),messages[0],'single T_len message')
                    agrees(s,x[2],total,'single T_len length')
                else:
                    agrees(s,x[1],ctx,'single T_len context')
                    agrees(s,load(s,x[2],28),native.get_bytes(0,28),'single T_len address')
                    agrees(s,load(s,x[3],total),c.Concat(c.BVV(0,176),endpoints,c.BVV(0,(total-size)*8)),'single T_len values')
                from cache_wots_compress import replay_digest
                for event,bp in guards:
                    s.inspect.remove_breakpoint(event,bp=bp)
                s,value = replay_digest(env,s,messages[0])
                guards = watch(s)
                roots = [value]
                off = total
        elif pc==parents:
            require(not tail and off==total and len(roots)==1<<(height-level) and level<height,'misplaced XMSS parents')
            level += 1
            count = len(roots)//2
            base = c.LShR(first,level)
            parent_addr = c.Concat(native.get_bytes(0,12),c.BVV(2,32).reversed,c.BVV(0,32),c.BVV(level,32).reversed)
            agrees(s,x[0],ctx,'XMSS parent seed')
            agrees(s,load(s,x[1],28),c.Concat(parent_addr,c.BVV(0,32)),'XMSS parent batch address')
            agrees(s,x[2][31:0],base,'XMSS parent index')
            agrees(s,x[4],16,'XMSS backing array length')
            agrees(s,x[5],count,'XMSS parent count')
            ptr = integer(s,x[3])
            for j,v in enumerate(roots):
                agrees(s,load(s,ptr+j*n,n),v,'XMSS child hash')
            children = roots
            from cache_sha2_parents import verify as hash_parents
            for event,bp in guards:
                s.inspect.remove_breakpoint(event,bp=bp)
            s,roots = hash_parents(env,env.path,count,16,caller=s)
            guards = watch(s)
            tail = len(roots)<count
        elif pc==scalar:
            require(tail and not roots and len(children)==2,'misplaced scalar XMSS parent')
            agrees(s,x[0],ctx,'XMSS scalar seed')
            agrees(s,load(s,x[1],28),c.Concat(parent_addr,base.reversed),'XMSS scalar address')
            for j,v in enumerate(children,2):
                agrees(s,load(s,x[j],n),v,'XMSS scalar child')
            from sha2_tree_hash import replay_tweak
            for event,bp in guards:
                s.inspect.remove_breakpoint(event,bp=bp)
            s,value = replay_tweak(env,s,'pair')
            guards = watch(s)
            roots.append(value)
            tail = False
        elif pc==zero:
            length = integer(s,x[1])
            require(0<length<=k*total,'XMSS zero extent')
            p = integer(s,x[0])
            for j in range(0,length,32):
                wrbytes(s,p+j,c.BVV(0,8*min(32,length-j)))
            return_call(s)
        else:
            require(any(lo<=pc<hi for lo,hi in allowed),f'unknown XMSS mini-tree callee {pc:#x}')
            nx = env.project.factory.successors(s)
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'input-dependent XMSS mini-tree path')
            s = nx.flat_successors[0]
    raise ValueError('XMSS mini-tree failed to return')
