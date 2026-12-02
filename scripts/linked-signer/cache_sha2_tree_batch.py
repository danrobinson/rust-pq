"""Verify WOTS public-key framing, interleaved digest blocks and the small XMSS tree."""
from wots_chains import (KEY,STACK,RETURN,RESULT,agrees,angr,blob,c,integer,load,require,
                         return_call,wrbytes)


def verify(env,height,zero):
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
    tree,layer,kp = [native.get_bytes(o,l).reversed for o,l in ((0,8),(8,4),(16,4))]
    s = env.blank(body[0])
    wrbytes(s,ctx,c.Concat(*(v.reversed for v in init)))
    wrbytes(s,ad,native)
    args = (sk,idx.zero_extend(32),height,ctx,ad) if height else (sk,ctx,ad)
    for j,v in enumerate(args):
        setattr(s.regs,f'x{j}',v)
    s.regs.x8 = RESULT
    abi = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    def guard(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        spans = [(integer(st,st.regs.sp),STACK),(RESULT,RESULT+n)]
        if event=='mem_read':
            cp,cs = env.const
            spans += [(cp,cp+cs),(ad,ad+32),(ctx,ctx+block//2)]
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'XMSS mini-tree memory extent')
    for event in ('mem_read','mem_write'):
        s.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:guard(st,e))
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
        if pc==RETURN:
            require(level==height and len(roots)==1 and not tail and off==total,'incomplete XMSS mini-tree')
            agrees(s,load(s,RESULT,n),roots[0],'returned XMSS mini-tree root')
            agrees(s,s.regs.sp,STACK,'XMSS mini-tree SP')
            for j,v in enumerate(abi,18):
                agrees(s,getattr(s.regs,f'x{j}'),v,'XMSS mini-tree ABI')
            for j,v in enumerate(simd,8):
                agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'XMSS mini-tree SIMD ABI')
            return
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
            messages,states = [],[init]*k
            for j in range(k):
                key = first+len(roots)+j if height else kp
                header = c.Concat(layer[7:0],tree,c.BVV(1,8),key,c.BVV(0,64))
                leafbuf = buf+j*total
                if height:
                    agrees(s,load(s,leafbuf,22),header,'XMSS T_len header')
                    agrees(s,load(s,leafbuf+size,total-size),pad,'XMSS T_len padding')
                else:
                    agrees(s,load(s,leafbuf,total),0,'WOTS single-key empty buffer')
                endpoints = blob('wots_endpoints',payload)
                # Traces may straddle a stack backing page. Store individual endpoints.
                for pos in range(0,payload,n):
                    wrbytes(s,leafbuf+22+pos,endpoints.get_bytes(pos,n))
                messages.append(c.Concat(header,endpoints,pad))
            off = 0
            return_call(s)
        elif pc==kernel:
            require(off<total and level==0,'misplaced WOTS block')
            if height:
                agrees(s,x[2],off,'WOTS lane block offset')
                agrees(s,x[1],buf,'WOTS lane messages')
                for j in range(k):
                    agrees(s,load(s,buf+j*total+off,block),messages[j].get_bytes(off,block),'WOTS lane block bytes')
                    p = integer(s,x[0])+j*block//2
                    agrees(s,load(s,p,block//2),c.Concat(*(v.reversed for v in states[j])),'WOTS lane state input')
                    states[j] = [blob('next_word',block//16) for _ in range(8)]
                    wrbytes(s,p,c.Concat(*(v.reversed for v in states[j])))
                off += block
                if off==total:
                    roots.extend(c.Concat(*row).get_bytes(0,n) for row in states)
            else:
                if n==16:
                    agrees(s,x[0],ctx+64,'single T_len context')
                    agrees(s,load(s,x[1],total),messages[0],'single T_len message')
                    agrees(s,x[2],total,'single T_len length')
                    dest = x[8]
                else:
                    agrees(s,x[1],ctx,'single T_len context')
                    agrees(s,load(s,x[2],28),native.get_bytes(0,28),'single T_len address')
                    agrees(s,load(s,x[3],total),c.Concat(c.BVV(0,176),endpoints,c.BVV(0,(total-size)*8)),'single T_len values')
                    dest = x[0]
                roots = [blob('single_leaf',n)]
                wrbytes(s,dest,roots[0])
                off = total
            return_call(s)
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
            roots = [blob('xmss_parent',n) for j in range(count)]
            done = count if n==16 else count//2*2
            tail = done<count
            for j,v in enumerate(roots[:done]):
                wrbytes(s,ptr+j*n,v)
            return_call(s,done if n>16 else None)
        elif pc==scalar:
            require(tail and len(roots)==1,'misplaced scalar XMSS parent')
            agrees(s,x[0],ctx,'XMSS scalar seed')
            agrees(s,load(s,x[1],28),c.Concat(parent_addr,base.reversed),'XMSS scalar address')
            for j,v in enumerate(children,2):
                agrees(s,load(s,x[j],n),v,'XMSS scalar child')
            wrbytes(s,x[8],roots[0])
            tail = False
            return_call(s)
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
