"""Check SHA-2 cached XMSS recovery, from WOTS inputs to the last ordered parent."""
from wots_chains import (KEY, STACK, RESULT, RETURN, agrees, b32, blob, c, integer, load,
                         put, require, return_call, wrbytes, angr)
from wots_digits_native import check_values,check_vector_checksum
from cell_drop import prove


def verify(env,imports,hp):
    image,n = env.image,env.n
    count = 2*n+3
    length = (hp+count)*n
    total = {16:640,24:1280,32:2304}[n]
    def fn(stem,arm=False):
        return env.fun(stem+f'Kj{n:x}_EB{6 if arm else 4}_'.encode(),b'6slhdsa')
    body = fn(b'4xmss16xmss_pk_from_sig')
    pair = fn(b'4hash10thash_pair')[0]
    allowed = [body]
    if n==16:
        allowed.append(fn(b'4wots3arm7recover',True))
    digits = fn(b'17wots_digits_stack',True)[0] if n<32 else None
    wide = fn(b'12wots_recover',True)[0]
    compress = (env.fun(b'8arm_wide16compress_multi_1',b'6slhdsa')[0] if n==16 else
                fn(b'15compress_tlen_1',True)[0])
    checksum = None
    if n==32:
        _,words = image.function(b'4xmss16xmss_pk_from_sigKj20_EB4_',b'6slhdsa')
        i, = [i for i,w in enumerate(words) if w==0x53082d09]  # ubfx w9,w8,#8,#4
        checksum = body[0]+4*i
    params,sig,msg,seed,adrs = [KEY+0x100000+i*65536 for i in range(5)]
    s = env.blank(body[0])
    index = c.BVS('xmss_index',hp).zero_extend(32-hp)
    layer,tree = blob('layer',4),blob('tree',8)
    m = blob('wots_message',n)
    expected_addr = c.Concat(b32(0),b32(0),index,b32(0),layer,tree)
    put(s,params+24,hp,4)
    put(s,adrs,tree,8)
    put(s,adrs+8,layer,4)
    wrbytes(s,msg,m)
    siblings = [blob('sibling',n) for j in range(hp)]
    roots = [blob('root',n) for j in range(hp+1)]
    wrbytes(s,sig+n*count,c.Concat(*siblings))
    for j,v in enumerate((params,index.zero_extend(32),sig,length,msg,seed,adrs)):
        setattr(s.regs,f'x{j}',v)
    s.regs.x8 = RESULT
    abi = [getattr(s.regs,f'x{i}') for i in range(18,31)]
    vec = [getattr(s.regs,f'q{i}')[63:0] for i in range(8,16)]
    endpoints = blob('wide_wots_endpoints',count*n)
    def stack(st,v,size):
        p = integer(st,v)
        require(integer(st,st.regs.sp)<=p and p+size<=STACK,'SHA-2 XMSS pointer outside frame')
        return p
    def access(st,ev):
        p = integer(st,getattr(st.inspect,ev+'_address'))
        k = getattr(st.inspect,ev+'_length')
        if k is None:
            k = getattr(st.inspect,ev+'_expr').size()//8
        ranges = [(integer(st,st.regs.sp),STACK),(RESULT,RESULT+n)]
        if ev=='mem_read':
            ranges += [(params+24,params+28),(sig,sig+length),(adrs,adrs+28),(msg,msg+n)]
        require(any(a<=p and p+k<=b for a,b in ranges),'SHA-2 XMSS access outside live objects')
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:access(st,e))
    for h in range(-1,hp+1):
        incoming = tuple(s.solver.constraints)
        todo = [s]
        returned = []
        bits = set()
        for _ in range(900):
            if not todo:
                break
            s = todo.pop()
            pc = s.addr
            x = [getattr(s.regs,f'x{i}') for i in range(9)]
            if pc==RETURN:
                require(h==hp,'early SHA-2 XMSS exit')
                agrees(s,load(s,RESULT,n),roots[-1],'SHA-2 XMSS returned root')
                agrees(s,s.regs.sp,STACK,'SHA-2 XMSS SP')
                for j,v in enumerate(abi,18):
                    agrees(s,getattr(s.regs,f'x{j}'),v,'SHA-2 XMSS preserved register')
                for j,v in enumerate(vec,8):
                    agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'SHA-2 XMSS preserved SIMD')
                returned.append(s)
                continue
            if pc==digits:
                require(h==-1,'misplaced WOTS digits')
                agrees(s,x[1],msg,'SHA-2 XMSS digit message')
                data = [m.get_bytes(j,1)[hi:hi-3].zero_extend(28) for j in range(n) for hi in (7,3)]
                cs = 30*n-sum(data)
                ds = data+[c.LShR(cs,8)&15,c.LShR(cs,4)&15,cs&15]
                p = stack(s,x[0],4*67)
                for j in range(67):
                    put(s,p+4*j,ds[j] if j<count else 0,4)
            elif pc==wide:
                require(h==-1 and not s.globals.get('wide'),'unexpected wide recovery call')
                prove(s,c.And(x[0]==seed+(96 if n==32 else 64),x[2]==sig,x[3]==length,
                              x[5]==count,x[7]==total),'SHA-2 XMSS wide WOTS inputs')
                agrees(s,load(s,stack(s,x[1],28),28).reversed,expected_addr,'SHA-2 WOTS address')
                check_values(s,m,n,stack(s,x[4],4*67))
                p = stack(s,x[6],total)
                agrees(s,load(s,p,total),0,'WOTS compression workspace initialization')
                wrbytes(s,p+22,endpoints)
                s.globals['wide'] = True
            elif pc==compress:
                require(h==-1 and s.globals.get('wide'),'missing SHA-2 WOTS endpoints')
                if n==16:
                    prefix = c.Concat(layer[7:0],tree,c.BVV(1,8),index,c.BVV(0,64),endpoints)
                    padding = b'\x80'+bytes(total-3-prefix.size()//8)+((64+prefix.size()//8)*8).to_bytes(2,'big')
                    agrees(s,x[0],seed+64,'WOTS SHA-256 context')
                    agrees(s,x[2],total,'WOTS SHA-256 block count')
                    agrees(s,load(s,stack(s,x[1],total),total),c.Concat(prefix,c.BVV(padding)),'WOTS SHA-256 blocks')
                    p = stack(s,x[8],n)
                else:
                    agrees(s,x[1],seed,'WOTS public-key seed context')
                    agrees(s,load(s,stack(s,x[2],28),28).reversed,expected_addr,'WOTS compression address')
                    agrees(s,load(s,stack(s,x[3],total),total),c.Concat(c.BVV(0,22*8),endpoints,
                           c.BVV(0,8*(total-22-count*n))),'WOTS compression buffer')
                    p = stack(s,x[0],n)
                wrbytes(s,p,roots[0])
            elif pc==pair:
                require(0<=h<hp,'misplaced SHA-2 parent hash')
                address = c.Concat(c.LShR(index,h+1),b32(h+1),b32(0),b32(2),layer,tree)
                agrees(s,x[0],seed,'SHA-2 XMSS parent seed')
                agrees(s,load(s,stack(s,x[1],28),28).reversed,address,'SHA-2 XMSS parent address')
                odd = index[h:h]==1
                ordered = c.If(odd,c.Concat(siblings[h],roots[h]),c.Concat(roots[h],siblings[h]))
                agrees(s,c.Concat(load(s,stack(s,x[2],n),n),load(s,stack(s,x[3],n),n)),ordered,
                       'SHA-2 XMSS sibling order')
                bits.add(integer(s,index[h:h]))
                wrbytes(s,stack(s,x[8],n),roots[h+1])
            elif imports.get(pc)=='_bzero':
                agrees(s,x[1],total,'WOTS workspace extent')
                wrbytes(s,stack(s,x[0],total),c.BVV(0,total*8))
            else:
                require(any(a<=pc<b for a,b in allowed),f'unexpected SHA-2 XMSS callee {pc:x}')
                if pc==checksum:
                    s.regs.w8 = check_vector_checksum(s,m)
                opts = {'num_inst':1} if checksum and body[0]<=pc<checksum else {}
                nxt = env.project.factory.successors(s,**opts)
                require(nxt.flat_successors and not nxt.unconstrained_successors,'unresolved SHA-2 XMSS control')
                todo.extend(nxt.flat_successors)
                continue
            return_call(s)
            (returned if pc in (compress,pair) else todo).append(s)
        require(not todo and len(returned)==(2 if 0<=h<hp else 1),'incomplete SHA-2 XMSS stage')
        domain = c.Solver()
        domain.add(incoming)
        require(not domain.satisfiable(extra_constraints=[~c.Or(*(c.And(*t.solver.constraints) for t in returned))]),
                'restricted SHA-2 XMSS index domain')
        s = returned[0]
        if len(returned)==2:
            require(bits=={0,1} and s.addr==returned[1].addr,'missing SHA-2 XMSS parity branch')
            s,_,_ = s.merge(returned[1])
