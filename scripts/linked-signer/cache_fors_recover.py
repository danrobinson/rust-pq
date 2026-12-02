"""Replay cached SHAKE FORS recovery against eight FIPS lane messages per permutation."""
from wots_chains import (SEED, ADDRESS, KEY, STACK, RESULT, RETURN, agrees, b32, blob, c,
                         integer, load, matrix, padded, put, require, return_call, wrbytes, angr)

PARAM,DIGITS,SIG = KEY+512,KEY+1024,KEY+4096


def verify(env,imports,height,count):
    image,n = env.image,env.n
    suffix = f'Kj{n:x}_EB8_'.encode()
    family = b'5cache9shake_ops'
    body = env.fun(b'4simd16fors_pk_from_sig'+suffix,family)
    allowed = [body,env.fun(b'4simd6header'+suffix,family)]
    for name,_ in image.symbols:
        if family+b'4simd16fors_pk_from_sig' in name and b'7try_map' in name:
            allowed.append(env.fun(name,b'4core'))
    absorb = env.fun(b'6Sponge6absorb',b'8shake256')[0]
    finish = env.fun(b'6Sponge6finish',b'8shake256')[0]
    s = env.blank(body[0])
    size = n*(height+1)*count
    for j,v in enumerate((PARAM,DIGITS,count,SIG,size,SEED,ADDRESS)):
        setattr(s.regs,f'x{j}',v)
    s.regs.x8 = RESULT
    put(s,PARAM+28,height,4)
    seed = blob('fors_pk_seed',n)
    wrbytes(s,SEED,seed)
    layer,tree,kp = [blob('fors_address',w) for w in (4,8,4)]
    for off,v,w in [(0,tree,8),(8,layer,4),(12,3,4),(16,kp,4),
                    (20,blob('old_word2',4),4),(24,blob('old_word3',4),4)]:
        put(s,ADDRESS+off,v,w)
    def address(typ,h,idx):
        return c.Concat(layer,b32(0),tree,b32(typ),kp,b32(h),b32(idx))
    selections = [c.BVS('fors_selection',height).zero_extend(32-height) for _ in range(count)]
    blocks = [[blob('signature_node',n) for _ in range(height+1)] for _ in range(count)]
    for k,sel in enumerate(selections):
        put(s,DIGITS+4*k,sel,4)
        wrbytes(s,SIG+k*(height+1)*n,c.Concat(*blocks[k]))
    first = level = consumed = 0
    fields = [seed,address(4,0,0)]
    root = blob('fors_pk',n)
    state = c.BVV(0,208*8)
    position = 0
    ended = False
    values = []
    abi = [getattr(s.regs,f'x{i}') for i in range(18,31)]
    vec = [getattr(s.regs,f'q{i}')[63:0] for i in range(8,16)]
    const,extent = env.const
    def access(st,ev):
        p = integer(st,getattr(st.inspect,ev+'_address'))
        size_read = getattr(st.inspect,ev+'_length')
        if size_read is None:
            size_read = getattr(st.inspect,ev+'_expr').size()//8
        ranges = [(integer(st,st.regs.sp),STACK),(RESULT,RESULT+n)]
        if ev=='mem_read':
            ranges.extend(((PARAM+28,PARAM+32),(DIGITS,DIGITS+4*count),(SIG,SIG+size),
                           (SEED,SEED+n),(ADDRESS,ADDRESS+28),(const,const+extent)))
        require(any(lo<=p and p+size_read<=hi for lo,hi in ranges),'FORS access outside live objects')
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:access(st,e))
    for _ in range(25000):
        pc = s.addr
        if pc==RETURN:
            break
        if pc==env.permute:
            require(first<count and not ended,'unexpected packed FORS permutation')
            active = min(8,count-first)
            messages = []
            for lane in range(8):
                k = first+min(lane,active-1)
                index = selections[k]+(k<<height)
                data = blocks[k][level]
                if level:
                    odd = index[level-1:level-1]==1
                    data = c.If(odd,c.Concat(data,values[lane]),c.Concat(values[lane],data))
                messages.append(padded(c.Concat(seed,address(3,level,c.LShR(index,level)),data)))
            p = integer(s,s.regs.x0)
            agrees(s,load(s,p,1600),matrix(messages),'eight FORS leaf or parent inputs')
            outputs = [blob('fors_keccak',200) for _ in range(8)]
            wrbytes(s,p,matrix(outputs))
            values = [v.get_bytes(0,n) for v in outputs]
            if level==height:
                fields.extend(values[:active])
                first += active
                level = 0
            else:
                level += 1
            return_call(s)
        elif pc in (absorb,finish):
            p,src,length = [integer(s,getattr(s.regs,f'x{j}')) for j in range(3)]
            agrees(s,load(s,p,208),state,'FORS roots sponge handoff')
            if pc==absorb:
                require(not ended and consumed<len(fields),'unexpected FORS absorb')
                data = fields[consumed]
                agrees(s,length,data.size()//8,'FORS absorb length')
                agrees(s,load(s,src,length),data,'FORS roots transcript')
                position = (position+length)%136
                state = c.Concat(blob('absorbed_state',200),c.BVV(position,64).reversed)
                wrbytes(s,p,state)
                consumed += 1
            else:
                require(not ended and length==n and consumed==count+2 and first==count,'incomplete FORS roots')
                wrbytes(s,src,root)
                ended = True
            return_call(s)
        elif imports.get(pc)=='_bzero':
            p,length = integer(s,s.regs.x0),integer(s,s.regs.x1)
            require(0<length<=1600,'FORS zero extent')
            wrbytes(s,p,c.BVV(0,8*length))
            return_call(s)
        elif pc in env.stubs:
            env.library(s)
        else:
            require(any(a<=pc<b for a,b in allowed),f'unexpected FORS routine {pc:x}')
            nxt = env.project.factory.successors(s)
            require(len(nxt.flat_successors)==1 and not nxt.unconstrained_successors,f'unresolved FORS branch {pc:x}')
            s, = nxt.flat_successors
    require(s.addr==RETURN and ended and not s.solver.constraints,'incomplete or restricted FORS return')
    agrees(s,load(s,RESULT,n),root,'FORS recovery root')
    agrees(s,s.regs.sp,STACK,'FORS recovery stack')
    for j,v in enumerate(abi,18):
        agrees(s,getattr(s.regs,f'x{j}'),v,'FORS recovery preserved register')
    for j,v in enumerate(vec,8):
        agrees(s,getattr(s.regs,f'q{j}')[63:0],v,'FORS recovery preserved SIMD')
