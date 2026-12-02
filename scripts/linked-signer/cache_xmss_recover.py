"""Check the cached SHAKE XMSS climb, including every ordered parent sponge message."""
import angr
import claripy as c
from cell_drop import prove
from driver import clobber_scratch,integer
from image import require
from wots_chains import padded


def verify(project,image,n,hp):
    suffix = f'Kj{n:x}_'.encode()
    def fn(stem,family):
        a,w = image.function(stem,family)
        return a,a+4*len(w)
    body = fn(b'5cache9shake_ops16xmss_pk_from_sig'+suffix+b'EB6_',b'6slhdsa')
    wots,_ = fn(b'4simd16wots_pk_from_sig'+suffix+b'EB8_',b'5cache9shake_ops')
    digits,_ = fn(b'4wots11wots_digits'+suffix+b'EB4_',b'6slhdsa')
    absorb,_ = fn(b'6Sponge6absorb',b'8shake256')
    finish,_ = fn(b'6Sponge6finish',b'8shake256')
    free, = [a for name,a in image.symbols if name.endswith(b'___rust_dealloc')]
    sp,sig,msg,pk,out,ds,ret = [0x70000000+i*0x10000 for i in range(7)]
    count = 2*n+3
    length = (count+hp)*n
    s = project.factory.blank_state(addr=body[0],add_options={
        angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
    tree,layer,idx = c.BVS('tree',64),c.BVS('layer',32),c.BVS('leaf',hp).zero_extend(32-hp)
    seed,digit_data = c.BVS('seed',8*n),c.BVS('observed_digits',32*count)
    roots = [c.BVS('current_root',8*n) for _ in range(hp+1)]
    auth = [c.BVS('sibling',8*n) for _ in range(hp)]
    def load(st,a,size,end='Iend_BE'):
        return st.memory.load(a,size,endness=end,inspect=False)
    def store(st,a,data,end='Iend_BE'):
        st.memory.store(a,data,endness=end,inspect=False)
    store(s,sp,layer,'Iend_LE')
    store(s,pk,seed)
    for j,v in enumerate(auth):
        store(s,sig+n*(count+j),v)
    store(s,msg,c.BVS('message',8*n))
    s.regs.sp,s.regs.x30 = sp,ret
    for j,v in enumerate((out,hp,idx.zero_extend(32),sig,length,msg,pk,tree)):
        setattr(s.regs,f'x{j}',v)
    abi = [(f'x{j}',getattr(s.regs,f'x{j}')) for j in range(18,31)]
    vec = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    def workspace(st,a,size):
        p = integer(st,a)
        require(integer(st,st.regs.sp)<=p and p+size<=sp,'XMSS recovery temporary outside frame')
        return p
    def access(st,event):
        p = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        ranges = [(sp-4096,sp),(out,out+n)]
        if event=='mem_read':
            ranges.extend(((sp,sp+4),(pk,pk+n),(sig,sig+length),(ds,ds+count*4),(msg,msg+n)))
        require(any(lo<=p and p+size<=hi for lo,hi in ranges),'cached XMSS native memory extent')
    for event in ('mem_read','mem_write'):
        s.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:access(st,e))
    todo = [s]
    for height in range(-1,hp+1):
        domain = tuple(todo[0].solver.constraints)
        covered = []
        next_stage = []
        branches = set()
        terminal = False
        blocks = 0
        while todo:
            st = todo.pop()
            blocks += 1
            require(blocks<450,'cached XMSS stage did not converge')
            a = st.addr
            x = [getattr(st.regs,f'x{j}') for j in range(9)]
            if a==ret:
                require(height==hp and not terminal and st.globals.get('freed'),'incorrect XMSS recovery return')
                prove(st,c.And(load(st,out,n)==roots[-1],st.regs.sp==sp,
                               *(getattr(st.regs,r)==v for r,v in abi),
                               *(getattr(st.regs,f'q{j}')[63:0]==v for j,v in enumerate(vec,8))),
                      'incorrect XMSS root or preserved register')
                covered.append(c.And(*st.solver.constraints))
                terminal = True
                continue
            if a==digits:
                require(height==-1 and not st.globals.get('digits'),'unexpected WOTS digit call')
                prove(st,x[0]==msg,'XMSS recovery lost the message')
                p = workspace(st,x[8],24)
                for j,v in enumerate((count,ds,count)):
                    store(st,p+8*j,c.BVV(v,64),'Iend_LE')
                store(st,ds,digit_data)
                st.globals['digits'] = True
            elif a==wots:
                require(height==-1 and st.globals.get('digits'),'missing recovery digits')
                p = workspace(st,x[3],28)
                adrs = c.Concat(c.BVV(0,64),idx,c.BVV(0,32),layer,tree)
                prove(st,c.And(x[0]==sig,x[1]==length,x[2]==pk,x[4]==ds,x[5]==count,
                               load(st,ds,4*count)==digit_data,load(st,p,28,'Iend_LE')==adrs),
                      'incorrect WOTS recovery source, seed, digits or address')
                store(st,workspace(st,x[8],n),roots[0])
            elif a==free:
                require(height==0 and not st.globals.get('freed'),'unexpected recovery digit deallocation')
                prove(st,c.And(x[0]==ds,x[1]==4*count,x[2]==4),'incorrect recovery digits deallocation')
                st.globals['freed'] = True
            elif a in (absorb,finish):
                require(0<=height<hp,'unexpected tree hash at recovery boundary')
                p = workspace(st,x[0],208)
                pos = integer(st,load(st,p+200,8,'Iend_LE'))
                raw = load(st,p,200)
                size = integer(st,x[2])
                if a==absorb:
                    base = integer(st,x[1])
                    require(pos+size<136 and size in (n,32),'unexpected XMSS sponge segment')
                    require(any(lo<=base and base+size<=hi for lo,hi in
                                ((pk,pk+n),(sig,sig+length),(integer(st,st.regs.sp),sp))),
                            'XMSS sponge read outside live inputs')
                    addition = load(st,base,size).zero_extend((200-size)*8) << ((200-size-pos)*8)
                    store(st,p,raw^addition)
                    store(st,p+200,c.BVV(pos+size,64),'Iend_LE')
                else:
                    expected_address = c.Concat(layer,c.BVV(0,32),tree,c.BVV(2,32),c.BVV(0,32),
                                                c.BVV(height+1,32),c.LShR(idx,height+1))
                    odd = idx[height:height]==1
                    ordered = c.If(odd,c.Concat(auth[height],roots[height]),c.Concat(roots[height],auth[height]))
                    message = c.Concat(seed,expected_address,ordered)
                    require(pos==message.size()//8 and size==n,'incorrect XMSS hash width')
                    mask = (0x1f << (8*(199-pos))) | (0x80 << (8*64))
                    prove(st,(raw^mask)==padded(message),'incorrect XMSS parent hash address or child order')
                    branches.add(integer(st,idx[height:height]))
                    store(st,workspace(st,x[1],n),roots[height+1])
            else:
                require(body[0]<=a<body[1],'unexpected reachable cached XMSS callee')
                kids = project.factory.successors(st)
                require(kids.flat_successors and not kids.unconstrained_successors,'unresolved cached XMSS branch')
                todo.extend(kids.flat_successors)
                continue
            resume = st.regs.x30
            clobber_scratch(st)
            st.regs.pc = resume
            (next_stage if a in (finish,wots) else todo).append(st)
        covered.extend(c.And(*st.solver.constraints) for st in next_stage)
        all_inputs = c.Solver()
        all_inputs.add(domain)
        require(not all_inputs.satisfiable(extra_constraints=[~c.Or(*covered)]),
                'cached XMSS stage restricted the input domain')
        if height==-1:
            require(len(next_stage)==1,'missing WOTS recovery return')
            todo = next_stage
        elif height<hp:
            require(len(next_stage)==2 and branches=={0,1} and len({x.addr for x in next_stage})==1,
                    'incomplete XMSS sibling dispatch')
            merged,_,_ = next_stage[0].merge(next_stage[1])
            todo = [merged]
        else:
            require(terminal and not next_stage,'missing XMSS root')
