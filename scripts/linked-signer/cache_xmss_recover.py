"""Check the cached SHAKE XMSS climb, including every ordered parent sponge message."""
import angr
import claripy as c
from angr.state_plugins.sim_action_object import SimActionObject
from cell_drop import prove
from driver import clobber_scratch,integer
from image import require
from wots_chains import padded
from cache_fors_recover import absorb_field
from cache_sponge_finish import finish as finish_sponge
from cache_sponge_contract import certified_single
from wots_digits_native import replay_digits


def verify(env,hp,*,caller=None,digit_heap=None):
    project,image,n = env.project,env.image,env.n
    certified_single(image)
    suffix = f'Kj{n:x}_'.encode()
    def fn(stem,family):
        a,w = image.function(stem,family)
        return a,a+4*len(w)
    body = fn(b'5cache9shake_ops16xmss_pk_from_sig'+suffix+b'EB6_',b'6slhdsa')
    wots,_ = fn(b'4simd16wots_pk_from_sig'+suffix+b'EB8_',b'5cache9shake_ops')
    digits,_ = fn(b'4wots11wots_digits'+suffix+b'EB4_',b'6slhdsa')
    absorb_body = fn(b'6Sponge6absorb',b'8shake256')
    absorb = absorb_body[0]
    finish,_ = fn(b'6Sponge6finish',b'8shake256')
    free, = [a for name,a in image.symbols if name.endswith(b'___rust_dealloc')]
    count = 2*n+3
    length = (count+hp)*n
    def load(st,a,size,end='Iend_BE'):
        return st.memory.load(a,size,endness=end,inspect=False)
    def store(st,a,data,end='Iend_BE'):
        st.memory.store(a,data,endness=end,inspect=False)
    if caller is None:
        sp,sig,msg,pk,out,digit_heap,ret = [0x70000000+i*0x10000 for i in range(7)]
        s = env.blank(body[0])
        tree,layer,idx = c.BVS('tree',64),c.BVS('layer',32),c.BVS('leaf',hp).zero_extend(32-hp)
        store(s,sp,layer,'Iend_LE')
        store(s,pk,c.BVS('seed',8*n))
        store(s,sig,c.BVS('xmss_signature',8*length))
        store(s,msg,c.BVS('message',8*n))
        s.regs.sp,s.regs.x30 = sp,ret
        for j,v in enumerate((out,hp,idx.zero_extend(32),sig,length,msg,pk,tree)):
            setattr(s.regs,f'x{j}',v)
    else:
        s = caller
        require(s.addr==body[0] and digit_heap is not None,'incorrect live XMSS entry')
        sp,sig,msg,pk,out,ret = [integer(s,x) for x in
                                (s.regs.sp,s.regs.x3,s.regs.x5,s.regs.x6,s.regs.x0,s.regs.lr)]
        prove(s,c.And(s.regs.x1==hp,s.regs.x4==length,c.ULT(s.regs.x2,1<<hp)),'incorrect live XMSS geometry')
        tree,layer,idx = s.regs.x7,load(s,sp,4,'Iend_LE'),s.regs.w2
    seed,message = load(s,pk,n),load(s,msg,n)
    auth = [load(s,sig+n*(count+j),n) for j in range(hp)]
    roots = []
    ds,capacity,digit_data = None,None,None
    abi = [(f'x{j}',getattr(s.regs,f'x{j}')) for j in range(18,31)]
    vec = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    def workspace(st,a,size):
        p = integer(st,a)
        require(integer(st,st.regs.sp)<=p and p+size<=sp,'XMSS recovery temporary outside frame')
        return p
    def access(st,event):
        p = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        ranges = [(integer(st,st.regs.sp),sp),(out,out+n)]
        if event=='mem_read':
            ranges.extend(((sp,sp+4),(pk,pk+n),(sig,sig+length),(msg,msg+n)))
            if ds is not None and not st.globals.get('xmss_freed'):
                ranges.append((ds,ds+count*4))
        require(any(lo<=p and p+size<=hi for lo,hi in ranges),'cached XMSS native memory extent')
    def watch(st):
        return [(event,st.inspect.b(event,when=angr.BP_BEFORE,action=lambda t,e=event:access(t,e)))
                for event in ('mem_read','mem_write')]
    def detach(st):
        for event,bp in st.globals['xmss_guards']:
            st.inspect.remove_breakpoint(event,bp=bp)
    require(not s.globals.get('xmss_guards'),'overlapping XMSS recovery calls')
    s.globals['xmss_guards'] = watch(s)
    todo = [s]
    for height in range(-1,hp+1):
        domain = tuple(todo[0].solver.constraints)
        if height>=0 and height<hp:
            odd = idx[height:height]==1
            addr = c.Concat(layer,c.BVV(0,32),tree,c.BVV(2,32),c.BVV(0,32),c.BVV(height+1,32),c.LShR(idx,height+1))
            children = c.If(odd,c.Concat(auth[height],roots[height]),c.Concat(roots[height],auth[height]))
            preimage = padded(c.Concat(seed,addr,children))
            permutation = env.packed_lanes.apply(preimage)
            roots.append(permutation.get_bytes(0,n))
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
                require(height==hp and not terminal and st.globals.get('xmss_freed'),'incorrect XMSS recovery return')
                prove(st,c.And(load(st,out,n)==roots[-1],st.regs.sp==sp,
                               *(getattr(st.regs,r)==v for r,v in abi),
                               *(getattr(st.regs,f'q{j}')[63:0]==v for j,v in enumerate(vec,8))),
                      'incorrect XMSS root or preserved register')
                covered.append(c.And(*st.solver.constraints))
                returned = st
                terminal = True
                continue
            if a==digits:
                require(height==-1 and not st.globals.get('xmss_digits'),'unexpected WOTS digit call')
                prove(st,x[0]==msg,'XMSS recovery lost the message')
                workspace(st,x[8],24)
                detach(st)
                st,ds,capacity = replay_digits(env,st,digits,message,digit_heap)
                digit_data = load(st,ds,4*count)
                st.globals['xmss_digits'] = True
                st.globals['xmss_guards'] = watch(st)
                todo.append(st)
                continue
            elif a==wots:
                require(height==-1 and st.globals.get('xmss_digits'),'missing recovery digits')
                p = workspace(st,x[3],28)
                adrs = c.Concat(c.BVV(0,64),idx,c.BVV(0,32),layer,tree)
                prove(st,c.And(x[0]==sig,x[1]==length,x[2]==pk,x[4]==ds,x[5]==count,
                               load(st,ds,4*count)==digit_data,load(st,p,28,'Iend_LE')==adrs),
                      'incorrect WOTS recovery source, seed, digits or address')
                from cache_wots_recover import recovered_leaf
                workspace(st,x[8],n)
                detach(st)
                roots.append(recovered_leaf(env,st))
                st.globals['xmss_guards'] = watch(st)
                next_stage.append(st)
                continue
            elif a==free:
                require(height==0 and not st.globals.get('xmss_freed'),'unexpected recovery digit deallocation')
                prove(st,c.And(x[0]==ds,x[1]==4*capacity,x[2]==4),'incorrect recovery digits deallocation')
                st.globals['xmss_freed'] = True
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
                    detach(st)
                    st,_,_ = absorb_field(env,st,absorb_body,p,base,load(st,base,size),raw,pos)
                    st.globals['xmss_guards'] = watch(st)
                    todo.append(st)
                else:
                    require(pos==3*n+32 and size==n,'incorrect XMSS hash width')
                    mask = (0x1f << (8*(199-pos))) | (0x80 << (8*64))
                    prove(st,(raw^mask)==preimage,'incorrect XMSS parent hash address or child order')
                    branch = integer(st,idx[height:height])
                    branches.add(branch)
                    dest = workspace(st,x[1],n)
                    detach(st)
                    st = finish_sponge(env,st,p,dest,roots[-1],c.BVV(pos,64),permutation=permutation)
                    st.globals['xmss_guards'] = watch(st)
                    next_stage.append(st)
                continue
            else:
                require(body[0]<=a<body[1],'unexpected reachable cached XMSS callee')
                kids = project.factory.successors(st)
                require(kids.flat_successors and not kids.unconstrained_successors,'unresolved cached XMSS branch')
                todo.extend(kids.flat_successors)
                continue
            resume = st.regs.x30
            clobber_scratch(st)
            st.regs.pc = resume
            todo.append(st)
        covered.extend(c.And(*st.solver.constraints) for st in next_stage)
        all_inputs = c.Solver()
        all_inputs.add(domain)
        require(not all_inputs.satisfiable(extra_constraints=[~c.Or(*covered)]),
                'cached XMSS stage restricted the input domain')
        if height==-1:
            require(len(next_stage)==1,'missing WOTS recovery return')
            todo = next_stage
        elif height<hp:
            require(len(next_stage)==len(branches) and branches and (caller is not None or branches=={0,1})
                    and len({x.addr for x in next_stage})==1,
                    'incomplete XMSS sibling dispatch')
            for st in next_stage:
                detach(st)
            merged = next_stage[0]
            if len(next_stage)==2:
                conditions = [[SimActionObject(idx[height:height]==integer(st,idx[height:height]))] for st in next_stage]
                merged,_,_ = merged.merge(next_stage[1],merge_conditions=conditions)
            merged.globals['xmss_guards'] = watch(merged)
            todo = [merged]
        else:
            require(terminal and not next_stage,'missing XMSS root')
    detach(returned)
    for key in ('xmss_freed','xmss_digits','xmss_guards'):
        del returned.globals[key]
    return returned,load(returned,out,n)
