"""Check native job construction and unstable sorting for every FIPS geometry and cache shape."""
from capstone import Cs,CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN
from sha256_seed import SeedCompression
from wots_chains import (KEY,STACK,RESULT,agrees,angr,blob,c,integer,load,put,require,
                         return_call,unsigned,wrbytes)


def verify(env,geometry,shake,hit,imports,cold=False):
    n = env.n
    h,d,hp,a,k = geometry
    md = (a*k+7)//8
    m = md+(h-hp+7)//8+(hp+7)//8
    active = d-1-int(hit)
    family = b'9shake_ops' if shake else b'8sha2_ops'
    pc,ws = env.image.function(f'16sign_from_digestKj{n:x}_EB6_'.encode(),family)
    dis = Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    dis.detail = True
    code = list(dis.disasm(env.image.read(b'__text',pc,4*len(ws)),pc))
    hi = next(i for i,op in enumerate(code) if op.mnemonic=='umulh')
    entry = code[hi-(5 if shake else 6)]
    orig = entry.operands[-1].mem.disp-(0 if shake else 8)
    def sym(stem):
        at, = [a for name,a in env.image.symbols if name.endswith(stem)]
        return at
    alloc,shim = sym(b'___rust_alloc'),sym(b'___rust_no_alloc_shim_is_unstable_v2')
    available, = [a for name,a in env.image.symbols if b'4pool11PARALLELISM' in name]
    init, = [a for name,a in env.image.symbols if name.startswith(b'__RINvM') and b'4pool17available_threads' in name and b'10initialize' in name]
    once_state = blob('uninitialized_Once',8) if cold else 0
    def once(t):
        agrees(t,t.regs.x8,available,'wrong parallelism Once address')
        t.regs.x8 = once_state
    acq = next(i for i,w in enumerate(ws) if w==0xf8bfc108)
    env.project.hook(pc+4*acq,once,length=4)
    if not shake and n==16:
        SeedCompression(blob('seed',16)).install(env.project,pc,ws[:acq])
    seedfn = env.fun(b'4hash8seed_ctx'+f'Kj{n:x}_EB4_'.encode(),b'6slhdsa')[0] if not shake and n!=16 else None
    decoder = env.fun(b'4util7base_2b',b'6slhdsa')[0]
    par,sk,pk,r,dig,top,sub,layers,indices,queue = [KEY+0xd00000+65536*j for j in range(10)]
    s = env.blank(pc)
    workers = blob('available_threads',8)
    s.add_constraints(c.UGE(workers,2))
    if cold:
        s.add_constraints(once_state!=0)
    for j,v in enumerate((par,sk,pk,r,dig,m,top,(2<<hp)-1)):
        setattr(s.regs,f'x{j}',v)
    s.regs.x8 = RESULT
    put(s,STACK,sub if hit else 0,8)
    put(s,STACK+8,(2<<hp)-1 if hit else 0,8)
    for i,v in enumerate(geometry):
        put(s,par+16+4*i,v,4)
    digest = blob('public_digest',m)
    wrbytes(s,dig,digest)
    wrbytes(s,pk,blob('public_seed',n))
    if not cold:
        put(s,available+8,workers,8)
    digits = [digest[(m*8-1)-a*j:(m*8)-a*(j+1)].zero_extend(32-a) for j in range(k)]
    capacity = active*hp+k*8
    planned = []
    for layer in range(active):
        for level in range(hp):
            slot = layer*hp+level
            planned.append(((0,slot),512<<level,[(8,4,0),(12,4,level),(16,8,layer),(24,8,slot)]))
    cutoff = min(a,7 if shake else 8)
    for i in range(0,k,8 if shake else 1):
        lanes = min(8,k-i)
        if shake:
            small = [(8,4,2),(12,4,cutoff),(16,8,i),(24,8,lanes)]
        else:
            small = [(8,4,2),(12,4,i),(16,4,digits[i]),(20,4,cutoff)]
        planned.append(((2,i),3<<cutoff,small))
        for level in range(cutoff,a):
            slot = i*(a+1)+1+level
            if shake:
                row = [(8,4,1),(12,4,level),(16,8,i),(24,8,lanes)]
                key = (1,i,level)
            else:
                node = (i<<(a-level))+(c.LShR(digits[i],level)^1)
                row = [(8,4,1),(12,4,level),(16,4,node),(24,8,slot)]
                key = (1,slot)
            planned.append((key,3<<level,row))
    spans = []
    def guard(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        valid = [(integer(st,st.regs.sp),STACK),*spans]
        if event=='mem_read':
            cp,cs = env.const
            valid += [(cp,cp+cs),(available,available+16),(par+16,par+36),(pk,pk+n),
                      (dig,dig+m),(STACK,STACK+16)]
        require(any(lo<=at and at+size<=end for lo,end in valid),f'queue planner {event} outside live storage {at:#x}')
    for event in ('mem_read','mem_write'):
        s.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:guard(st,e))
    allowed = [(pc,pc+4*len(ws))]
    for name,at in env.image.symbols:
        if name.startswith(b'__R') and b'4sort' in name:
            allowed.append((at,env.image.starts[env.image.starts.index(at)+1]))
    stage = 0
    for _ in range(40000):
        at = s.addr
        if at==entry.address:
            require(stage==3,'queued jobs missing their storage or indices')
            p = integer(s,s.regs.sp)+orig
            for delta,val in ((0,capacity),(8,queue),(16,len(planned))):
                agrees(s,unsigned(s,p+delta),val,'wrong sorted vector header')
            todo = {key:(weight,row) for key,weight,row in planned}
            last = 1<<64
            for j in range(len(planned)):
                q = queue+32*j
                tag = integer(s,unsigned(s,q+8,4))
                if tag==0 or (tag==1 and not shake):
                    key = (tag,integer(s,unsigned(s,q+24)))
                elif tag==2:
                    key = (tag,integer(s,unsigned(s,q+(16 if shake else 12),8 if shake else 4)))
                else:
                    key = (tag,integer(s,unsigned(s,q+16)),integer(s,unsigned(s,q+12,4)))
                require(key in todo,'sort lost, copied or invented a worker job')
                weight,fields = todo.pop(key)
                require(weight<=last,'queue sort is not largest-work-first')
                agrees(s,unsigned(s,q),weight,'wrong native job weight')
                for offset,width,value in fields:
                    agrees(s,unsigned(s,q+offset,width),value,'wrong sorted job operand')
                last = weight
            require(not todo,'sort omitted a scheduled job')
            return
        if at==alloc:
            require(stage in (0,2),'unexpected job-planner allocation')
            dest,size = (layers,40*d) if stage==0 else (queue,32*capacity)
            agrees(s,s.regs.x0,size,'job planner allocation size')
            agrees(s,s.regs.x1,8,'job planner allocation alignment')
            spans.append((dest,dest+size))
            stage += 1
            return_call(s,dest)
        elif at==decoder:
            require(stage==1,'misplaced FORS decoder')
            for j,v in enumerate((dig,md,a,k)):
                agrees(s,getattr(s.regs,f'x{j}'),v,'job planner FORS decoder')
            spans.append((indices,indices+4*k))
            for j,v in enumerate(digits):
                put(s,indices+j*4,v,4)
            p = integer(s,s.regs.x8)
            for j,v in enumerate((k,indices,k)):
                put(s,p+j*8,v,8)
            stage = 2
            return_call(s)
        elif at==init:
            require(cold and stage==0,'misplaced worker-count initialization')
            agrees(s,s.regs.x0,available,'wrong worker-count Once')
            s.memory.store(available+8,workers,endness='Iend_LE',inspect=False)
            return_call(s)
        elif at==shim:
            return_call(s)
        elif at==seedfn:
            agrees(s,s.regs.x0,pk,'job planner seed context')
            wrbytes(s,s.regs.x8,blob('seed_context',120 if n==24 else 128))
            return_call(s)
        elif imports.get(at) in ('_memcpy','_memmove'):
            dst,src,size = [integer(s,getattr(s.regs,f'x{j}')) for j in range(3)]
            require(size<=32*capacity,'oversized sort copy')
            if imports[at]=='_memcpy':
                require(src+size<=dst or dst+size<=src,'overlapping sort memcpy')
            words = [load(s,src+j,min(8,size-j)) for j in range(0,size,8)]
            for j,v in enumerate(words):
                wrbytes(s,dst+8*j,v)
            return_call(s,dst)
        else:
            require(any(lo<=at<end for lo,end in allowed),f'unexpected native job-planner callee {at:#x}')
            nx = env.project.factory.successors(s,extra_stop_points={entry.address})
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'symbolic queue control flow')
            s = nx.flat_successors[0]
    raise ValueError('native queue planning failed to finish')
