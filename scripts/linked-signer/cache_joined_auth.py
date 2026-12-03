"""Follow the joined XMSS authentication path into root recovery."""
from wots_chains import STACK,agrees,angr,blob,c,integer,load,require,return_call,unsigned


def auth_recovery(env,t,signer,code,shake,j,root,seed,address,params,layer,signed,samples,temp,check_keys):
    n = env.n
    hp = len(samples)
    width = signed.size()//8
    end = layer+width+hp*n
    frame = integer(t,t.regs.sp)
    free = env.fun(b'___rust_dealloc',b'___rustc')[0]
    stem = b'16xmss_pk_from_sig' if shake else b'4xmss16xmss_pk_from_sig'
    suffix = f'Kj{n:x}_EB{6 if shake else 4}_'.encode()
    recovery = env.fun(stem+suffix,b'9shake_ops' if shake else b'6slhdsa')[0]
    acquires = {op.address:op for op in code if op.mnemonic in ('ldapr','ldapur')}
    used = 0
    released = False
    copied = set()
    def access(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = integer(st,getattr(st.inspect,event+'_length'))
        if frame<=at and at+size<=STACK:
            return
        if event=='mem_read':
            if used:
                payload = samples[used-1].base+(8 if n==24 else 0)
                if payload<=at and at+size<=payload+n:
                    return
            if st.addr==recovery and layer<=at and at+size<=end:
                return
        elif used:
            dest = layer+width+(used-1)*n
            if dest<=at and at+size<=dest+n:
                lanes = set(range(at,at+size))
                require(not copied.intersection(lanes),'duplicate joined authentication path write')
                copied.update(lanes)
                return
        raise ValueError(f'joined XMSS {event} outside its active row at {at:#x}')
    guards = []
    for event in ('mem_read','mem_write'):
        bp = t.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:access(st,e))
        guards.append((event,bp))
    for _ in range(64+12*hp):
        pc = t.addr
        if pc==recovery:
            check_keys(t)
            require(used==hp and released,'joined XMSS recovery before complete layer')
            require(copied==set(range(layer+width,end)),'incomplete joined authentication path write')
            joined = c.Concat(signed,*(s.digest for s in samples))
            agrees(t,load(t,layer,end-layer),joined,'XMSS recovery signature differs from published rows')
            tree = address.get_bytes(0,8).reversed
            leaf = address.get_bytes(16,4).reversed.zero_extend(32)
            if shake:
                args = (None,hp,leaf,layer,end-layer,None,seed,tree)
                msg,out = t.regs.x5,t.regs.x0
                agrees(t,unsigned(t,t.regs.sp,4),j,'joined SHAKE recovery layer')
            else:
                args = (params,leaf,layer,end-layer,None,seed)
                msg,out = t.regs.x4,t.regs.x8
                base = c.Concat(address.get_bytes(0,16),c.BVV(0,96))
                agrees(t,load(t,t.regs.x6,28),base,'joined XMSS recovery address')
            for i,arg in enumerate(args):
                if arg is not None:
                    agrees(t,getattr(t.regs,f'x{i}'),arg,'joined XMSS recovery arguments')
            agrees(t,load(t,msg,n),root,'joined XMSS recovery lost its incoming root')
            ptr = integer(t,out)
            require(frame<=ptr and ptr+n<=STACK,'joined XMSS recovery output outside signer frame')
            if shake:
                from cache_xmss_recover import verify as recover
                for event,bp in guards:
                    t.inspect.remove_breakpoint(event,bp=bp)
                return recover(env,hp,caller=t,digit_heap=temp)
            next_root = blob('joined_recovered_xmss_root',n)
            t.memory.store(ptr,next_root,size=n,endness='Iend_BE')
            return_call(t)
            for event,bp in guards:
                t.inspect.remove_breakpoint(event,bp=bp)
            return t,next_root
        if pc==free:
            require(not released,'duplicate WOTS allocation release')
            for i,arg in enumerate((temp,width,1)):
                agrees(t,getattr(t.regs,f'x{i}'),arg,'joined WOTS allocation release')
            released = True
            return_call(t)
        elif pc in acquires:
            op = acquires[pc]
            require(used<hp and released,'unexpected joined XMSS acquire')
            cell = samples[used]
            mem = op.operands[1].mem
            at = getattr(t.regs,op.reg_name(mem.base))+mem.disp
            agrees(t,at,cell.flag,'joined XMSS acquire used a different publication')
            observed = t.memory.load(integer(t,at),8,endness='Iend_LE',inspect=False)
            agrees(t,observed,0,'joined XMSS cell incomplete')
            setattr(t.regs,op.reg_name(op.operands[0].reg),observed)
            t.regs.pc = pc+4
            used += 1
        else:
            require(signer<=pc<signer+4*len(code),f'unexpected call in joined XMSS layer at {pc:#x}')
            nx = env.project.factory.successors(t,extra_stop_points=set(acquires))
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'ambiguous joined XMSS layer')
            t = nx.flat_successors[0]
    raise ValueError('joined XMSS layer missed root recovery')
