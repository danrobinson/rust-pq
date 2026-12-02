"""Follow the recovered FORS root through the per-layer WOTS signature append."""
from cache_serial_wots import Wots
from cache_wots_sign import signature_bytes,verify as verify_driver
from wots_digits_native import replay_digits
from wots_chains import STACK,agrees,angr,c,integer,load,require,return_call


def wots_append(env,t,signer,length,imports,shim,shake,root,sk,seed,address,layers,signature,prefix,ids,k,root_ptr,check_keys):
    n = env.n
    digits = signature+2*65536
    dest = signature+3*65536
    wots = Wots(env,shake,digits)
    width = n*wots.count
    zero,free = [env.fun(stem,b'___rustc')[0] for stem in (b'___rust_alloc_zeroed',b'___rust_dealloc')]
    frame = integer(t,t.regs.sp)
    digit_capacity = None
    allocated = False
    signed = None
    def access(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        size = integer(st,size)
        ranges = [(frame,STACK)]
        if event=='mem_read':
            ranges += [(layers,layers+40)]
            if shake and st.addr==wots.sign:
                ranges += [(sk,sk+n),(seed,seed+n)]
            if root_ptr is not None:
                ranges.append((root_ptr,root_ptr+n))
        if wots.ready or st.addr==wots.digits:
            ranges.append((digits,digits+4*wots.count))
        if imports.get(st.addr)=='_memcpy' and signed is not None:
            ranges.append((signature+prefix,signature+prefix+width))
        if allocated:
            ranges.append((dest,dest+width))
        require(any(lo<=at and at+size<=hi for lo,hi in ranges),
                f'joined WOTS {event} outside live storage at {at:#x}')
    def watch(st):
        return [(ev,st.inspect.b(ev,when=angr.BP_BEFORE,action=lambda state,e=ev:access(state,e)))
                for ev in ('mem_read','mem_write')]
    guards = watch(t)
    for _ in range(80):
        pc = t.addr
        if pc==wots.digits:
            require(not wots.ready,'duplicate joined WOTS digit conversion')
            for event,bp in guards:
                t.inspect.remove_breakpoint(event,bp=bp)
            t,ptr,digit_capacity = replay_digits(env,t,wots.digits,root,digits)
            if shake:
                digits = wots.digits_ptr = ptr
            wots.ready = True
            guards = watch(t)
        elif pc==wots.sign:
            check_keys(t)
            require(signed is None and ids is None,'WOTS sign before FORS cleanup or duplicate call')
            if shake or n==32:
                require(not allocated,'unexpected external WOTS allocation')
                allocated = True
            require(allocated,'WOTS output missing storage')
            signature_value = None
            if shake:
                layout = tuple(integer(t,v) for v in (t.regs.sp,t.regs.x0,t.regs.x1,t.regs.x2,
                                                      t.regs.x3,dest,t.regs.x8,t.regs.lr))
                if layout not in env.wots_driver_layouts:
                    env.wots_driver_layouts[layout] = verify_driver(env,layout)
                bottom = env.wots_driver_layouts[layout]
                t.memory.store(bottom,c.BVS('retired_sign_frame',8*(layout[0]-bottom)),inspect=False)
                digit_words = [load(t,digits+4*j,4).reversed for j in range(wots.count)]
                signature_value = signature_bytes(env,load(t,seed,n),load(t,sk,n),address,digit_words)
            signed = wots.sign_message(t,root,sk,seed,address,dest,width,signature=signature_value)
        elif pc==zero:
            require(not allocated and not shake and n<32,'unexpected WOTS zeroed allocation')
            agrees(t,t.regs.x0,width,'joined WOTS allocation size')
            agrees(t,t.regs.x1,1,'joined WOTS allocation alignment')
            allocated = True
            t.memory.store(dest,c.BVV(0,width*8),endness='Iend_BE')
            return_call(t,dest)
        elif pc==free:
            if ids is not None:
                args = (ids,4*k,4)
                ids = None
            else:
                require(shake and signed is not None and digits is not None,'unexpected pre-append free')
                args = (digits,4*digit_capacity,4)
                digits = None
            for i,arg in enumerate(args):
                agrees(t,getattr(t.regs,f'x{i}'),arg,'joined WOTS temporary deallocation')
            return_call(t)
        elif pc==shim:
            return_call(t)
        elif imports.get(pc)=='_memcpy':
            require(signed is not None,'WOTS append before signing')
            require(not shake or digits is None,'SHAKE WOTS retained its digit allocation')
            for i,arg in enumerate((signature+prefix,dest,width)):
                agrees(t,getattr(t.regs,f'x{i}'),arg,'joined WOTS signature append')
            data = load(t,t.regs.x1,width)
            agrees(t,data,signed,'joined WOTS bytes differ from signing result')
            t.memory.store(t.regs.x0,data,endness='Iend_BE')
            agrees(t,load(t,signature+prefix,width),signed,'joined WOTS signature bytes')
            return_call(t,signature+prefix)
            for event,bp in guards:
                t.inspect.remove_breakpoint(event,bp=bp)
            return t,signed
        else:
            require(signer<=pc<signer+4*length,f'unexpected call in joined WOTS layer at {pc:#x}')
            nx = env.project.factory.successors(t)
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'ambiguous WOTS layer')
            t = nx.flat_successors[0]
    raise ValueError('joined WOTS layer missed its signature append')
