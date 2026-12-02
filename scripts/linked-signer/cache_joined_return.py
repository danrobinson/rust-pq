"""Replay cached siblings and normal cleanup of the parallel signature."""
from cache_callback_join import next_instruction
from wots_batch import READBUF
from wots_chains import STACK,agrees,angr,c,integer,load,require,return_call,unsigned


def cached_auth(env,t,signer,length,base,leaf,hp,dest,temp):
    n = env.n
    frame = integer(t,t.regs.sp)
    siblings = []
    for level in range(hp):
        row = (2<<hp)-(2<<(hp-level))
        sibling = c.LShR(leaf,level)^1
        count = 1<<(hp-level)
        agrees(t,c.ULT(sibling,count),True,'cached sibling outside its tree level')
        ptr = c.simplify(base+n*(row+sibling.zero_extend(32)))
        if ptr.concrete:
            value = load(t,ptr,n)
        else:
            # The address checked at the native load selects one row of this
            # very allocation. The checked bound makes the default unreachable.
            nodes = {i:load(t,base+n*(row+i),n) for i in range(count)}
            value = c.ite_dict(sibling,nodes,nodes[0])
        siblings.append((ptr,value))
    free = env.fun(b'___rust_dealloc',b'___rustc')[0]
    copied = set()
    released = False
    def access(st,event):
        addr = getattr(st.inspect,event+'_address')
        size = integer(st,getattr(st.inspect,event+'_length'))
        if event=='mem_read' and (not isinstance(addr,int) and addr.symbolic or
                                  base<=integer(st,addr)<base+n*((2<<hp)-1)):
            for expected,value in siblings:
                delta = c.simplify(addr-expected)
                if delta.concrete or st.solver.unique(delta):
                    off = integer(st,delta)
                    if off+size<=n:
                        st.memory.store(READBUF,value.get_bytes(off,size),endness='Iend_BE',inspect=False)
                        st.inspect.mem_read_address = READBUF
                        return
            raise ValueError('joined caller read a different cached sibling')
        at = integer(st,addr)
        if frame<=at and at+size<=STACK:
            return
        if event=='mem_write' and dest<=at and at+size<=dest+hp*n:
            block = set(range(at,at+size))
            require(not copied.intersection(block),'overlapping cached signature writes')
            copied.update(block)
            return
        raise ValueError(f'unexpected cached path {event} at {at:#x}')
    guards = []
    for event in ('mem_read','mem_write'):
        bp = t.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:access(st,e))
        guards.append((event,bp))
    for _ in range(120+80*hp):
        if len(copied)==hp*n:
            require(released,'cached authentication path retained WOTS buffer')
            for event,bp in guards:
                t.inspect.remove_breakpoint(event,bp=bp)
            rows = [value for _,value in siblings]
            agrees(t,load(t,dest,n*hp),c.Concat(*rows),'joined cached authentication path')
            return t,rows
        if t.addr==free:
            require(not released,'duplicate cached WOTS deallocation')
            for i,arg in enumerate((temp,n*(2*n+3),1)):
                agrees(t,getattr(t.regs,f'x{i}'),arg,'cached WOTS deallocation')
            released = True
            return_call(t)
        else:
            require(signer<=t.addr<signer+4*length,'unexpected callee during cached authentication path')
            t = next_instruction(env,t)
    raise ValueError('incomplete cached authentication path')


def signature_return(env,t,signer,length,allocations,signature,capacity,parts,saved,output,resume):
    free = env.fun(b'___rust_dealloc',b'___rustc')[0]
    frame = integer(t,t.regs.sp)
    def access(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = integer(st,getattr(st.inspect,event+'_length'))
        if frame<=at and at+size<=STACK or output<=at and at+size<=output+24:
            return
        require(event=='mem_read' and any(p<=at and at+size<=p+sz for p,(sz,_) in allocations.items()),
                f'joined signature cleanup {event} outside live storage at {at:#x}')
    guards = []
    for event in ('mem_read','mem_write'):
        bp = t.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:access(st,e))
        guards.append((event,bp))
    for _ in range(5000):
        if t.addr==resume:
            require(not allocations,'joined signature returned with unreleased temporaries')
            for event,bp in guards:
                t.inspect.remove_breakpoint(event,bp=bp)
            for i,value in enumerate((capacity,signature,capacity)):
                agrees(t,unsigned(t,output+i*8),value,'joined returned signature descriptor')
            offset = 0
            for part in parts:
                size = part.size()//8
                agrees(t,load(t,signature+offset,size),part,'joined returned signature bytes')
                offset += size
            require(offset==capacity,'joined signature coverage')
            agrees(t,t.regs.sp,STACK,'joined signature return SP')
            for name,value in saved.items():
                agrees(t,getattr(t.regs,name),value,'joined signature return '+name)
            return t
        if t.addr==free:
            ptr,size,align = [integer(t,getattr(t.regs,f'x{i}')) for i in range(3)]
            require(allocations.pop(ptr,None)==(size,align),'joined cleanup released wrong allocation')
            return_call(t)
        else:
            require(signer<=t.addr<signer+4*length,f'unexpected joined cleanup call {t.addr:#x}')
            nx = env.project.factory.successors(t)
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'ambiguous joined cleanup')
            t = nx.flat_successors[0]
    raise ValueError('missing joined signer return')
