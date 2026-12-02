"""Replay SHAKE padding, the permutation call and extraction in the public caller's frame."""
from wots_batch import READBUF
from wots_chains import agrees,angr,blob,c,integer,load,require,return_call,unsigned
from driver import retire_frame


def return_permutation(st,sponge):
    # cache_single.decode checks the 96-byte save area, 656-byte local
    # allocation and the array mapper's nested 16-byte save area.
    top = integer(st,st.regs.sp)
    bottom = top-96-656-16
    require(bottom>=0 and top%16==0 and (sponge+200<=bottom or top<=sponge),
            'single permutation stack overlaps its lanes or is invalid')
    retire_frame(st,bottom,top)
    return_call(st)


def finish(env,t,sponge,dst,result,cursor,*,permutation=None):
    start,end = env.fun(b'6Sponge6finish',b'6slhdsa8shake256')
    single = env.fun(b'4sha36single',b'8shake256')[0]
    n = result.size()//8
    stack,resume = integer(t,t.regs.sp),integer(t,t.regs.lr)
    require(dst+n<=sponge or sponge+208<=dst,'overlapping public SHAKE output and state')
    agrees(t,c.ULT(cursor,136),True,'public SHAKE cursor exceeds its rate')
    before = [unsigned(t,sponge+8*i) for i in range(25)]
    selected = c.LShR(cursor,3)
    copied = set()
    permuted = False
    def access(st,event):
        addr = getattr(st.inspect,event+'_address')
        length = getattr(st.inspect,event+'_length')
        if length is None:
            length = getattr(st.inspect,event+'_expr').size()//8
        size = integer(st,length)
        # Lift the two accesses through lanes[pos/8] without concretizing pos.
        if (st.addr,event) in ((start+14*4,'mem_read'),(start+16*4,'mem_write')):
            require(size==8,'SHAKE padding lane access width')
            agrees(st,addr,sponge+8*selected,'SHAKE dynamic padding lane address')
            if event=='mem_read':
                word = c.ite_dict(selected,dict(enumerate(before[:17])),c.BVV(0,64))
                st.memory.store(READBUF,word,endness='Iend_LE',inspect=False)
            else:
                value = st.inspect.mem_write_expr
                for i in range(17):
                    st.memory.store(sponge+8*i,c.If(selected==i,value,before[i]),endness='Iend_LE',inspect=False)
            setattr(st.inspect,event+'_address',READBUF)
            return
        at = integer(st,addr)
        if integer(st,st.regs.sp)<=at and at+size<=stack:
            return
        if sponge<=at and at+size<=sponge+208:
            require(event=='mem_read' or (not permuted and at==sponge+128 and size==8),
                    'unexpected public SHAKE lane write')
            return
        require(permuted and event=='mem_write' and size==1 and at==dst+len(copied) and at<dst+n,
                'unexpected public SHAKE output access')
        copied.add(at)
    guards = [(ev,t.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:access(st,e)))
              for ev in ('mem_read','mem_write')]
    for _ in range(32+8*n):
        if t.addr==single:
            require(not permuted,'extra public SHAKE permutation')
            agrees(t,t.regs.x0,sponge,'public SHAKE permutation input')
            mask = c.BVV(31,64)<<((cursor&7)*8)
            for i,old in enumerate(before):
                expected = c.If(selected==i,old^mask,old) if i<17 else old
                if i==16:
                    expected ^= 1<<63
                raw = t.memory.load(sponge+8*i,8,endness='Iend_LE',inspect=False)
                agrees(t,raw,expected,'public SHAKE permutation preimage')
            # The machine permutation theorem identifies these 200 result bytes.
            # Split off the prefix so the signer can use arbitrary digest bytes
            # without re-expanding 24 Keccak rounds at every downstream branch.
            if permutation is None:
                output = c.Concat(result,blob('remaining_permutation_bytes',200-n))
            else:
                require(permutation.size()==1600,'incomplete final SHAKE permutation')
                agrees(t,permutation.get_bytes(0,n),result,'incorrect final SHAKE prefix')
                output = permutation
            t.memory.store(sponge,output,endness='Iend_BE',inspect=False)
            permuted = True
            return_permutation(t,sponge)
        elif t.addr==resume:
            require(permuted and len(copied)==n,'incomplete native public SHAKE squeeze')
            for ev,bp in guards:
                t.inspect.remove_breakpoint(ev,bp=bp)
            agrees(t,load(t,dst,n),result,'public SHAKE extracted a different permutation prefix')
            agrees(t,t.regs.sp,stack,'public SHAKE finalizer return frame')
            return t
        else:
            require(start<=t.addr<end,'unexpected public SHAKE finalizer edge')
            nx = env.project.factory.successors(t)
            require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'ambiguous public SHAKE finalizer')
            t = nx.flat_successors[0]
    raise ValueError('public SHAKE finalizer did not return')
