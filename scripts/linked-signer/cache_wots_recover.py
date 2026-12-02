"""Verify the cached eight-lane SHAKE WOTS recovery driver in the release executable."""
from driver import retire_frame
from wots_batch import Batch, READBUF, WRITEBUF
from wots_chains import agrees, c, integer, load, require, return_call, wrbytes


class Recovery(Batch):
    lanes = 8

    def __init__(self,env,bzero,layout=None):
        from cache_sponge_contract import certified_single
        certified_single(env.image)
        self.e,self.n,self.kind = env,env.n,'recover'
        self.chain_count = 2*self.n+3
        stem = b'5cache9shake_ops'
        suffix = f'Kj{self.n:x}_EB8_'.encode()
        self.body = env.fun(b'4simd16wots_pk_from_sig'+suffix,stem)
        absorb = env.fun(b'6Sponge6absorb',b'8shake256')
        finish = env.fun(b'6Sponge6finish',b'8shake256')
        self.allowed = [self.body,absorb,finish]
        self.calls = {env.fun(b'4simd6chains'+suffix,stem)[0]:'eight',
                      env.fun(b'4simd11chain_order',stem)[0]:'order',bzero:'bzero',
                      env.fun(b'4sha36single',b'8shake256')[0]:'single'}
        # The cached routine inlines sponge initialization. Its first absorb
        # starts the transcript already checked at each permutation by Batch.
        self.native = {finish[0]:'finish'}
        self.first_absorb = absorb[0]
        self.calls[absorb[0]] = 'initial_absorb'
        for name,pc in env.image.symbols:
            if stem+b'4simd16wots_pk_from_sig' in name and b'7try_map' in name:
                self.allowed.append(env.fun(name,b'4core'))
        if layout is not None:
            (self.stack_top,self.signature_ptr,self.seed_ptr,self.address_ptr,self.digits_ptr,
             self.result_ptr,self.return_pc) = layout
        spans = sorted(((self.signature_ptr,self.signature_ptr+self.n*self.chain_count),
                        (self.seed_ptr,self.seed_ptr+self.n),(self.address_ptr,self.address_ptr+28),
                        (self.digits_ptr,self.digits_ptr+4*self.chain_count),(self.result_ptr,self.result_ptr+self.n),
                        (READBUF,READBUF+64),(WRITEBUF,WRITEBUF+64)))
        require(all(0<=lo<hi<=2**64 for lo,hi in spans) and
                all(a[1]<=b[0] for a,b in zip(spans,spans[1:])),'overlapping WOTS recovery operands')
        self.spans = spans
        self.bottom = self.stack_top
        self.chain_frames = env.wots_chain_frames
        self.initialize_state(env.packed_lanes.apply)

    def observe(self,sp):
        if sp<self.bottom:
            require(all(hi<=sp or self.stack_top<=lo for lo,hi in self.spans),
                    'WOTS recovery frame overlaps operands')
            self.bottom = sp

    def memory(self,s,kind):
        sp = integer(s,s.regs.sp)
        self.observe(sp)
        operand = getattr(s.inspect,'mem_'+kind+'_address')
        if isinstance(operand,int) or operand.concrete:
            p = integer(s,operand)
            if self.stack_top-16384<=p<self.stack_top:
                require(sp<=p,'WOTS recovery access below its active frame')
        return super().memory(s,kind)

    def handle(self,s,name):
        if name=='initial_absorb':
            self.materialize(s)
            self.started = True
            del self.calls[self.first_absorb]
            return
        if name=='order':
            from wots_order import prove
            top = integer(s,s.regs.sp)
            dst = integer(s,s.regs.x8)
            self.observe(top-176)
            entry = self.e.fun(b'4simd11chain_order',b'5cache9shake_ops')
            require(s.addr==entry[0] and prove(self.e,self.e.path,entry,stack=top,digits=self.digits_ptr,
                    result=dst,resume=integer(s,s.regs.x30))==67,'incomplete WOTS recovery ordering')
            retire_frame(s,top-176,top)
            s.memory.store(dst,c.BVV(0,67*64),inspect=False)
        if name!='eight':
            return super().handle(s,name)
        self.flush()
        require(self.order_seen and self.at<self.chain_count,'unexpected WOTS recovery batch')
        x = [getattr(s.regs,f'x{j}') for j in range(8)]
        def buffer(j,size):
            p = integer(s,x[j])
            require(integer(s,s.regs.sp)<=p and p+size<=self.stack_top,'invalid packed recovery buffer')
            return p
        offset = 4 if self.n==16 else 3
        if self.n==16:
            agrees(s,c.Concat(x[1].reversed,x[2].reversed),self.seed,'packed recovery seed')
        else:
            agrees(s,x[1],self.seed_ptr,'recovery public seed')
        agrees(s,x[offset-1],self.address_ptr,'recovery address')
        ids = buffer(offset,64)
        inputs = buffer(offset+1,8*self.n)
        begin,end = [buffer(offset+j,32) for j in (2,3)]
        ks = [min(self.at+j,self.chain_count-1) for j in range(8)]
        outs = [self.choose(k) for k in ks]
        for j,k in enumerate(ks):
            agrees(s,load(s,ids+8*j,8).reversed,self.ids[k],'recovery chain ID')
            agrees(s,load(s,inputs+j*self.n,self.n),self.sig[k],'selected signature bytes')
            agrees(s,load(s,begin+4*j,4).reversed,self.ds[k],'starting WOTS digit')
            agrees(s,load(s,end+4*j,4).reversed,15,'terminal WOTS step')
            for base,size in ((self.digits_ptr,4),(self.signature_ptr,self.n)):
                require(all((base,k,i) in self.read_log for i in range(size)),'missing recovery input')
        from cache_chain_loop import verify as verify_chains
        from signer_inventory import import_stubs
        layout = (integer(s,s.regs.sp),self.seed_ptr,self.address_ptr,ids,inputs,begin,end,
                  buffer(0,8*self.n),integer(s,s.regs.lr))
        if layout not in self.chain_frames:
            self.chain_frames[layout] = verify_chains(self.e.image,self.n,import_stubs(self.e.image,self.e.path),
                                                       layout=layout,env=self.e)
        floor = self.chain_frames[layout]
        self.observe(floor)
        retire_frame(s,floor,layout[0])
        for j in range(8):
            s.memory.store(begin+4*j,c.BVV(15,32),endness='Iend_LE',inspect=False)
        wrbytes(s,buffer(0,8*self.n),c.Concat(*outs))
        take = min(8,self.chain_count-self.at)
        self.pending = [(k,self.ids[k],v,set()) for k,v in zip(ks[:take],outs)]
        self.at += take
        return_call(s)


def recovered_leaf(env,s):
    """Instantiate the checked chain calls and the observed WOTS_PK sponge."""
    from cache_wots_sign import address_bytes
    from wots_chains import padded
    sp,sig,pk,ad,ds,out,ret = layout = tuple(integer(s,x) for x in
        (s.regs.sp,s.regs.x0,s.regs.x2,s.regs.x3,s.regs.x4,s.regs.x8,s.regs.lr))
    count,n = 2*env.n+3,env.n
    agrees(s,s.regs.x5,count,'WOTS recovery digit count')
    agrees(s,c.UGE(s.regs.x1,n*count),True,'short WOTS recovery signature')
    native,seed = load(s,ad,28),load(s,pk,n)
    typ = native.get_bytes(12,4).reversed
    agrees(s,typ,0,'WOTS recovery address type')
    if layout not in env.wots_recovery_layouts:
        driver = Recovery(env,env.zero,layout)
        driver.run()
        env.wots_recovery_layouts[layout] = (driver.bottom,driver.seed,driver.tree,driver.layer,driver.kp,
                                            driver.end[:count],driver.single,driver.root)
    bottom,seed_var,tree,layer,kp,endpoints,permutations,root = env.wots_recovery_layouts[layout]
    subst = {seed_var.hash():seed,tree.hash():native.get_bytes(0,8).reversed,
             layer.hash():native.get_bytes(8,4).reversed,kp.hash():native.get_bytes(16,4).reversed}
    for i,slot in enumerate(endpoints):
        value = load(s,sig+n*i,n)
        digit = load(s,ds+4*i,4).reversed
        agrees(s,c.ULE(digit,15),True,'WOTS recovery digit out of bounds')
        for step in range(15):
            address = address_bytes(native,typ,c.BVV(i,32),step)
            next_value = env.packed_lanes.apply(padded(c.Concat(seed,address,value))).get_bytes(0,n)
            value = c.If(c.ULE(digit,step),next_value,value)
        subst[slot.hash()] = value
    for before,after in permutations:
        data = c.replace_dict(before,subst.copy())
        require(not (data.variables & before.variables),'uninstantiated WOTS recovery sponge input')
        subst[after.hash()] = env.packed_lanes.apply(data)
    leaf = c.replace_dict(root,subst.copy())
    retire_frame(s,bottom,sp)
    wrbytes(s,out,leaf)
    return_call(s)
    return leaf
