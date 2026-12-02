"""Verify the cached eight-lane SHAKE WOTS recovery driver in the release executable."""
from wots_batch import Batch, DIGITS, SIG
from wots_chains import ADDRESS, SEED, STACK, agrees, c, integer, load, require, return_call, wrbytes


class Recovery(Batch):
    lanes = 8

    def __init__(self,env,bzero):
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
        self.initialize_state()

    def handle(self,s,name):
        if name=='initial_absorb':
            self.materialize(s)
            self.started = True
            del self.calls[self.first_absorb]
            return
        if name!='eight':
            return super().handle(s,name)
        self.flush()
        require(self.order_seen and self.at<self.chain_count,'unexpected WOTS recovery batch')
        x = [getattr(s.regs,f'x{j}') for j in range(8)]
        def buffer(j,size):
            p = integer(s,x[j])
            require(integer(s,s.regs.sp)<=p and p+size<=STACK,'invalid packed recovery buffer')
            return p
        offset = 4 if self.n==16 else 3
        if self.n==16:
            agrees(s,c.Concat(x[1].reversed,x[2].reversed),self.seed,'packed recovery seed')
        else:
            agrees(s,x[1],SEED,'recovery public seed')
        agrees(s,x[offset-1],ADDRESS,'recovery address')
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
            for base,size in ((DIGITS,4),(SIG,self.n)):
                require(all((base,k,i) in self.read_log for i in range(size)),'missing recovery input')
        wrbytes(s,buffer(0,8*self.n),c.Concat(*outs))
        take = min(8,self.chain_count-self.at)
        self.pending = [(k,self.ids[k],v,set()) for k,v in zip(ks[:take],outs)]
        self.at += take
        return_call(s)
