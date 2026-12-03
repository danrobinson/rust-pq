"""Bind the cached signer's segmented PRF_msg to the HMAC prefix and outer digest."""
from driver import CONTEXT,KEY,MESSAGE,RANDOM,RESULT,equal,load,require
from segmented import Segmented,execute


class Randomizer(Segmented):
    def start(self,s):
        super().start(s)
        for j,value in enumerate((KEY+self.n,RANDOM,CONTEXT,self.ctxlen,MESSAGE,self.msglen)):
            setattr(s.regs,f'x{j}',value)

    def extra_access(self,s,kind,ptr,length):
        return RESULT<=ptr and ptr+length<=RESULT+self.n

    def call(self,s,name):
        if name=='copy':
            require(not s.globals.get('copied'),'duplicate HMAC context copy')
            s.globals['copied'] = True
        if name=='continued':
            require(s.globals.get('copied'),'missing HMAC context copy')
        super().call(s,name)

    def finish(self,s):
        require(s.globals['calls']==('continued',),'missing HMAC inner hash')
        equal(s,load(s,RESULT,self.n),self.r,'returned truncated HMAC')
        self.check_abi(s)
        self.final_paths += 1


def verify(env,path,row,params,memcpy):
    driver = Randomizer(row,params)
    bits = driver.sha.bits
    pc,words = env.image.function(f'10randomizerKj{env.n:x}_EB6_'.encode(),b'3slh7message')
    continued = env.image.function(f'9continuedKj{bits*2:x}_NtB2_6Sha{bits*8}EB6_'.encode(),b'3slh7message')[0]
    execute(path,env.image,pc,words,{continued:'continued',memcpy:'copy'},driver)
    require(driver.final_paths==1,'missing cached segmented HMAC return')


class LiveRandomizer:
    """Replay the segmented PRF with the public caller's key, slices and return address."""

    def __init__(self,env,s,prf,rnd,ctx,ctx_len,msg,msg_len):
        from segmented import Compression,hmac_states
        n = env.n
        self.env,self.prf,self.rnd,self.ctx,self.msg = env,prf,rnd,ctx,msg
        self.cn,self.mn = ctx_len,msg_len
        self.sha = Compression(n,None)
        self.ipad,self.inner,self.result = hmac_states(self.sha,load(s,prf,n),n)
        self.random = load(s,rnd,n)
        # Snapshot potential context bytes for the specification. Only live offsets contribute.
        self.context = s.memory.load(ctx,255,endness='Iend_BE',inspect=False)
        self.pc,self.words = env.image.function(f'10randomizerKj{n:x}_EB6_'.encode(),b'3slh7message')
        self.end = self.pc+4*len(self.words)
        bits = self.sha.bits
        self.continued = env.fun(f'9continuedKj{bits*2:x}_NtB2_6Sha{bits*8}EB6_'.encode(),b'3slh7message')[0]
        self.copy, = [at for at,sym in env.stubs.items() if sym=='memcpy']

    def replay(self,s):
        project = self.env.project
        sites = range(self.pc,self.end,4)
        require(not any(project.is_hooked(at) for at in sites),'unexpected existing hook in segmented PRF')
        try:
            self.sha.hooks(project,self.env.path,self.pc,self.words)
            return self._run(s)
        finally:
            for at in sites:
                if project.is_hooked(at):
                    project.unhook(at)

    def _run(self,s):
        from wots_chains import agrees,angr,c,integer,return_call,wrbytes
        env,n = self.env,self.env.n
        require(s.addr==self.pc,'wrong public segmented PRF')
        stack,resume,out = [integer(s,v) for v in (s.regs.sp,s.regs.lr,s.regs.x8)]
        saved = {name:getattr(s.regs,name) for name in
                 (*(f'x{i}' for i in range(18,31)),*(f'd{i}' for i in range(8,16)))}
        copied = continued = False
        def access(st,event):
            at = integer(st,getattr(st.inspect,event+'_address'))
            size = getattr(st.inspect,event+'_length')
            if size is None:
                size = getattr(st.inspect,event+'_expr').size()//8
            size = integer(st,size)
            ranges = [(integer(st,st.regs.sp),stack),(out,out+n)]
            if event=='mem_read':
                base,length = env.const
                ranges += [(self.prf,self.prf+n),(self.rnd,self.rnd+n),(base,base+length)]
            require(any(lo<=at and at+size<=hi for lo,hi in ranges),'segmented PRF escaped live storage')
        guards = [(ev,s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda t,e=ev:access(t,e)))
                  for ev in ('mem_read','mem_write')]
        for _ in range(1500):
            if s.addr==resume:
                require(copied and continued,'public segmented PRF missed its inner hash')
                agrees(s,load(s,out,n),self.result,'public segmented PRF returned a different HMAC')
                agrees(s,s.regs.sp,stack,'segmented PRF return SP')
                for name,val in saved.items():
                    agrees(s,getattr(s.regs,name),val,'segmented PRF return '+name)
                for ev,bp in guards:
                    s.inspect.remove_breakpoint(ev,bp=bp)
                return s
            if s.addr==self.copy:
                require(not copied,'duplicate public HMAC context copy')
                at = integer(s,s.regs.x0)
                agrees(s,s.regs.x1,self.ctx,'public HMAC context source')
                agrees(s,s.regs.x2,self.cn,'public HMAC context length')
                require(integer(s,s.regs.sp)<=at and at+255<=stack,'HMAC context scratch extent')
                for i in range(255):
                    wrbytes(s,at+i,c.If(c.ULT(i,self.cn),self.context.get_byte(i),load(s,at+i,1)))
                copied = True
                return_call(s,at)
            elif s.addr==self.continued:
                require(copied and not continued,'public HMAC continued hash out of order')
                block = self.sha.bits*2
                agrees(s,load(s,s.regs.x1,block//2),self.ipad,'public HMAC inner key state')
                for i,arg in ((2,block),(4,self.cn+n+2),(5,self.msg),(6,self.mn)):
                    agrees(s,getattr(s.regs,f'x{i}'),arg,'public HMAC continued hash arguments')
                at = integer(s,s.regs.x3)
                agrees(s,load(s,at,n),self.random,'public HMAC optional randomness')
                agrees(s,load(s,at+n,2),self.cn[15:0],'public HMAC pure-mode prefix')
                mismatches = [c.And(c.ULT(i,self.cn),load(s,at+n+2+i,1)!=self.context.get_byte(i))
                              for i in range(255)]
                agrees(s,c.Or(*mismatches),False,'public HMAC context contents')
                scratch = integer(s,s.regs.x0)
                require(integer(s,s.regs.sp)<=scratch and scratch+block//2<=stack,
                        'public HMAC inner digest escaped its frame')
                wrbytes(s,scratch,self.inner)
                continued = True
                return_call(s)
            else:
                require(self.pc<=s.addr<self.end,'unexpected callee in segmented PRF')
                nx = env.project.factory.successors(s)
                require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'ambiguous segmented PRF')
                s = nx.flat_successors[0]
        raise ValueError('public segmented PRF did not return')
