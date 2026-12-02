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
