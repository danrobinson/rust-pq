"""Use the linked MGF, continued SHA, and padding proofs on the cached release image."""
import struct
from cache_sha2_randomizer import verify as check_randomizer
from cache_sha512_compress import verify as check_sha512
from continued import Continuation
from mgf import Mask
from segmented import execute
from driver import CONTEXT,KEY,MESSAGE,RANDOM
from pure_sign import symbol
from sha2_hash_helpers import Helpers
from sha_from import Padding,check_case,make_project
from sha2 import verify as compressor
from wots_chains import require



class CachedHelpers(Helpers):
    def start(self,s):
        super().start(s)
        if self.kind=='seg_digest':
            for j,value in enumerate((self.param,RANDOM,KEY+2*self.n,KEY+3*self.n,
                                      CONTEXT,self.ctxlen,MESSAGE,self.msglen)):
                setattr(s.regs,f'x{j}',value)


def verify(env,path,row,memcpy,drop,reserve,padding=False):
    image,n = env.image,env.n
    bits = 256 if n==16 else 512
    base,size,_ = image.sections[b'__const']
    pos = image.read(b'__const',base,size).find(struct.pack('<QQIIIII',*row))
    require(pos>=0,'FIPS parameter row missing from executable')
    params = base+pos
    check_randomizer(env,path,row,params,memcpy)
    sha = image.function(f'6sha{bits}11sha{bits}_from'.encode(),b'6slhdsa')[0]
    continued = image.function(f'9continuedKj{bits//4:x}_NtB2_6Sha{bits}EB6_'.encode(),b'3slh7message')[0]
    mgf = image.function(f'4hash11mgf1_sha{bits}'.encode(),b'6slhdsa')[0]
    hooks = {continued:'continued',mgf:'mgf',sha:'sha_from',memcpy:'copy',drop:'free',reserve:'reserve',
             symbol(image,b'___rustc',b'___rust_alloc'):'new',
             symbol(image,b'___rustc',b'___rust_no_alloc_shim_is_unstable_v2'):'alloc_shim'}
    for kind,stem,paths in [('prf',f'4hash7prf_msgKj{n:x}_EB4_',3),('hmsg',f'4hash5h_msgKj{n:x}_EB4_',52),
                            ('seg_digest',f'3slh7message6digestKj{n:x}_EB6_',1)]:
        driver = CachedHelpers(row,params,kind)
        pc,words = image.function(stem.encode(),b'6slhdsa')
        execute(path,image,pc,words,hooks,driver)
        require(driver.final_paths==paths,'incomplete cached '+kind+' paths: '+str(driver.final_paths))
    if padding:
        if bits==512:
            check_sha512(env,path)
        else:
            compressor(image,path,bits)
        driver = Padding(path,image,bits,(row,params))
        project,pc,regions,hooks = make_project(path,image,bits,driver)
        for r in range(bits//4):
            check_case(project,pc,regions,hooks,driver,r)
        pc,words = image.function(f'9continuedKj{bits//4:x}_NtB2_6Sha{bits}EB6_'.encode(),
                                  b'6slhdsa3slh7message')
        for q in range((305 if bits==256 else 353)//(bits//4)+1):
            for partial in (False,True):
                if q or partial:
                    driver = Continuation(row,params,bits,q,partial)
                    execute(path,image,pc,words,{sha:'finish',memcpy:'copy'},driver)
                    require(driver.final_paths==1,'missing cached SHA continuation')
    driver = Mask(row,params)
    pc,words = image.function(f'4hash11mgf1_sha{bits}'.encode(),b'6slhdsa')
    execute(path,image,pc,words,{sha:'sha_from',memcpy:'copy',drop:'free',reserve:'reserve'},driver)
    require(driver.final_paths==(8 if len(driver.outputs)==2 else 2),'incomplete cached MGF allocation paths')
