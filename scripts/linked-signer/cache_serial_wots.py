"""Callee contracts used at native serial XMSS WOTS call sites."""
from wots_chains import agrees,blob,c,integer,load,put,require,return_call,wrbytes
from wots_digits_native import check_values


class Wots:
    def __init__(self,env,shake,volatile_digits):
        n = env.n
        self.n,self.shake,self.digits_ptr = n,shake,volatile_digits
        self.count = 2*n+3
        suffix = f'Kj{n:x}_EB4_'.encode()
        self.digits = (env.fun(b'4wots11wots_digits'+suffix,b'6slhdsa')[0] if shake else
                       env.fun(b'17wots_digits_stack'+f'Kj{n:x}_EB6_'.encode(),b'4wots3arm')[0] if n<32 else None)
        self.sign = (env.fun(b'4simd9wots_sign'+f'Kj{n:x}_EB8_'.encode(),b'5cache9shake_ops')[0] if shake else
                     env.fun((b'4wots3arm4sign' if n==32 else b'8arm_wide15wots_sign_fused')+
                             f'Kj{n:x}_EB6_'.encode(),b'6slhdsa')[0])
        self.ready = False

    def decode(self,s,message):
        n = self.n
        require(not self.ready,'duplicate serial WOTS digit table')
        data = [v[hi:hi-3].zero_extend(28) for v in message.chop(8) for hi in (7,3)]
        checksum = 30*n-sum(data)
        data += [c.LShR(checksum,8)&15,c.LShR(checksum,4)&15,checksum&15]
        if self.shake:
            p = self.digits_ptr
            agrees(s,load(s,s.regs.x0,n),message,'serial WOTS digit input')
            for j,v in enumerate((self.count,p,self.count)):
                put(s,s.regs.x8+8*j,v,8)
        else:
            p = integer(s,s.regs.x0)
            agrees(s,load(s,s.regs.x1,n),message,'serial WOTS digit input')
            data += [c.BVV(0,32)]*(67-len(data))
        for j,v in enumerate(data):
            put(s,p+4*j,v,4)
        self.ready = True
        return_call(s)

    def sign_message(self,s,message,sk,seed,address,dest,capacity,*,signature=None):
        x = [getattr(s.regs,f'x{j}') for j in range(9)]
        n,count = self.n,self.count
        if self.shake:
            require(self.ready,'missing serial SHAKE WOTS digits')
            for j,v in ((0,sk),(1,seed),(3,self.digits_ptr),(4,count)):
                agrees(s,x[j],v,'serial SHAKE WOTS argument')
            ad = x[2]
        elif n==32:
            agrees(s,load(s,x[0],n),message,'serial WOTS message')
            agrees(s,x[1],sk,'serial WOTS secret')
            agrees(s,x[2],seed,'serial WOTS seed context')
            ad = x[3]
        else:
            require(self.ready,'missing serial SHA-2 WOTS digits')
            for j,v in ((0,seed+64),(1,sk),(4,count),(5,dest),(6,count*n)):
                agrees(s,x[j],v,'serial SHA-2 WOTS argument')
            ad = x[2]
        if self.digits is not None:
            check_values(s,message,n,integer(s,x[3]),count if self.shake else 67)
        agrees(s,load(s,ad,28),address,'serial WOTS key address')
        if self.shake or n==32:
            for j,v in enumerate((capacity,dest,n*count)):
                put(s,x[8]+8*j,v,8)
        if signature is None:
            signature = blob('wots_signature',count*n)
        require(signature.size()==8*count*n,'incomplete signed WOTS allocation')
        for j in range(count):
            wrbytes(s,dest+j*n,signature.get_bytes(j*n,n))
        self.ready = False
        return_call(s)
        return signature
