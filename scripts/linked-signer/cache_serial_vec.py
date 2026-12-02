"""Replay the successful byte-Vec reserve contract with disjoint storage at each growth."""
from wots_chains import agrees,integer,load,put,require,return_call,unsigned,wrbytes


class ByteVec:
    def __init__(self,base,ptr=1,cap=0):
        self.base,self.ptr,self.cap,self.growths = base,ptr,cap,0

    def reserve(self,s,width):
        header,length,extra,elem,align = [integer(s,getattr(s.regs,f'x{j}')) for j in range(5)]
        require((extra,elem,align)==(width,1,1) and length<=self.cap<length+extra,'invalid byte Vec growth')
        for j,v in enumerate((self.cap,self.ptr,length)):
            agrees(s,unsigned(s,header+8*j),v,'byte Vec reserve descriptor')
        prefix = [load(s,self.ptr+j,min(32,length-j)) for j in range(0,length,32)]
        self.cap = max(8,2*self.cap,length+extra)
        require(self.cap<=65536,'overlapping modeled Vec allocations')
        self.ptr = self.base+self.growths*65536
        self.growths += 1
        for j,v in enumerate(prefix):
            wrbytes(s,self.ptr+32*j,v)
        put(s,header,self.cap,8)
        put(s,header+8,self.ptr,8)
        return_call(s)
