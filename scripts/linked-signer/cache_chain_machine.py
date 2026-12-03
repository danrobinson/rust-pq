"""Scalar AArch64 instructions around the eight-lane cached WOTS permutation loop."""
import claripy as c
from capstone.arm64_const import ARM64_OP_IMM,ARM64_SFT_LSL
from image import require


def bits(x,width=64):
    return x if hasattr(x,'op') else c.BVV(x,width)


def number(x):
    require(x.concrete,'symbolic address in cached chain loop')
    return x.concrete_value


class Machine:
    """Track little-endian four-byte cells and reads of the incoming cut state."""
    def __init__(self,code,entry,regions):
        self.code,self.pc,self.regions = code,entry,regions
        self.cells = {}
        self.defined,self.inputs = set(),set()
        self.eq,self.lo = None,None
        self.operands = None

    def fork(self):
        m = Machine(self.code,self.pc,self.regions)
        m.cells = self.cells.copy()
        m.defined = self.defined.copy()
        m.inputs = self.inputs.copy()
        m.eq,m.lo,m.operands = self.eq,self.lo,self.operands
        return m

    def put(self,k,v):
        self.cells[k] = v
        self.defined.add(k)

    def get(self,k):
        if k not in self.defined:
            self.inputs.add(k)
        require(k in self.cells,f'uninitialized cached chain location {k}')
        return self.cells[k]

    def register(self,name):
        return {'lr':'x30','fp':'x29'}.get(name,'x'+name[1:] if name.startswith('w') else name)

    def reg(self,name):
        if name in ('wzr','xzr'):
            return bits(0,32 if name=='wzr' else 64)
        v = self.get(self.register(name))
        return v[31:0] if name.startswith('w') else v

    def setreg(self,name,v):
        self.put(self.register(name),v.zero_extend(32) if v.size()==32 else v)

    def extent(self,at,size,write):
        lo,hi,_ = self.regions[0]
        if lo<=at<hi:
            require(number(self.reg('sp'))<=at,'cached chain access below active frame')
        require(at%4==0 and size%4==0 and any(lo<=at and at+size<=hi and (not write or mutable)
                for lo,hi,mutable in self.regions),'cached chain memory extent')

    def load(self,at,size):
        self.extent(at,size,False)
        parts = [self.get(at+i) for i in range(size-4,-1,-4)]
        return parts[0] if len(parts)==1 else c.Concat(*parts)

    def store(self,at,value):
        self.extent(at,value.size()//8,True)
        for k,v in enumerate(reversed(value.chop(32))):
            self.put(at+4*k,v)

    def step(self):
        i = self.code[self.pc]
        self.pc += 4
        op,args = i.mnemonic,i.operands
        def name(a):
            return i.reg_name(a.reg)
        def reg(a):
            return self.reg(name(a))
        def put(a,v):
            self.setreg(name(a),v)
        if op in ('ldr','str','ldp','stp'):
            count = 2 if op.endswith('p') else 1
            m = args[count].mem
            base = i.reg_name(m.base)
            require(not m.index,'unexpected chain memory index')
            ptr = number(self.reg(base))+m.disp
            if i.writeback:
                if i.op_str.endswith('!'):
                    self.setreg(base,bits(ptr))
                else:
                    require(len(args)==count+2 and args[-1].type==ARM64_OP_IMM,'unknown chain post-index')
                    updated = ptr+args[-1].imm
            for dest in args[:count]:
                n = name(dest)
                require(n.startswith(('x','w')) or n in ('fp','lr'),'unsupported chain load/store width')
                size = 4 if n.startswith('w') else 8
                if op.startswith('ld'):
                    if n not in ('xzr','wzr'):
                        put(dest,self.load(ptr,size))
                    else:
                        self.extent(ptr,size,False)
                else:
                    self.store(ptr,self.reg(n))
                ptr += size
            if i.writeback and not i.op_str.endswith('!'):
                self.setreg(base,bits(updated))
        elif op in ('add','sub','subs'):
            require(args[2].type==ARM64_OP_IMM and not args[2].shift.value,'unexpected chain arithmetic')
            v = reg(args[1])
            put(args[0],v+(args[2].imm if op=='add' else -args[2].imm))
            require(op!='subs','unhandled chain arithmetic flags')
        elif op=='mov':
            v = bits(args[1].imm,32 if name(args[0]).startswith('w') else 64) if args[1].type==ARM64_OP_IMM else reg(args[1])
            put(args[0],v)
        elif op=='rev':
            require(name(args[0]).startswith('w'),'unexpected chain revision width')
            put(args[0],reg(args[1]).reversed)
        elif op=='orr':
            require(args[2].shift.type==ARM64_SFT_LSL and args[2].shift.value==32,'incorrect packed chain counter shift')
            put(args[0],reg(args[1])|(reg(args[2])<<32))
        elif op in ('cmp','ccmp'):
            x,y = reg(args[0]),reg(args[1])
            self.operands = x,y
            if op=='cmp':
                self.eq,self.lo = x==y,c.ULT(x,y)
            else:
                require(i.op_str.endswith(', #0, eq') and self.eq is not None,'unexpected conditional chain compare')
                self.eq,self.lo = c.And(self.eq,x==y),None
        elif op=='b':
            self.pc = args[0].imm
        else:
            raise ValueError('unchecked chain instruction '+op)

    def run_to(self,stop):
        for _ in range(512):
            if stop(self.code[self.pc]):
                return
            self.step()
        raise ValueError('chain straight-line cut not reached')

    def normal_return(self,label):
        for j in range(18):
            self.setreg(f'x{j}',c.BVS(label,64))
        self.setreg('x30',bits(self.pc+4))
        self.eq,self.lo,self.operands = None,None,None
        self.pc += 4
