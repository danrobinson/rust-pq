"""Replay the four interleaved loops of the cached eight-state Apple Keccak-f."""
from functools import lru_cache, reduce
from operator import xor
import re
from pathlib import Path
from capstone import Cs,CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN
from capstone.arm64_const import ARM64_OP_IMM,ARM64_SFT_ROR
from image import require


class Words:
    """XOR terms form a parity set. Rotations and BIC are exact bitwise operations."""
    def __init__(self):
        self.nodes = {}

    def atom(self,*key):
        return frozenset([self.nodes.setdefault(key,len(self.nodes))])

    def xor(self,*args):
        out = frozenset()
        for a in args:
            out ^= a
        return out

    def rol(self,a,bits):
        return self.atom('rol',a,bits%64) if bits%64 else a

    def bic(self,a,b):
        return self.atom('bic',a,b)

    def constant(self,k):
        return self.atom('constant',k)

    def schedule(self):
        initial = [[self.atom('input',lane,i) for i in range(25)] for lane in range(8)]
        return initial,[rounds(self,lane) for lane in initial]


@lru_cache(maxsize=1)
def tables():
    spec = (Path(__file__).resolve().parents[2]/'lean/Spec/Shake256.lean').read_text()
    def entries(name):
        array = spec.split('def '+name+' : Array ',1)[1].split('#[',1)[1].split(']',1)[0]
        return tuple(int(v,0) for v in array.split(','))
    rot,constants = entries('rotations'),entries('rc')
    require(len(rot)==25 and len(constants)==24,'incorrect Keccak geometry')
    return rot,constants


def rounds(ops,lane):
    rot,constants = tables()
    a = list(lane)
    for constant in constants:
        parity = [ops.xor(*a[x::5]) for x in range(5)]
        b = []
        for i in range(25):
            x,y = i%5,i//5
            src = (x+3*y)%5+5*x
            b.append(ops.rol(ops.xor(a[src],parity[(src+4)%5],ops.rol(parity[(src+1)%5],1)),rot[src]))
        for i in range(25):
            row = i//5*5
            terms = [b[i],ops.bic(b[row+(i+2)%5],b[row+(i+1)%5])]
            if i==0:
                terms.append(ops.constant(constant))
            a[i] = ops.xor(*terms)
    return a


class BitVectors:
    @staticmethod
    def xor(*args):
        return reduce(xor,args)

    @staticmethod
    def rol(a,bits):
        import claripy as c
        return c.RotateLeft(a,bits)

    @staticmethod
    def bic(a,b):
        return a & ~b

    @staticmethod
    def constant(k):
        return k


class ConcreteWords(BitVectors):
    @staticmethod
    def rol(a,bits):
        return ((a<<bits) & ((1<<64)-1)) | (a>>(64-bits))


def permute_lane(state):
    import claripy as c
    require(state.size()==1600,'wrong Keccak input size')
    if state.concrete:
        data = state.concrete_value.to_bytes(200,'big')
        words = [int.from_bytes(data[i:i+8],'little') for i in range(0,200,8)]
        return c.BVV(b''.join(w.to_bytes(8,'little') for w in rounds(ConcreteWords,words)))
    words = [state.get_bytes(8*i,8).reversed for i in range(25)]
    return c.Concat(*(word.reversed for word in rounds(BitVectors,words)))


class LaneBindings:
    """Let-bind the certified circuit at each actual lane input until public return."""
    def __init__(self,image,entry):
        require(verify(image)==entry,'packed permutation certificate belongs to another entry')
        self.image,self.entry = image,entry
        self.frames = {}
        self.inputs = {}
        self.definitions = {}

    def frame(self,stack,state):
        layout = stack,state
        if layout not in self.frames:
            floor = stack
            def observe(at):
                nonlocal floor
                floor = min(floor,at)
            require(verify(self.image,stack=stack,state=state,observe_sp=observe)==self.entry,
                    'incorrect relocated packed permutation entry')
            self.frames[layout] = floor
        return self.frames[layout]

    def apply(self,source):
        import claripy as c
        key = source.hash()
        if key not in self.inputs:
            lane = c.BVS('linked_Keccak_f',1600)
            self.inputs[key] = lane
            name, = lane.variables
            self.definitions[name] = (lane,source)
        return self.inputs[key]

    def public_return(self,state,additional_names=()):
        import claripy as c
        names = self.definitions.keys()
        # The dataflow check quantifies over the bound values. Its path domain
        # must admit their simultaneous substitution by the exact Keccak terms.
        bound = set(names).union(additional_names)
        dependent,independent = [],[]
        for clause in state.solver.constraints:
            (dependent if bound.intersection(clause.variables) else independent).append(clause)
        require(state.solver.satisfiable(),'empty public return domain')
        if dependent:
            # Native equality/lookup branches can retain a tautology involving
            # a hash. Prove it for every value of every bound result jointly.
            domain = c.Solver()
            domain.add(independent)
            require(not domain.satisfiable(extra_constraints=[~c.And(*dependent)]),
                    'public return constrained a bound hash result')
        @lru_cache(maxsize=16)
        def definition(name):
            _,source = self.definitions[name]
            return permute_lane(expand(source))
        def expand(expr):
            refs = expr.variables & names
            if not refs:
                return expr
            subst = {self.definitions[name][0].hash():definition(name) for name in refs}
            value = c.replace_dict(expr,subst)
            require(not (value.variables & names),'unexpanded packed permutation in public signature')
            return value
        def check(actual,expected,required):
            refs = expected.variables & names
            require(refs or not required,'public FORS block lacks a verified permutation result')
            if (actual.variables & names) or refs:
                # Normalize the byte projections before instantiation, while the
                # 24-round subterms are still shared let variables.
                lhs,rhs = c.simplify(actual),c.simplify(expected)
                # Equal expressions stay equal under simultaneous substitution of
                # the certified circuits. A full WOTS layer has up to 1005 rounds.
                # A rejoined eager lookup may express the same bytes with a
                # different order of cases.  The domain check above admits
                # every simultaneous substitution for the bound results.
                if lhs is rhs or not state.solver.satisfiable(extra_constraints=[lhs!=rhs]):
                    return
                lhs,rhs = expand(lhs),expand(rhs)
                require(lhs is rhs,'different instantiated Keccak expressions at public return')
        return check


def verify(image,*,stack=0x70000000,state=0x71000000,observe_sp=None):
    pc,words = image.function(b'4sha37permute')
    decoder = Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    ins = {i.address:i for i in decoder.disasm(image.read(b'__text',pc,4*len(words)),pc)}
    require(len(ins)==len(words),'incomplete packed permutation decode')
    # The lifter below models full X registers and two independent SIMD
    # doublewords. Reject narrower operations before interpreting aliases.
    for i in ins.values():
        if re.search(r'\bw\d+',i.op_str):
            require(i.mnemonic=='mov' and i.operands[1].type==ARM64_OP_IMM and
                    0<=i.operands[1].imm<2**32,'unsupported packed Keccak W-register operation')
        for form in re.findall(r'\bv\d+\.(\d+[bhsd])',i.op_str):
            expected = '2d' if i.mnemonic in ('xar','rax1','ld1r') else '16b'
            require(form==expected,'incorrect packed Keccak SIMD width')
        if i.mnemonic in ('ldp','stp','ldr','str','ldur'):
            require(re.fullmatch(r'[qdx]\d+(?:, [qdx]\d+)?, \[(?:sp|x\d+)(?:, #-?(?:0x[0-9a-f]+|\d+))?\]',i.op_str)
                    is not None,'incorrect packed Keccak memory operand')
        elif i.mnemonic!='ld1r':
            require(not i.writeback,'unsupported packed Keccak writeback')
    algebra = Words()
    initial,expected = algebra.schedule()
    sp = stack
    require(0<=state and state+1600<=2**64 and state%8==0 and stack%16==0,'invalid packed permutation layout')
    mem = {state+64*i+8*j:initial[j][i] for i in range(25) for j in range(8)}
    r = {'x'+str(i):algebra.atom('x',i) for i in range(31)}
    r.update({'x0':state,'sp':sp})
    v = {i:(algebra.atom('q',i,0),algebra.atom('q',i,1)) for i in range(32)}
    abi = {k:r[k] for k in ['sp',*(f'x{i}' for i in range(18,31))]}
    saved = {i:v[i][0] for i in range(8,16)}
    const,extent,_ = image.sections[b'__const']
    def reg(name):
        name = {"fp":"x29","lr":"x30"}.get(name,name)
        return 'x'+name[1:] if name.startswith('w') else name
    def read(address):
        if const<=address and address+8<=const+extent:
            return algebra.atom('constant',int.from_bytes(image.read(b'__const',address,8),'little'))
        require(address in mem and (state<=address<state+1600 or r['sp']<=address<sp),'invalid Keccak load')
        return mem[address]
    def write(address,value):
        require(address%8==0 and (state<=address<state+1600 or r['sp']<=address<sp),'invalid Keccak store')
        mem[address] = value
    at = pc
    flag = None
    for _ in range(25000):
        i = ins[at]
        op,args = i.mnemonic,i.operands
        at += 4
        def name(arg):
            return reg(i.reg_name(arg.reg))
        def vec(arg):
            return int(name(arg)[1:])
        if op=='ret':
            require(i.op_str=='' and all(r[k]==x for k,x in abi.items()) and all(v[k][0]==x for k,x in saved.items()),
                    'packed permutation clobbered its ABI')
            require(all(mem[state+64*i+8*j]==expected[j][i] for i in range(25) for j in range(8)),
                    'packed permutation output differs from 24 Keccak rounds')
            return pc
        if op=='b.ne':
            require(flag is not None,'undefined packed permutation branch')
            if flag:
                at = args[0].imm
            continue
        if op=='adrp':
            r[name(args[0])] = args[1].imm
        elif op in ('add','sub','subs'):
            require(args[2].type==ARM64_OP_IMM and not args[2].shift.value,'unsupported Keccak address operation')
            x = r[name(args[1])]+(1 if op=='add' else -1)*args[2].imm
            require(isinstance(x,int) and 0<=x<2**64,'packed permutation address wrap')
            r[name(args[0])] = x
            if name(args[0])=='sp':
                require(x<=sp and x%16==0 and (state+1600<=x or sp<=state),
                        'packed permutation frame overlaps its lanes')
                if observe_sp is not None:
                    observe_sp(x)
            if op=='subs':
                flag = x!=0
        elif op in ('ldr','ldur','str','stp','ldp','ld1r'):
            replicate = op=='ld1r'
            count = 2 if op in ('stp','ldp') else 1
            m = args[count].mem
            require(not m.index,'unexpected packed permutation memory index')
            base = reg(i.reg_name(m.base))
            ptr = r[base]+m.disp
            for dest in args[:count]:
                key = name(dest)
                if replicate:
                    v[vec(dest)] = (read(ptr),)*2
                elif key[0]=='q':
                    if op.startswith('ld'):
                        v[vec(dest)] = read(ptr),read(ptr+8)
                    else:
                        for h,val in enumerate(v[vec(dest)]):
                            write(ptr+h*8,val)
                elif op.startswith('ld'):
                    if key[0]=='d':
                        v[vec(dest)] = read(ptr),algebra.atom('constant',0)
                    else:
                        r[key] = read(ptr)
                else:
                    write(ptr,v[vec(dest)][0] if key[0]=='d' else r[key])
                ptr += 16 if key[0]=='q' else 8
            if i.writeback:
                require(replicate and int.from_bytes(i.bytes,'little')&0xfffffc00==0x4ddfcc00,'incorrect Keccak post-index')
                r[base] += 8
        elif op=='mov':
            if name(args[0]).startswith('v'):
                v[vec(args[0])] = v[vec(args[1])]
            else:
                r[name(args[0])] = args[1].imm if args[1].type==ARM64_OP_IMM else r[name(args[1])]
        else:
            vector = name(args[0]).startswith('v')
            def operand(j,lane):
                val = v[vec(args[j])][lane] if vector else r[name(args[j])]
                if args[j].shift.type:
                    require(args[j].shift.type==ARM64_SFT_ROR,'unexpected packed Keccak shift')
                    val = algebra.rol(val,-args[j].shift.value)
                return val
            def result(h):
                a = operand(1,h)
                if op=='ror':
                    return algebra.rol(a,-args[2].imm)
                b = operand(2,h)
                if op=='bic':
                    return algebra.bic(a,b)
                if op=='eor':
                    return algebra.xor(a,b)
                if op=='rax1':
                    return algebra.xor(a,algebra.rol(b,1))
                if op=='xar':
                    return algebra.rol(algebra.xor(a,b),-args[3].imm)
                t = operand(3,h)
                if op=='eor3':
                    return algebra.xor(a,b,t)
                require(op=='bcax','unexpected packed Keccak instruction '+op)
                return algebra.xor(a,algebra.bic(b,t))
            if vector:
                v[vec(args[0])] = result(0),result(1)
            else:
                r[name(args[0])] = result(0)
    raise ValueError('packed permutation did not return')
