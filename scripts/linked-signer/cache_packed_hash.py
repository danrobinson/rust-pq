"""Check packed short, pair and WOTS secret hashes through their actual header writer."""
import angr
import claripy as c
import arm_vector_ir
from driver import clobber_scratch, integer as unique, load_blocks, store_blocks, retire_frame
from image import require
from cell_drop import prove
from wots_chains import matrix,padded


def verify(project,image,imports,n,kind):
    stem = {'short':'5short','pair':'4pair','secrets':'7secrets','header':'6header'}[kind]
    def function(tag):
        pc,ws = image.function(f'4simd{tag}Kj{n:x}_EB8_'.encode(),b'5cache9shake_ops')
        return pc,pc+4*len(ws)
    body,header = function(stem),function('6header')
    permute,_ = image.function(b'4sha37permute')
    sp,pk,sk,addr,ids,left,right,out,ret = [0x70000000+i*0x10000 for i in range(9)]
    s = project.factory.blank_state(addr=body[0],add_options={
        angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS,angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY})
    s.regs.sp,s.regs.x30 = sp,ret
    seed,secret = c.BVS('public_seed',n*8),c.BVS('secret_seed',n*8)
    def store(at,v,end='Iend_BE'):
        s.memory.store(at,v,endness=end)
    store(pk,seed)
    store(sk,secret)
    def seed_args(data,at):
        return [v.reversed for v in data.chop(64)] if n==16 else [at]
    args = [out,*seed_args(seed,pk)]
    args += [*seed_args(secret,sk),addr,ids] if kind=='secrets' else [addr,2*n+32 if kind=='header' else left]
    if kind=='pair':
        args.append(right)
    for k,arg in enumerate(args):
        setattr(s.regs,f'x{k}',arg)
    inputs,outputs = [],[]
    for j in range(8):
        tree = c.BVS('tree',64)
        layer,typ,kp,w2,w3 = [c.BVS(key,32) for key in ('layer','type','keypair','word2','word3')]
        p = addr+32*j
        if kind!='secrets' or j==0:
            for offset,v in ((0,tree),(8,layer),(12,typ),(16,kp),(20,w2),(24,w3)):
                store(p+offset,v,'Iend_LE')
        if kind=='secrets':
            if j==0:
                common = layer,tree,kp
            layer,tree,kp = common
            ident = c.BVS('WOTS_chain_id',64)
            store(ids+j*8,ident,'Iend_LE')
            typ,w2,w3 = c.BVV(5,32),ident[31:0],c.BVV(0,32)
            parts = [secret]
        else:
            parts = ([c.BVV(0,n*8)] if kind=='header' else
                     [c.BVS('child',n*8) for _ in range(2 if kind=='pair' else 1)])
            for at,data in zip((left,right),parts):
                store(at+n*j,data)
        full = c.Concat(layer,c.BVV(0,32),tree,typ,kp,w2,w3)
        inputs.append(padded(c.Concat(seed,full,*parts)))
        outputs.append(c.BVS('independent_permuted_state',1600))
    return run(project,image,imports,n,kind,s,body,header,permute,inputs,outputs)


def run(project,image,imports,n,kind,s,body,header,permute,inputs,outputs,observe_sp=None,permutation_frame=None):
    """Run the packed hash and its header on the calling worker's actual inputs."""
    require(s.addr==body[0],'wrong packed hash entry')
    def pointer(reg):
        return unique(s,getattr(s.regs,f'x{reg}'))
    out = pointer(0)
    j = 3 if n==16 else 2
    if n!=16:
        pk = pointer(1)
    if kind=='secrets':
        if n!=16:
            sk = pointer(j)
        j += 2 if n==16 else 1
    addr = pointer(j)
    if kind=='secrets':
        ids = pointer(j+1)
    elif kind!='header':
        left = pointer(j+1)
        if kind=='pair':
            right = pointer(j+2)
    sp,ret = [unique(s,v) for v in (s.regs.sp,s.regs.x30)]
    domain = tuple(s.solver.constraints)
    def load(at,size):
        return load_blocks(s,at,size)
    def store(at,value):
        store_blocks(s,at,value)
    const,size,_ = image.sections[b'__const']
    def integer(value):
        if isinstance(value,int):
            return value
        require(value.concrete,'symbolic address in packed hash')
        return value.concrete_value
    def access(t,kind_access):
        if observe_sp is not None:
            observe_sp(integer(t.regs.sp))
        address = integer(getattr(t.inspect,kind_access+'_address'))
        size_read = getattr(t.inspect,kind_access+'_length')
        if size_read is None:
            size_read = getattr(t.inspect,kind_access+'_expr').size()//8
        ranges = [(integer(t.regs.sp),sp),(out,out+(1600 if kind=='header' else 8*n))]
        if kind_access=='mem_read':
            ranges.extend(((const,const+size),(addr,addr+(28 if kind=='secrets' else 256))))
            if n!=16:
                ranges.append((pk,pk+n))
            if kind=='secrets':
                ranges.append((ids,ids+64))
                if n!=16:
                    ranges.append((sk,sk+n))
            elif kind!='header':
                ranges.append((left,left+8*n))
                if kind=='pair':
                    ranges.append((right,right+8*n))
        require(any(lo<=address and address+size_read<=hi for lo,hi in ranges),'packed hash memory extent')
    guards = [(ev,s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda t,e=ev:access(t,e)))
              for ev in ('mem_read','mem_write')]
    regs = [(f'x{i}',getattr(s.regs,f'x{i}')) for i in range(18,31)]
    vec = [getattr(s.regs,f'q{i}')[63:0] for i in range(8,16)]
    called = False
    for _ in range(180):
        if observe_sp is not None:
            observe_sp(integer(s.regs.sp))
        if s.addr==ret:
            break
        if s.addr==permute:
            require(not called,'duplicate packed hash permutation')
            ptr = integer(s.regs.x0)
            if permutation_frame is not None:
                top = integer(s.regs.sp)
                bottom = permutation_frame(top,ptr)
                retire_frame(s,bottom,top)
                if observe_sp is not None:
                    observe_sp(bottom)
            prove(s,load(ptr,1600)==matrix(inputs),'incorrect packed Keccak input')
            store(ptr,matrix(outputs))
            called = True
        elif s.addr in imports:
            op = imports[s.addr]
            dst,src = integer(s.regs.x0),integer(s.regs.x1)
            length = src if op=='_bzero' else integer(s.regs.x2)
            require(0<length<=1600,'incorrect packed hash memory-call length')
            if op=='_bzero':
                data = c.BVV(0,8*length)
            else:
                require(op in ('_memcpy','_memset_pattern16'),'unexpected packed hash memory call')
                copied = length if op=='_memcpy' else 16
                require(src+copied<=dst or dst+length<=src,'overlapping packed hash memory call')
                data = load(src,copied)
                if op=='_memset_pattern16':
                    data = (data if length<=16 else c.Concat(*([data]*((length+15)//16)))).get_bytes(0,length)
            store(dst,data)
        else:
            require(any(lo<=s.addr<hi for lo,hi in (body,header)),'unexpected packed hash callee')
            nxt = project.factory.successors(s)
            require(len(nxt.flat_successors)==1 and not nxt.unconstrained_successors,'unresolved packed hash branch')
            s, = nxt.flat_successors
            continue
        resume = s.regs.x30
        clobber_scratch(s)
        if imports.get(s.addr)=='_memcpy':
            s.regs.x0 = dst
        s.regs.pc = resume
    require(called==(kind!='header') and s.addr==ret,'incomplete packed hash return')
    solver = c.Solver()
    solver.add(domain)
    require(not solver.satisfiable(extra_constraints=[~c.And(*s.solver.constraints)]),'restricted packed hash inputs')
    expected = matrix(inputs) if kind=='header' else c.Concat(*(v.get_bytes(0,n) for v in outputs))
    prove(s,c.And(load(out,expected.size()//8)==expected,s.regs.sp==sp,
                  *(getattr(s.regs,r)==v for r,v in regs),
                  *(getattr(s.regs,f'q{i}')[63:0]==v for i,v in enumerate(vec,8))),
          'incorrect packed hash output or ABI')
    for ev,bp in guards:
        s.inspect.remove_breakpoint(ev,bp=bp)
    return s
