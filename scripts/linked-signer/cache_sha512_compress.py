"""Check the spill-heavy linked SHA-512 compressor on any valid whole-block slice."""
from cache_tail_live import trace_reads,check_backedge
from segmented import Compression
from sha256_seed import vector
from wots_batch import READBUF
from wots_chains import KEY,STACK,RETURN,agrees,angr,blob,c,integer,load,require,wrbytes


def verify(env,path):
    pc,words = env.image.function(b'4sha26sha51211compress512',b'sha512')
    head = pc+116*4
    state = KEY+0x340000
    ptr = blob('input_pointer',8)
    blocks = c.BVS('whole_block_count',56).zero_extend(8)
    initial = [blob('input_chaining_word',8) for _ in range(8)]
    block = blob('current_block',128)
    sha = Compression(32,None)
    after = sha.block(initial,block)
    sha.hooks(env.project,path,pc,words)
    s = env.blank(pc)
    s.regs.x0,s.regs.x1,s.regs.x2 = state,ptr,blocks
    wrbytes(s,state,c.Concat(*(w.reversed for w in initial)))
    saved = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    simd = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    const,size = env.const
    def guard(st,ev):
        p = getattr(st.inspect,ev+'_address')
        n = getattr(st.inspect,ev+'_length')
        if n is None:
            n = getattr(st.inspect,ev+'_expr').size()//8
        if not isinstance(p,int) and p.symbolic:
            require(ev=='mem_read','SHA-512 wrote into its input slice')
            delta = integer(st,p-ptr)
            require(0<=delta and delta+n<=128,'SHA-512 read outside current block')
            st.memory.store(READBUF,block.get_bytes(delta,n),endness='Iend_BE',inspect=False)
            st.inspect.mem_read_address = READBUF
            return
        at = integer(st,p)
        ranges = [(state,state+64),(integer(st,st.regs.sp),STACK)]
        if ev=='mem_read':
            ranges.append((const,const+size))
        require(any(a<=at and at+n<=b for a,b in ranges),'SHA-512 escaped its state or frame')
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:guard(st,e))
    def walk(origin):
        todo,ends = [(origin,0)],[]
        while todo:
            st,i = todo.pop()
            if i and st.addr in (head,RETURN):
                st.globals['trace_tail'] = False
                ends.append(st)
                continue
            require(i<1200 and pc<=st.addr<pc+4*len(words),'unexpected SHA-512 loop exit')
            nx = env.project.factory.successors(st,extra_stop_points={head})
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved SHA-512 control')
            todo.extend((kid,i+1) for kid in nx.flat_successors)
        return ends
    def returned(t,want):
        agrees(t,load(t,state,64),c.Concat(*(w.reversed for w in want)),'SHA-512 writeback')
        agrees(t,t.regs.sp,STACK,'SHA-512 returned stack')
        for j,v in enumerate(saved,18):
            agrees(t,getattr(t.regs,f'x{j}'),v,'SHA-512 returned register')
        for j,v in enumerate(simd,8):
            agrees(t,getattr(t.regs,f'q{j}')[63:0],v,'SHA-512 returned SIMD register')
    def covers(ends):
        return c.Or(*(c.And(*t.solver.constraints) for t in ends))
    entry = walk(s)
    require(not c.Solver().satisfiable(extra_constraints=[~covers(entry)]),'incomplete SHA-512 entry')
    empty, = [t for t in entry if t.addr==RETURN]
    body, = [t for t in entry if t.addr==head]
    agrees(empty,blocks,0,'nonempty SHA-512 bypass')
    returned(empty,initial)
    agrees(body,blocks!=0,True,'SHA-512 loop entered with zero blocks')
    template = body.copy()
    incoming = trace_reads(body)
    ends = walk(body)
    require(not c.Solver().satisfiable(extra_constraints=[blocks!=0,~covers(ends)]),'restricted SHA-512 round')
    final, = [t for t in ends if t.addr==RETURN]
    again, = [t for t in ends if t.addr==head]
    agrees(final,blocks,1,'SHA-512 stopped before its last block')
    returned(final,after)
    agrees(again,c.UGT(blocks,1),True,'SHA-512 repeated last block')
    agrees(again,again.regs.x1,ptr+128,'SHA-512 next input')
    for r,j in ((2,0),(1,2),(3,4),(0,6)):
        agrees(again,getattr(again.regs,f'q{r}'),vector(after[j:j+2]),'SHA-512 recurrent chaining state')
    replace = {ptr.hash():ptr+128,blocks.args[-1].hash():(blocks-1)[55:0]}
    replace.update({v.hash():w for v,w in zip(initial,after)})
    check_backedge(again,template,incoming,set(),replace)
