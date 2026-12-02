"""Check linked SHA-2 and SHAKE worker tickets from fetch-add through cell publication."""
import gc

from cache_worker_group import PackedGroup
from capstone import Cs,CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN
from cache_tail_live import trace_reads,check_backedge
from wots_batch import READBUF
from wots_chains import KEY,STACK,RETURN,angr,agrees,blob,c,integer,load,put,require,return_call,wrbytes


def check_arm(env,publication,handoff,xmss,geometry=None,shake=False,active=0,group_small=False,first=0):
    small = geometry is not None and not shake
    family = "9shake_ops" if shake else "8sha2_ops"
    n = env.n
    name, = [name for name,_ in env.image.symbols if name.startswith(b'__RNCINv') and
             f'5cache{family}13sign_parallelKj{n:x}_'.encode() in name]
    pc,words = env.image.function(name,b'')
    decode = Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    code = list(decode.disasm(b''.join(w.to_bytes(4,'little') for w in words),pc))
    rmw = [i for i in code if i.mnemonic=='ldadd']
    require(len(rmw)==2,'missing initial or recurrent relaxed worker fetch-add')
    node = (b'4xmss9xmss_node' if xmss else b'4fors9fors_node')+f'Kj{n:x}_EB4_'.encode()
    producer = env.fun(f'4simd9xmss_nodeKj{n:x}_EB8_'.encode(),b'5cache9shake_ops')[0] if shake else env.fun(node,b'6slhdsa')[0]
    init, = [a for name,a in env.image.symbols if name.startswith(b'__RINvM') and
             f'8OnceLockAhj{n:x}_E10initialize'.encode() in name and b'10try_insert' in name]
    base = KEY+0x480000
    require(handoff.image is env.image and handoff.worker==pc and handoff.fetch==rmw[0].address,
            'ticket replay does not match the published worker')
    closure = handoff.closure
    captures = [base+0x1000*(j+1) for j in range(11 if shake else 10)]
    captures[:3] = [handoff.counter,handoff.jobs.address,handoff.layers.address]
    captures[5] = handoff.xmss_cells.address
    captures[10 if shake else 7] = handoff.fors_cells.address
    if shake:
        counter,jobs,layers,sk,seed,xslots,params,indices,adrs,stride,fslots = captures
    else:
        counter,jobs,layers,sk,seed,xslots,adrs,fslots,stride,params = captures
    ticket,layer,slot = [blob(name,8) for name in ('ticket','layer','slot')]
    length = handoff.jobs.length
    next_ticket = blob('next_ticket',8)
    height,index,leaf = [blob(name,4) for name in ('height','node_index','leaf')]
    if small:
        a,k = geometry
        cutoff = min(a,8)
        tree = blob('tree_number',4)
        digit = blob('selected_fors_leaf',4)
        slot = tree.zero_extend(32)*(a+1)
    group = PackedGroup(env,geometry,active,group_small,c.BVV(first,64)) if active else None
    cells = handoff.xmss_cells if xmss else handoff.fors_cells
    cell_base,count = cells.data,cells.length
    layer_base,layer_count = handoff.layers.data,handoff.layers.length
    row_base = handoff.jobs.data
    cell = cell_base+slot*(n+8)
    addr,value = blob('tree_address_with_padding',32),blob('node_result',n)
    s = env.blank(pc)
    s.regs.x0 = closure
    if group:
        s.add_constraints(count==group.k*(group.a+1))
    elif small:
        s.add_constraints(count==k*(a+1))
    s.add_constraints(c.ULT(height,32),c.ULT(layer,layer_count),c.ULT(slot,count))
    for j,v in enumerate(captures):
        put(s,closure+8*j,v,8)
    for vec,p,count in ((jobs,row_base,length),(layers,layer_base,layer_count),(xslots if xmss else fslots,cell_base,count)):
        put(s,vec+8,p,8)
        put(s,vec+16,count,8)
    # A live result vector has a nonwrapping aligned allocation, disjoint
    # from the loaded image. The actual worker frame is known at loop entry.
    stride_bytes = n+8
    end = cell_base + count*stride_bytes
    s.add_constraints(cell_base != 0,cell_base % 8 == 0,c.ULE(count,((1<<64)-1)//stride_bytes),
                      c.UGE(end,cell_base))
    reserved = [(start,start+size) for start,size,_ in env.image.sections.values() if size]
    reserved += [(address,address+8) for address in publication.method_slots]
    queue_end = row_base+24*length
    s.add_constraints(row_base!=0,row_base%8==0,c.ULE(length,((1<<63)-1)//24),c.UGE(queue_end,row_base),
                      c.Or(c.ULE(end,row_base),c.ULE(queue_end,cell_base)))
    reserved += [(closure,closure+8*len(captures)),(counter,counter+8)]
    reserved += [(address,address+24) for address in (jobs,layers,xslots,fslots)]
    for lo,hi in reserved:
        s.add_constraints(c.Or(c.ULE(end,lo),c.UGE(cell_base,hi)))
    if group:
        group.start(s,indices)
        put(s,stride,group.a+1,8)
    if small:
        put(s,params+28,a,4)
        put(s,stride,a+1,8)
        s.add_constraints(c.ULT(tree,k),c.ULT(digit,1<<a))
    wrbytes(s,adrs,addr)
    stack_saved = [getattr(s.regs,f'x{j}') for j in range(18,31)]
    vector_saved = [getattr(s.regs,f'q{j}')[63:0] for j in range(8,16)]
    row = c.Concat(c.BVV(0 if xmss else 1,32).reversed,height.reversed,
                   layer.reversed if xmss else c.Concat(index.reversed,blob('row_padding',4)),slot.reversed)
    if small:
        row = c.Concat(c.BVV(2,32).reversed,tree.reversed,digit.reversed,c.BVV(cutoff,32).reversed,blob('padding',8))
    if group:
        row = group.row
    layer_row = c.Concat(addr,leaf.reversed,blob('layer_padding',4))
    def access(t,ev):
        p = getattr(t.inspect,ev+'_address')
        k = getattr(t.inspect,ev+'_length')
        if k is None:
            k = getattr(t.inspect,ev+'_expr').size()//8
        if not isinstance(p,int) and p.symbolic:
            require(ev=='mem_read','worker mutated indexed shared state outside publication')
            for ptr,off,data in ((row_base,24*ticket,row),(layer_base,40*layer,layer_row)):
                if ptr.variables<=p.variables:
                    delta = integer(t,p-ptr-off)
                    require(0<=delta and delta+k<=data.size()//8,'worker indexed outside row')
                    t.memory.store(READBUF,data.get_bytes(delta,k),endness='Iend_BE',inspect=False)
                    t.inspect.mem_read_address = READBUF
                    return
            raise ValueError('unmodeled indexed worker access')
        at = integer(t,p)
        ranges = [(integer(t,t.regs.sp),STACK)]
        if ev=='mem_read':
            ranges += [(closure,closure+8*len(captures)),(jobs+8,jobs+24),(layers+8,layers+24),(adrs,adrs+32),(stride,stride+8),(params+28,params+32)]
            if group:
                ranges.append((indices+8,indices+24))
            vs = xslots if xmss else fslots
            ranges += [(vs+8,vs+24)]
        require(any(a<=at and at+k<=b for a,b in ranges),'worker accessed unrelated storage')
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda t,e=ev:access(t,e))
    # The memory model supplies the old value of each relaxed atomic fetch-add.
    for ins in rmw:
        word = words[(ins.address-pc)//4]
        require(word&0xffe0fc00==0xf8200000 and (word>>16)&31==8 and word&31==8,'wrong ticket RMW')
        def fetch(t,w=word,first=ins.address==rmw[0].address):
            agrees(t,getattr(t.regs,f'x{(w>>5)&31}'),counter,'wrong shared ticket counter')
            agrees(t,t.regs.x8,1,'ticket increment')
            t.regs.x8 = ticket if first else next_ticket
        env.project.hook(ins.address,fetch,length=4)
    def destination(ordinal):
        return cell_base+group.location(ordinal)*(n+8) if group else cell+ordinal*(n+8)
    # Start with fresh cells and retain every release from this ticket.
    for ins in code:
        if ins.mnemonic not in ('ldapr','ldapur'):
            continue
        w = words[(ins.address-pc)//4]
        if ins.mnemonic=='ldapr':
            require(w&0xfffffc00==0xf8bfc000,'unexpected LDAPR encoding')
            disp = 0
        else:
            require(w&0xffe00c00==0xd9400000,'unexpected LDAPUR encoding')
            disp = ((w>>12&511)^256)-256
        def acquire(t,w=w,disp=disp):
            col = t.globals['events'].count('publish')
            agrees(t,getattr(t.regs,f'x{(w>>5)&31}')+disp,destination(col)+(0 if n==24 else n),'wrong Once flag address')
            require(t.globals['events'] and t.globals['events'][-1] in ('node','batch','publish'),'acquire before producer')
            t.globals['events'] += ('acquire',)
            flag_word = c.BVV(3,64)
            at = destination(col)
            flag_addr = at+(0 if n==24 else n)
            for _,updates,_,_ in t.globals['publications']:
                for _,_,address,_,written in updates:
                    flag_word = c.If(flag_addr==address,written,flag_word)
            agrees(t,flag_word,3,'worker selected a previously published cell')
            t.globals['acquired_cell'] = (at,flag_word)
            setattr(t.regs,f'x{w&31}',c.simplify(flag_word))
        env.project.hook(ins.address,acquire,length=4)
    s.globals['events'] = ()
    s.globals['publications'] = ()
    head = next(i.address for i in code if i.address>rmw[1].address and i.mnemonic=='ldr' and i.op_str.endswith(', #8]'))
    require(head==handoff.row_head,'worker recurrence starts at another row descriptor load')
    prf = env.fun(f'4hash11thash_shortKj{n:x}_EB4_'.encode(),b'6slhdsa')[0]
    values = [blob('digest',n) for _ in range(cutoff+1)] if small else [value]
    def walk(origin,stops):
        todo,ends = [(origin,0)],[]
        while todo:
            t,i = todo.pop()
            if i and t.addr in stops:
                t.globals['trace_tail'] = False
                ends.append(t)
                continue
            require(i<2200,'unbounded ticket path')
            col = t.globals['events'].count('publish')
            if group and t.addr in (group.secrets,group.level):
                group.produce(t,col,params,sk,seed,addr)
                t.globals['events'] += ('batch',)
                todo.append((t,i+1))
            elif t.addr==producer:
                agrees(t,t.regs.x0,sk,'worker secret seed')
                if small:
                    require(1<=col<=cutoff,'wrong FORS node count')
                    h = col-1
                    expected_index = (tree << (a-h))+(c.LShR(digit,h)^1)
                    agrees(t,t.regs.x2,h,'small tree height')
                else:
                    expected_index = (c.LShR(leaf,height)^1) if xmss else index
                    agrees(t,t.regs.x2,height.zero_extend(32),'worker node height')
                agrees(t,t.regs.x1,expected_index.zero_extend(32),'worker node index')
                agrees(t,t.regs.x3,seed,'worker public seed context')
                agrees(t,load(t,t.regs.x4,32),addr,'worker tree address')
                out = integer(t,t.regs.x8)
                require(integer(t,t.regs.sp)<=out<=STACK-n,'node result outside worker frame')
                wrbytes(t,out,values[col])
                t.globals['events'] += ('node',)
                return_call(t)
                todo.append((t,i+1))
            elif small and t.addr==prf:
                require(not t.globals['events'],'wrong FORS secret call order')
                agrees(t,t.regs.x0,seed,'FORS PRF seed context')
                agrees(t,t.regs.x2,sk,'FORS PRF secret seed')
                agrees(t,t.regs.x3,n,'FORS PRF input length')
                address = c.Concat(addr.get_bytes(0,12),c.BVV(6,32).reversed,addr.get_bytes(16,4),
                                   c.BVV(0,32),((tree<<a)+digit).reversed)
                agrees(t,load(t,t.regs.x1,28),address,'FORS secret address')
                out = integer(t,t.regs.x8)
                require(integer(t,t.regs.sp)<=out<=STACK-n,'secret result outside frame')
                wrbytes(t,out,values[0])
                t.globals['events'] += ('node',)
                return_call(t)
                todo.append((t,i+1))
            elif t.addr==init:
                p = integer(t,t.regs.x1)
                require(integer(t,t.regs.sp)<=p<=STACK-1-n,'option outside worker frame')
                expected = group.value(col) if group else values[col]
                acquired,old_flag = t.globals['acquired_cell']
                agrees(t,acquired,destination(col),'initializer cell changed since acquire')
                effects = publication.apply(env,t,acquired,p,expected,old_flag)
                t.globals['publications'] += (effects,)
                t.globals['events'] += ('publish',)
                return_call(t)
                todo.append((t,i+1))
            else:
                require(pc<=t.addr<pc+4*len(words),'unexpected worker call')
                nx = env.project.factory.successors(t,extra_stop_points=stops)
                require(nx.flat_successors and not nx.unconstrained_successors,'unresolved worker branch')
                todo.extend((kid,i+1) for kid in nx.flat_successors)
        return ends
    ins = tuple(s.solver.constraints)
    entry = walk(s,{head,RETURN})
    require(len(entry)==2,'incomplete ticket entry')
    require(not c.Solver().satisfiable(extra_constraints=[*ins,~c.Or(*(c.And(*t.solver.constraints) for t in entry))]),'restricted ticket domain')
    exhausted, = [t for t in entry if t.addr==RETURN]
    body, = [t for t in entry if t.addr==head]
    agrees(exhausted,c.UGE(ticket,length),True,'valid ticket skipped')
    agrees(body,c.ULT(ticket,length),True,'invalid ticket accepted')
    agrees(exhausted,exhausted.regs.sp,STACK,'worker return frame')
    for j,v in enumerate(stack_saved,18):
        agrees(exhausted,getattr(exhausted.regs,f'x{j}'),v,'worker return register')
    for j,v in enumerate(vector_saved,8):
        agrees(exhausted,getattr(exhausted.regs,f'q{j}')[63:0],v,'worker return SIMD')
    floor = integer(body,body.regs.sp)-publication.stack_size
    body.add_constraints(c.Or(c.ULE(end,floor),c.UGE(cell_base,STACK)))
    require(body.solver.satisfiable(),'empty worker call domain')
    template = body.copy()
    live = trace_reads(body)
    ends = walk(body,{head,RETURN})
    require(len(ends)==2,'incomplete worker recurrence')
    require(not c.Solver().satisfiable(extra_constraints=[*template.solver.constraints,
            ~c.Or(*(c.And(*t.solver.constraints) for t in ends))]),'restricted worker job inputs')
    for t in ends:
        expected = group.events() if group else ('node','acquire','publish')*len(values)
        require(t.globals['events']==expected,'incomplete worker job')
        agrees(t,c.ULT(next_ticket,length),t.addr==head,'wrong recurrent ticket check')
        require(len(t.globals['publications'])==expected.count('publish'),'missing initializer return')
        for ordinal,(at,updates,digest,writes) in enumerate(t.globals['publications']):
            expected_digest = group.value(ordinal) if group else values[ordinal]
            agrees(t,at,destination(ordinal),'returned worker cell')
            require(len(updates)==2,'wrong number of worker flag updates')
            for update,(opcode,old,new) in zip(updates,((0xc8ea7e69,3,1),(0xf8e88268,1,0)),strict=True):
                site,word,address,observed,written = update
                require(word==opcode and env.image.read(b'__text',site,4)==word.to_bytes(4,'little'),
                        'worker flag instruction')
                agrees(t,address,destination(ordinal)+(0 if n==24 else n),'worker flag update address')
                agrees(t,observed,old,'worker flag read half')
                agrees(t,written,new,'worker flag write half')
            agrees(t,digest,expected_digest,'returned worker digest')
            require(tuple(site for site,_,_ in writes)==publication.sites,'worker callback instruction order')
            covered = set()
            for _,addr,data in writes:
                offset = integer(t,addr-at-(8 if n==24 else 0))
                width = data.size()//8
                lanes = set(range(offset,offset+width))
                require(0<=offset and offset+width<=n and not covered & lanes,'worker store footprint')
                agrees(t,data,expected_digest.get_bytes(offset,width),'worker stored digest bytes')
                covered.update(lanes)
            require(len(covered)==n,'incomplete worker digest publication')
        if t.addr==RETURN:
            agrees(t,t.regs.sp,STACK,'worker exit after last job')
            for j,v in enumerate(stack_saved,18):
                agrees(t,getattr(t.regs,f'x{j}'),v,'worker final register')
            for j,v in enumerate(vector_saved,8):
                agrees(t,getattr(t.regs,f'q{j}')[63:0],v,'worker final SIMD')
    recurrent, = [t for t in ends if t.addr==head]
    return template,recurrent,live,{ticket.hash():next_ticket}


def verify(environment,publication,handoff,geometries,shake=False):
    cases = [(True,None,True)] if shake else [(False,), (True,)]
    for a,k in geometries:
        if shake:
            for first in range(0,k,8):
                for small in ([True,False] if a>7 else [True]):
                    cases.append((False,(a,k),True,min(8,k-first),small,first))
        else:
            cases.append((False,(a,k)))

    # A later arm may read additional incoming bytes. Keep its small byte
    # set and replay earlier arms only if their check missed any such byte.
    live = set()
    checked = []
    def check(case):
        entry,recurrent,reads,replace = check_arm(environment(),publication,handoff,*case)
        live.update(reads)
        check_backedge(recurrent,entry,live,set(),replace)

    for case in cases:
        check(case)
        checked.append(live.copy())
        gc.collect()
    for case,covered in zip(cases,checked):
        if covered != live:
            expected = live.copy()
            check(case)
            require(live==expected,'worker replay found additional live bytes')
            gc.collect()
