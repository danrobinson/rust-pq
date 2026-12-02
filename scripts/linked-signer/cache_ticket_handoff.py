"""Follow a warm one-helper publication from the signer's counter reset to both worker entries."""
from dataclasses import dataclass
from functools import partial

from capstone import Cs, CS_ARCH_ARM64, CS_MODE_LITTLE_ENDIAN
from cache_callback_join import check_scrub_loop,joined_return,next_instruction,retire
from cache_joined_fors import publish_cell
from cache_sha2_node import replay as replay_node
from sha2_tree_hash import replay_tweak
from cache_tail_live import check_backedge,trace_reads
from cache_worker_group import PackedGroup
from reject import branch
from wots_batch import READBUF
from wots_chains import KEY, STACK, agrees, angr, blob, c, clobber_scratch, integer, put, require, unsigned


@dataclass(frozen=True)
class CapturedVector:
    address: int
    data: object
    length: object


@dataclass(frozen=True)
class TicketHandoff:
    image: object
    worker: int
    fetch: int
    closure: int
    counter: int
    jobs: CapturedVector
    layers: CapturedVector
    xmss_cells: CapturedVector
    fors_cells: CapturedVector
    row_head: int


def preserved(t):
    names = ('sp',*(f'x{i}' for i in range(18,31)),*(f'd{i}' for i in range(8,16)))
    return {name:getattr(t.regs,name) for name in names}


def verify(env, family, dispatch, worker, trampoline, pool):
    image = env.image
    start,words = image.function(family+f'16sign_from_digestKj{env.n:x}_EB6_'.encode(),b'6slhdsa')
    call, = [start+4*i for i,w in enumerate(words) if w>>26==37 and branch(start+4*i,w)==dispatch]
    decoder = Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    block = list(decoder.disasm(image.read(b'__text',call-160,160),call-160))
    arg = block[-2]
    require(arg.mnemonic=='add' and arg.op_str.startswith('x2, sp, #'),'missing closure argument')
    closure = STACK+arg.operands[2].imm
    counter = closure-8
    def resets(ins):
        if ins.mnemonic not in ('str','stp') or 'xzr, [sp' not in ins.op_str:
            return False
        return STACK+ins.operands[-1].mem.disp+(8 if ins.mnemonic=='stp' else 0)==counter
    reset, = [ins.address for ins in block if resets(ins)]
    load, = [ins for ins,cmp in zip(block,block[1:]) if ins.mnemonic=='ldr' and
             ins.op_str.startswith('x8, [sp, #') and cmp.mnemonic=='cmp' and cmp.op_str=='x8, #1']
    length_at = STACK+load.operands[1].mem.disp
    install, = [ins for ins in block if ins.mnemonic=='add' and ins.op_str.endswith(f', sp, #{counter-STACK-24:#x}')]
    entry = install.address
    require(entry<=reset and entry<=load.address,'cell vector installed after ticket setup')
    s = env.blank(entry)
    count = unsigned(s,length_at)
    rows = unsigned(s,length_at-8)
    for at in range(entry,call+4,4):
        require(s.addr==at,'signer bypassed counter preparation')
        s = next_instruction(env,s)
    require(s.addr==dispatch,'wrong signing dispatch')
    agrees(s,s.regs.x2,closure,'signer closure at pool entry')
    agrees(s,unsigned(s,closure),counter,'captured reset location')
    agrees(s,unsigned(s,counter),0,'ticket counter at dispatch entry')
    agrees(s,unsigned(s,closure+8)+16,length_at,'captured queue length address')
    return follow_claimed(env,s,family,dispatch,worker,trampoline,pool,closure,counter,length_at,count,rows)


def follow_claimed(env,s,family,dispatch,worker,trampoline,pool,closure,counter,length_at,count,rows,sorted_rows=None,publication=None,readback=None):
    """Use the caller's live state for publication, callback entry and the first job lookup."""
    image = env.image
    decoder = Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    frame = integer(s,s.regs.sp)
    signer_regs = preserved(s)
    signer_resume = integer(s,signer_regs['x30'])
    require(s.addr==dispatch,'ticket handoff started outside dispatch')
    loop,_ = image.function(b'4pool11worker_loop',b'6slhdsa')
    runner,_ = image.function(b'4pool14run_worker_job',b'6slhdsa')
    layers,xmss_cells,fors_cells = [integer(s,unsigned(s,closure+8*i))
                                    for i in (2,5,10 if family==b'9shake_ops' else 7)]
    require(fors_cells==counter-24,'captured another FORS descriptor')
    descriptors = sorted((layers,xmss_cells,fors_cells,length_at-16))
    require(all(frame<=a and a+24<=b for a,b in zip(descriptors,[*descriptors[1:],counter])),
            'overlapping caller vector descriptors')
    for addr in descriptors:
        unsigned(s,addr+8)
        unsigned(s,addr+16)
    # The collector returns a live allocation of 24-byte rows.
    s.add_constraints(c.ULE(count,(2**63-1)//24),rows!=0,rows%8==0,c.UGE(rows+24*count,rows))
    spawned,slot_count = blob('spawned_helpers',8),blob('pool_slots',8)
    s.add_constraints(c.UGE(s.regs.x0,2),c.UGE(spawned,1),c.ULE(spawned,slot_count),
                      c.Or(s.regs.x0==2,spawned==1))
    require(s.solver.satisfiable(),'unreachable one-helper dispatch')
    slots,arc = KEY+0x680000,KEY+0x681000
    s.globals['pool_storage'] = ((slots,slots+8),(arc,arc+132),(pool-16,pool+136),
                                 (STACK-2*65536,STACK+65536))
    for addr,value,width in ((pool+128,0,8),(pool-16,0,8),(pool-8,spawned,8),(pool+16,slot_count,8),
                             (pool+8,slots,8),(slots,arc,8),(pool+120,0,1),(arc+128,0,4)):
        put(s,addr,value,width)
    # The caller and helper have private stacks. After preparation only the
    # named shared locations can receive writes on this prefix.
    s.globals['stack_top'] = frame
    s.globals['in_dispatch'] = True
    shared = {(pool+120,1),(pool+24,8),(pool+32,8),(pool+40,1),(pool+80,8),(pool+121,1),(arc+128,4)}
    def write(st):
        at = integer(st,st.inspect.mem_write_address)
        length = st.inspect.mem_write_length
        size = st.inspect.mem_write_expr.size()//8 if length is None else integer(st,length)
        if st.globals['in_dispatch'] and (at,size) in shared:
            return
        if any(base<=at and at+size<=base+length for base,length in st.globals.get('xmss_temporaries',())):
            return
        require(integer(st,st.regs.sp)<=at and at+size<=st.globals['stack_top'],
                'handoff wrote outside the active stack or pool record')
    handoff_guard = s.inspect.b('mem_write',when=angr.BP_BEFORE,action=write)
    installed = False
    for _ in range(85):
        at = s.addr
        if at==worker:
            break
        require(dispatch<=at<dispatch+4*102,'unexpected one-helper dispatcher edge')
        w = int.from_bytes(image.read(b'__text',at,4),'little')
        if w==0xf8bfc108:
            addr = integer(s,s.regs.x8)
            require(addr in (pool+128,pool-16),'wrong Once acquire')
            s.regs.x8 = unsigned(s,addr)
        elif w==0x08e97d4b:
            agrees(s,s.regs.x10,pool+120,'busy claim location')
            agrees(s,s.regs.w9,unsigned(s,pool+120,1).zero_extend(24),'busy expected')
            agrees(s,s.regs.w11,1,'busy desired')
            put(s,pool+120,s.regs.w11[7:0],1)
        elif w==0xb8eb818c:
            agrees(s,s.regs.x12,arc+128,'published slot address')
            agrees(s,s.regs.w11,2,'published pending state')
            require(not installed,'duplicate pending notification')
            installed = True
            old = unsigned(s,arc+128,4)
            put(s,arc+128,s.regs.w11,4)
            s.regs.w12 = old
            agrees(s,unsigned(s,pool+24),trampoline,'published helper target')
            agrees(s,unsigned(s,pool+32),closure,'published helper closure')
            agrees(s,unsigned(s,pool+80),2,'published one-helper remaining word')
        else:
            s = next_instruction(env,s)
            continue
        s.regs.pc = at+4
    require(installed and s.addr==worker,'caller did not enter worker after one publication')
    worker_end = image.starts[image.starts.index(worker)+1]
    if sorted_rows is not None:
        body = decoder.disasm(image.read(b'__text',worker,worker_end-worker),worker)
        worker_ops = {op.address:op for op in body}
        first,back = [pc for pc,op in worker_ops.items() if op.mnemonic=='ldadd']
    def bounds(t,fetch,old,known=False):
        # The Arm execution chooses the old value. Both branches must
        # use this register and the original signer's job count.
        t.globals['fetch_old'] = old
        t.memory.store(counter,old+t.regs.x8,endness='Iend_LE',inspect=False)
        t.regs.x8,t.regs.pc = old,fetch+4
        load_word = int.from_bytes(image.read(b'__text',fetch+4,4),'little')
        require(load_word&0xfffffc1f==0xf9400809,'unexpected worker job count load')
        agrees(t,getattr(t.regs,f'x{(load_word>>5)&31}')+16,length_at,'worker job count address')
        t = next_instruction(env,t)
        agrees(t,t.regs.x9,count,'worker job count')
        t = next_instruction(env,t)
        cond, = decoder.disasm(image.read(b'__text',fetch+12,4),fetch+12)
        require(t.addr==cond.address and cond.mnemonic=='b.hs','wrong ticket bounds branch')
        succ = env.project.factory.successors(t,num_inst=1)
        target = cond.operands[0].imm
        expected = {target,fetch+16}
        if known:
            expected = {target if integer(t,old)>=integer(t,count) else fetch+16}
        require(not succ.unconstrained_successors and {u.addr for u in succ.flat_successors}==expected,
                'missing ticket branch')
        paths = c.Or(*(c.And(*u.solver.constraints) for u in succ.flat_successors))
        require(not t.solver.satisfiable(extra_constraints=[~paths]),'restricted ticket bounds inputs')
        for u in succ.flat_successors:
            agrees(u,c.UGE(old,count),u.addr==target,'ticket compared with another queue')
        valid = next((u for u in succ.flat_successors if u.addr==fetch+16),None)
        done = next((u for u in succ.flat_successors if u.addr==target),None)
        return valid,done

    tag_site = None
    def first_fetch(t,on_return,before_fetch=None):
        nonlocal tag_site
        t.globals['in_dispatch'] = False
        agrees(t,t.regs.x0,closure,'worker receiver')
        saved = preserved(t)
        resume = integer(t,saved['x30'])
        def check_return(done):
            for _ in range(24):
                if done.addr==resume:
                    for name,value in saved.items():
                        agrees(done,getattr(done.regs,name),value,'exhausted callback return '+name)
                    on_return(done)
                    return
                require(worker<=done.addr<worker_end,
                        'exhausted callback missed its owner')
                done = next_instruction(env,done)
            raise ValueError('exhausted callback did not return')

        def after_job(head,site,backedges,st):
            st.globals['trace_tail'] = False
            agrees(st,unsigned(st,counter),st.globals['job_ticket']+1,
                   'completed job changed the next solo helper ticket')
            next_ticket = blob('recurrent_observed_ticket',8)
            require(worker_ops[back].op_str.startswith('x8, x8,'),
                    'unexpected recurrent counter registers')
            live,done = bounds(st,back,next_ticket)
            check_return(done)
            require(live.addr==head,'recurrent lookup changed its queue entry')
            for _ in range(12):
                if live.addr==site:
                    agrees(live,live.regs.x8,rows+24*next_ticket,'recurrent packed row address')
                    backedges.append((live,next_ticket))
                    return
                live = next_instruction(env,live)
            raise ValueError('missing recurrent tag load')

        for _ in range(24):
            w = int.from_bytes(image.read(b'__text',t.addr,4),'little')
            if w&0xffe0fc00==0xf8200000:
                require((w>>16)&31==8 and w&31==8,'unexpected ticket registers')
                agrees(t,getattr(t.regs,f'x{(w>>5)&31}'),counter,'worker uses another counter')
                agrees(t,t.regs.x8,1,'first ticket increment')
                agrees(t,unsigned(t,counter),0,'counter changed on setup path')
                fetch = t.addr
                if before_fetch is not None:
                    before_fetch(t)
                    valid,done = bounds(t,fetch,unsigned(t,counter),known=True)
                    require(done is not None and valid is None,'caller found work after helper retirement')
                    check_return(done)
                    return fetch,None
                old = blob('observed_ticket',8)
                valid,done = bounds(t,fetch,old)
                check_return(done)
                head = None
                for _ in range(32):
                    site = valid.addr
                    op = int.from_bytes(image.read(b'__text',site,4),'little')
                    if op&0xfffffc1f==0xf9400409:  # LDR X9,[Xn,#8]
                        base = getattr(valid.regs,f'x{(op>>5)&31}')
                        agrees(valid,base+8,length_at-8,'worker row descriptor')
                        head = site
                    if op==0xb9400109:  # LDR W9,[X8]
                        require(head is not None,'worker skipped row pointer load')
                        require(tag_site in (None,site),'callback entries reached different tag loads')
                        tag_site = site
                        agrees(valid,valid.regs.x8,rows+24*old,'worker selected another packed row')
                        if sorted_rows is not None:
                            require(fetch==first,'unexpected first ticket site')
                            template = valid.copy()
                            reads = trace_reads(valid,valid.globals['stack_top'])
                            backedges = []
                            check_selected_job(env,valid,decoder,old,rows,sorted_rows,closure,family,back,worker_ops,
                                               publication,partial(after_job,head,site,backedges))
                            # Every predecessor must preserve the inputs of every possible next arm.
                            for recurrent,ticket in backedges:
                                check_backedge(recurrent,template,reads,set(),{old.hash():ticket})
                        return fetch,head
                    require(worker<=site<worker+256,'left worker before reading job tag')
                    valid = next_instruction(env,valid)
                raise ValueError('missing worker row tag')
            require(worker<=t.addr<worker+96,'left worker before first fetch')
            t = next_instruction(env,t)
        raise ValueError('missing first ticket')
    # Run the pool loop on the thread's supplied pool and Arc. This is the
    # path whose first acquire reads the pending word from the slot exchange.
    def enter_helper(caller):
        helper = caller.copy()
        clobber_scratch(helper)
        for reg in range(18,31):
            setattr(helper.regs,f'x{reg}',blob(f'helper_x{reg}',8))
        for reg in range(8,16):
            setattr(helper.regs,f'q{reg}',blob(f'helper_q{reg}',16))
        helper.regs.pc = loop
        helper.regs.x0,helper.regs.x1 = pool,arc
        helper.regs.sp = STACK-0x10000
        helper.globals['stack_top'] = STACK-0x10000
        helper.globals['in_dispatch'] = False
        polled = False
        for _ in range(48):
            at = helper.addr
            if at==worker:
                break
            if at==loop+22*4:
                require(image.read(b'__text',at,4)==(0x99480288).to_bytes(4,'little'),'wrong helper slot acquire')
                agrees(helper,helper.regs.x20+128,arc+128,'helper polled another slot')
                helper.regs.w8 = unsigned(helper,arc+128,4)
                agrees(helper,helper.regs.w8,2,'helper missed published slot')
                helper.regs.pc = at+4
                polled = True
            else:
                require(loop<=at<=loop+78*4 or runner<=at<runner+12 or at==trampoline,
                        'unexpected helper callback path')
                if at==runner:
                    agrees(helper,helper.regs.x0,trampoline,'helper loaded another callback')
                    agrees(helper,helper.regs.x1,closure,'helper loaded another receiver')
                helper = next_instruction(env,helper)
        require(polled,'helper reached callback without acquiring its slot')
        require(helper.addr==worker,'helper missed signing worker')
        return helper
    helper = enter_helper(s)
    def vector(addr):
        data,length = unsigned(s,addr+8),unsigned(s,addr+16)
        agrees(helper,unsigned(helper,addr+8),data,'helper vector base differs from caller')
        agrees(helper,unsigned(helper,addr+16),length,'helper vector length differs from caller')
        return CapturedVector(addr,data,length)
    jobs = vector(length_at-16)
    agrees(s,jobs.data,rows,'compacted queue base changed during dispatch')
    agrees(s,jobs.length,count,'compacted queue length changed during dispatch')
    borrows = [vector(a) for a in (layers,xmss_cells,fors_cells)]
    scrub = check_scrub_loop(env)
    releases = []
    def helper_return(done):
        release,_ = retire(env,done,loop,pool,arc,scrub)
        agrees(done,release.value,0,'completed signing helper result')
        releases.append(release)
    fetch,head = first_fetch(helper,helper_return)
    require(releases and all((r.site,r.address)==(releases[0].site,releases[0].address) for r in releases),
            'helper exits retired different pool words')
    def resume_caller(done,release):
        release.apply(done)
        resumed = joined_return(env,done,dispatch,pool,frame,signer_resume,release)
        for name,value in signer_regs.items():
            agrees(resumed,getattr(resumed.regs,name),value,'joined dispatch return '+name)
        return resumed

    # Check every exhausted caller return, regardless of which worker claimed the jobs.
    caller_entry = s.copy()
    require((fetch,head)==first_fetch(s,lambda done:resume_caller(done,releases[0])),
            'callback ticket sites differ')
    if readback and publication is not None:
        ordered = {}
        retirement = None

        def drain_helper(caller):
            nonlocal retirement
            thread = enter_helper(caller)
            saved = preserved(thread)
            require(integer(caller,caller.regs.sp)>=thread.globals['stack_top'],'overlapping thread stacks')
            thread.globals['solo_execution'] = True
            thread.globals['solo_writes'] = ()
            for _ in range(24):
                if thread.addr==first:
                    break
                thread = next_instruction(env,thread)
            for number in range(len(sorted_rows)+1):
                site = first if number==0 else back
                require(thread.addr==site,'helper did not return to its fetch')
                op = worker_ops[site]
                agrees(thread,getattr(thread.regs,op.reg_name(op.operands[2].mem.base)),counter,'solo fetch address')
                agrees(thread,thread.regs.x8,1,'solo fetch increment')
                old = unsigned(thread,counter)
                agrees(thread,old,number,'solo helper lost its place in the queue')
                valid,exhausted = bounds(thread,site,old,known=True)
                if number==len(sorted_rows):
                    require(exhausted is not None and valid is None,'helper failed to exhaust the queue')
                    thread = exhausted
                    break
                require(valid is not None and exhausted is None,'helper abandoned a live ticket')
                # The first lookup also initializes closure captures. Follow the
                # measured prologue until the tag load reached by the symbolic path.
                seen = set()
                while valid.addr!=tag_site:
                    require(valid.addr in worker_ops and valid.addr not in seen,'solo worker missed the job tag')
                    seen.add(valid.addr)
                    valid = next_instruction(env,valid)
                agrees(valid,valid.regs.x8,rows+24*number,'solo helper selected a different row')
                ends = []
                check_selected_job(env,valid,decoder,old,rows,sorted_rows,closure,family,back,worker_ops,
                                   publication,ends.append)
                require(len(ends)==1,'concrete ticket did not have one recurrent successor')
                thread = ends.pop()
                thread.history.trim()
            resume = integer(thread,saved['x30'])
            for _ in range(24):
                if thread.addr==resume:
                    break
                thread = next_instruction(env,thread)
            require(thread.addr==resume,'solo helper missed callback return')
            for name,value in saved.items():
                agrees(thread,getattr(thread.regs,name),value,'solo helper return '+name)
            retirement,finished = retire(env,thread,loop,pool,arc,scrub)
            actual = finished.globals['solo_writes']
            for kind,cells in (('XMSS',xmss_cells),('FORS',fors_cells)):
                base,size = [integer(finished,unsigned(finished,cells+off)) for off in (8,16)]
                received = sorted((sample for label,sample in actual if label==kind),key=lambda sample:sample.base)
                require([v.base for v in received]==[base+j*(env.n+8) for j in range(size)],
                        f'solo helper missed or duplicated a physical {kind} cell')
                ordered[kind] = received
            # Context switch: retain the caller's private registers and resume it
            # on the complete memory left by the helper, including both stacks.
            for clause in set(finished.solver.constraints)-set(caller.solver.constraints):
                agrees(caller,clause,True,'solo schedule restricted the public inputs')
            caller.register_plugin('memory',finished.memory.copy({}))
            agrees(caller,unsigned(caller,counter),len(sorted_rows)+1,'solo helper exhausted counter')
            agrees(caller,unsigned(caller,retirement.address),0,'solo helper remaining word')
        def read_return(done):
            agrees(done,unsigned(done,counter),len(sorted_rows)+2,'caller failed to count its exhausted fetch')
            resumed = joined_return(env,done,dispatch,pool,frame,signer_resume,retirement)
            for name,value in signer_regs.items():
                agrees(resumed,getattr(resumed.regs,name),value,'joined dispatch return '+name)
            resumed.inspect.remove_breakpoint('mem_write',bp=handoff_guard)
            clobber_scratch(resumed)
            readback(resumed,ordered)
        require(first_fetch(caller_entry,read_return,drain_helper)==(fetch,None),'solo helper caller fetch changed')
    return TicketHandoff(image,worker,fetch,closure,counter,jobs,*borrows,head)

def check_selected_job(env,state,decoder,ticket,base,sorted_rows,closure,family,back,worker_ops,publication,after_job):
    """Execute the actual tag load and dispatch for any in-range ticket in the sorted plan."""
    start = state.addr
    state.globals['job_ticket'] = ticket
    addr = integer(state,base)
    agrees(state,c.ULT(ticket,len(sorted_rows)),True,'ticket outside sorted records')
    indices = [ticket.concrete_value] if ticket.concrete else range(len(sorted_rows))
    rows = {i:state.memory.load(addr+24*i,24,endness='Iend_BE',inspect=False) for i in indices}
    for i,row in rows.items():
        agrees(state,row,sorted_rows[i],'worker observed a different packed row')
    # The checked bounds make the default unreachable. Read the selected
    # concrete memory object without letting angr concretize the ticket.
    data = rows[ticket.concrete_value] if ticket.concrete else c.ite_dict(ticket,rows,rows[0])
    tag = data.get_bytes(0,4).reversed
    state.memory.store(READBUF,data,endness='Iend_BE',inspect=False)
    def read(st):
        offset = integer(st,st.inspect.mem_read_address-(base+24*ticket))
        size = integer(st,st.inspect.mem_read_length)
        require(0<=offset and offset+size<=24,'worker tag dispatch read outside selected row')
        st.inspect.mem_read_address = READBUF+offset
    row_guard = state.inspect.b('mem_read',when=angr.BP_BEFORE,action=read)
    code = list(decoder.disasm(env.image.read(b'__text',start,24),start))
    zero, = [ins for ins in code if ins.mnemonic=='cbz' and ins.op_str.startswith('w9,')]
    other, = [ins for ins in code if ins.mnemonic=='b.ne']
    targets = {zero.operands[-1].imm:0, other.address+4:1, other.operands[-1].imm:2}
    require(len(targets)==3,'merged job variant entries')
    todo = [state]
    seen = []
    while todo:
        t = todo.pop()
        if t.addr in targets:
            agrees(t,tag,targets[t.addr],'worker dispatched wrong sorted job variant')
            seen.append(c.And(*t.solver.constraints))
            variant = targets[t.addr]
            t.inspect.remove_breakpoint('mem_read',bp=row_guard)
            if variant==0 and family==b'9shake_ops' and not ticket.concrete:
                params = integer(t,unsigned(t,closure+6*8))
                hp = integer(t,unsigned(t,params+24,4))
                height = data.get_bytes(4,4).reversed
                agrees(t,c.ULT(height,hp),True,'selected SHAKE authentication height out of bounds')
                for level in range(hp):
                    path = t.copy()
                    path.add_constraints(height==level)
                    if path.solver.satisfiable():
                        check_job(env,path,worker_ops,base+24*ticket,data,closure,family,variant,back,publication,after_job)
            elif variant==0 or family==b'8sha2_ops':
                check_job(env,t,worker_ops,base+24*ticket,data,closure,family,variant,back,publication,after_job)
            else:
                params = integer(t,unsigned(t,closure+6*8))
                a,k = [integer(t,unsigned(t,params+off,4)) for off in (28,32)]
                indices = integer(t,unsigned(t,closure+7*8))
                digits = unsigned(t,indices+8)
                agrees(t,unsigned(t,indices+16),k,'selected FORS index count')
                first = data.get_bytes(8,8).reversed
                lanes = data.get_bytes(16,8).reversed
                widths = sorted({min(8,k-i) for i in range(0,k,8)})
                agrees(t,c.Or(*(lanes==width for width in widths)),True,'unexpected FORS batch width')
                for width in widths:
                    path = t.copy()
                    path.add_constraints(lanes==width)
                    if not path.solver.satisfiable():
                        continue
                    group = PackedGroup(env,(a,k),width,variant==2,first,
                                        height=data.get_bytes(4,4).reversed,digits=digits)
                    agrees(path,data,group.row,'selected packed FORS record')
                    agrees(path,c.ULE(first,k-width),True,'selected FORS batch exceeds index table')
                    check_job(env,path,worker_ops,base+24*ticket,data,closure,family,variant,back,publication,after_job,group)
        else:
            require(start<=t.addr<=other.address,'unexpected control while decoding job tag')
            if t.addr==zero.address:
                agrees(t,t.regs.w9,tag,'worker tag differs from packed memory')
            nx = env.project.factory.successors(t,num_inst=1)
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved worker tag dispatch')
            for u in nx.flat_successors:
                require(u.addr>t.addr or u.addr in targets,'unexpected job dispatch back edge')
                todo.append(u)
    require(not state.solver.satisfiable(extra_constraints=[~c.Or(*seen)]),'missing sorted ticket branch')


def check_job(env,t,worker_ops,row_addr,row,closure,family,variant,back,publication,after_job,group=None):
    """Follow the selected job through its producers, publications and next fetch."""
    from wots_chains import load, return_call
    def capture(i):
        return integer(t,unsigned(t,closure+8*i))
    counter = capture(0)
    xmss = variant==0
    small = variant==2 and group is None
    kind = 'XMSS' if xmss else 'FORS'
    slot = row.get_bytes(16,8).reversed
    height = row.get_bytes(4,4).reversed
    cells = capture(10 if group else 5 if xmss else 7)
    cell_base,cell_count = [integer(t,unsigned(t,cells+off)) for off in (8,16)]
    sk,seed = capture(3),capture(4)
    records = [(row_addr,row)]
    if xmss:
        layers = capture(2)
        layers_base,layer_count = [integer(t,unsigned(t,layers+off)) for off in (8,16)]
        layer = row.get_bytes(8,8).reversed
        agrees(t,c.ULT(layer,layer_count),True,'selected XMSS layer out of bounds')
        layer_rows = {i:load(t,layers_base+40*i,40) for i in range(layer_count)}
        layer_row = c.ite_dict(layer,layer_rows,layer_rows[0])
        records.append((layers_base+40*layer,layer_row))
        address = layer_row.get_bytes(0,32)
        if family==b'9shake_ops':
            height = c.BVV(integer(t,height),32)
        index = c.LShR(layer_row.get_bytes(32,4).reversed,height)^1
    else:
        address = load(t,capture(8 if group else 6),32)
        index = row.get_bytes(8,4).reversed
    publications = 1
    if small:
        a = integer(t,unsigned(t,capture(9)+28,4))
        tree = row.get_bytes(4,4).reversed
        digit = row.get_bytes(8,4).reversed
        cutoff = min(a,8)
        agrees(t,row.get_bytes(12,4).reversed,cutoff,'wrong small FORS cutoff')
        slot = tree.zero_extend(32)*(a+1)
        publications += cutoff
    if group:
        publications = len(group.stages)*group.active
        agrees(t,cell_count,group.k*(group.a+1),'grouped FORS cell count')
        offsets = [integer(t,c.simplify(group.location(i)-group.location(0))) for i in range(publications)]
        require(len(set(offsets))==publications and max(offsets)<cell_count,'group repeats or exceeds a cell')
        agrees(t,c.ULT(group.location(0),cell_count-max(offsets)),True,'group destination exceeds allocation')
        if not group.small:
            agrees(t,c.And(c.UGE(height,group.cutoff),c.ULT(height,group.a)),True,'selected FORS group height')
    else:
        agrees(t,c.ULE(slot,cell_count-publications),True,f'selected {kind} last cell out of bounds')
    require(publications<=cell_count,'job exceeds cell allocation')
    def destination(i):
        return cell_base+(group.location(i) if group else slot+i)*(env.n+8)
    cell = destination(0)
    flag_offset = 0 if env.n==24 else env.n
    # Model an indexed acquire over the dispatched allocation. Only selected
    # cells need the fresh flag for this ticket to succeed.
    solo = t.globals.get('solo_execution',False)
    flags = {} if solo else {i:unsigned(t,cell_base+i*(env.n+8)+flag_offset) for i in range(cell_count)}
    cell_ranges = []
    for field in (5,10 if family==b'9shake_ops' else 7):
        vector = capture(field)
        begin,length = [integer(t,unsigned(t,vector+off)) for off in (8,16)]
        cell_ranges.append((begin,begin+length*(env.n+8)))
    def indexed(st):
        address = st.inspect.mem_read_address
        size = integer(st,st.inspect.mem_read_length)
        if isinstance(address,int) or not address.symbolic:
            at = integer(st,address)
            require(all(at+size<=lo or hi<=at for lo,hi in cell_ranges),
                    'worker read a result cell outside the checked acquire')
            return
        # A paired load can produce two accesses at one PC. Prove the
        # effective displacement of each access against the actual records.
        for ptr,data in records:
            delta = c.simplify(address-ptr)
            off = st.solver.eval(delta)
            if off+size<=data.size()//8 and not st.solver.satisfiable(extra_constraints=[delta!=off]):
                st.memory.store(READBUF,data.get_bytes(off,size),endness='Iend_BE',inspect=False)
                st.inspect.mem_read_address = READBUF
                return
        raise ValueError(f'{kind} indexed load outside its selected records')
    index_guard = t.inspect.b('mem_read',when=angr.BP_BEFORE,action=indexed)
    node = '4xmss9xmss_node' if xmss else '4fors9fors_node'
    producer = (env.fun(f'4simd9xmss_nodeKj{env.n:x}_EB8_'.encode(),b'5cache9shake_ops')[0]
                if family==b'9shake_ops' else env.fun(f'{node}Kj{env.n:x}_EB4_'.encode(),b'6slhdsa')[0])
    setter, = [a for name,a in env.image.symbols if name.startswith(b'__RINvM') and
               f'8OnceLockAhj{env.n:x}_E10initialize'.encode() in name and b'10try_insert' in name]
    prf = env.fun(f'4hash11thash_shortKj{env.n:x}_EB4_'.encode(),b'6slhdsa')[0] if small else None
    results = [] if group else [blob(f'selected_{kind}_result_{i}',env.n) for i in range(publications)]
    ordinal = 0
    def produced():
        t.memory.store(integer(t,t.regs.x8),results[ordinal],size=env.n,endness='Iend_BE')
        return_call(t)
    domain = t.copy()
    called = acquired = False
    atomic_sites = {pc for pc,op in worker_ops.items() if op.mnemonic in ('ldadd','ldapr','ldapur')}
    for _ in range(84*(1+publications)):
        if group and t.addr in (group.secrets,group.level):
            require(not called,'duplicate grouped FORS producer')
            t = group.produce(t,ordinal,capture(6),sk,seed,address)
            called = True
        elif t.addr==producer:
            require(group is None,'scalar producer in grouped FORS job')
            require(not called,f'duplicate {kind} node call')
            require(ordinal<publications,'extra node after last publication')
            if small:
                require(ordinal>0,'missing FORS secret before siblings')
                h = ordinal-1
                height = c.BVV(h,32)
                index = (tree<<(a-h))+(c.LShR(digit,h)^1)
            for i,arg in enumerate((sk,index.zero_extend(32),height.zero_extend(32),seed)):
                agrees(t,getattr(t.regs,f'x{i}'),arg,f'selected {kind} node argument')
            agrees(t,load(t,t.regs.x4,32),address,f'selected {kind} node address')
            if family==b'9shake_ops' and xmss:
                from cache_shake_node import verify as shake_node
                # The guarded load of the packed job proved these equalities
                # above. Carry the selected height as a literal through shifts.
                t.regs.x1,t.regs.x2 = index.zero_extend(32),height.zero_extend(32)
                t.inspect.remove_breakpoint('mem_read',bp=index_guard)
                from signer_inventory import import_stubs
                t,results[ordinal] = shake_node(env,integer(t,height),import_stubs(env.image,env.path),caller=t)
                index_guard = t.inspect.b('mem_read',when=angr.BP_BEFORE,action=indexed)
            elif family==b'8sha2_ops' and publication is not None:
                invocation = t.copy()
                invocation.globals['trace_tail'] = False
                ends = replay_node(env,xmss,invocation,results[ordinal],live=True)
                if solo:
                    require(len(ends)==1,'concrete node call has multiple returns')
                    t,results[ordinal] = ends[0]
                else:
                    produced()
            else:
                produced()
            called = True
        elif t.addr==prf:
            require(not called and ordinal==0,'unexpected FORS secret call')
            for reg,arg in ((0,seed),(2,sk),(3,env.n)):
                agrees(t,getattr(t.regs,f'x{reg}'),arg,'selected FORS secret argument')
            secret_address = c.Concat(address.get_bytes(0,12),c.BVV(6,32).reversed,address.get_bytes(16,4),
                                      c.BVV(0,32),((tree<<a)+digit).reversed)
            agrees(t,load(t,t.regs.x1,28),secret_address,'selected FORS secret address')
            if solo:
                t,results[ordinal] = replay_tweak(env,t,'short')
            else:
                produced()
            called = True
        elif t.addr==setter:
            require(called and acquired,f'{kind} setter before node or acquire')
            result = group.value(ordinal) if group else results[ordinal]
            agrees(t,t.regs.x0,cell,f'selected {kind} setter destination')
            agrees(t,unsigned(t,t.regs.x1,1),1,f'selected {kind} setter Option tag')
            agrees(t,load(t,t.regs.x1+1,env.n),result,f'selected {kind} setter payload')
            if publication is None:
                # Image mutations can be checked up to the initializer without its contract.
                return
            option = integer(t,t.regs.x1)
            effects = publication.apply(env,t,cell,option,result,observed_flag)
            publication.check_effects(env,t,effects,cell,result)
            if solo:
                sample = publish_cell(t,effects,env.n,result)
                t.globals['solo_writes'] += ((kind,sample),)
            return_call(t)
            ordinal += 1
            if ordinal<publications:
                cell = destination(ordinal)
            called = bool(group and ordinal%group.active)
            acquired = False
        else:
            require(t.addr in worker_ops,'unrecognized callee in signing worker')
            op = worker_ops[t.addr]
            if op.mnemonic=='ldadd':
                require(t.addr==back and ordinal==publications and not called,'wrong fetch after job publications')
                agrees(t,getattr(t.regs,op.reg_name(op.operands[2].mem.base)),counter,'recurrent ticket counter')
                agrees(t,getattr(t.regs,op.reg_name(op.operands[0].reg)),1,'recurrent ticket increment')
                for constraint in set(t.solver.constraints)-set(domain.solver.constraints):
                    agrees(domain,constraint,True,f'{kind} publication excluded a selected row')
                t.inspect.remove_breakpoint('mem_read',bp=index_guard)
                after_job(t)
                return
            if op.mnemonic in ('ldapr','ldapur'):
                require(called and not acquired,f'unexpected {kind} acquire')
                mem = op.operands[1].mem
                agrees(t,getattr(t.regs,op.reg_name(mem.base))+mem.disp,cell+flag_offset,f'selected {kind} flag')
                selected = group.location(ordinal) if group else slot+ordinal
                agrees(t,c.ULT(selected,cell_count),True,'selected worker flag outside allocation')
                if solo:
                    observed_flag = t.memory.load(integer(t,cell)+flag_offset,8,endness='Iend_LE',inspect=False)
                else:
                    observed_flag = c.ite_dict(selected,flags,flags[0])
                agrees(t,observed_flag,3,'selected worker cell was already claimed')
                setattr(t.regs,op.reg_name(op.operands[0].reg),observed_flag)
                t.regs.pc = op.address+4
                acquired = True
            else:
                nx = env.project.factory.successors(t,extra_stop_points=atomic_sites)
                require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'ambiguous job path')
                t = nx.flat_successors[0]
    raise ValueError(f'selected {kind} job did not reach next fetch')
