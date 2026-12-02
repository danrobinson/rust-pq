"""Follow the worker capture across allocation, Darwin handoff, vtable dispatch and both Rust wrappers."""
import re
import subprocess
from capstone import Cs,CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN
from wots_chains import KEY,STACK,agrees,angr,blob,c,integer,load,put,require,return_call,unsigned,wrbytes


def preserved_prefix(env,pc,first,last,extra,protected,exceptions,stops=()):
    """Check every normal CFG edge before a cut, including both outcomes of each branch."""
    decoder = Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    todo,seen = [first],set()
    while todo:
        i = todo.pop()
        if i in seen or i==last:
            continue
        require(first<=i<last or i in extra,'startup branch bypasses capture cut')
        seen.add(i)
        at = pc+i*4
        ins, = decoder.disasm(env.image.read(b'__text',at,4),at)
        op = ins.mnemonic
        if at in stops:
            require(op=='bl' and ins.operands[0].imm==stops[at],'incorrect nonreturning startup call')
            continue
        if op=='brk':
            continue
        if i in exceptions:
            require((op,ins.op_str)==exceptions[i],'incorrect worker capture definition')
        else:
            _,writes = ins.regs_access()
            written = {ins.reg_name(r).replace('w','x',1) for r in writes}
            require(not written & protected,'startup prefix clobbers a worker capture')
        require(op not in ('ret','br','retaa','braa'),'unresolved startup prefix exit')
        if op=='b' or op.startswith('b.') or op in ('tbz','tbnz','cbz','cbnz'):
            target = ins.operands[-1].imm
            require((target-pc)%4==0,'unaligned startup branch')
            todo.append((target-pc)//4)
        if op!='b':
            todo.append(i+1)
    require(set(exceptions)<=seen,'missing startup register definition')


def verify(env,path):
    def routine(*tags):
        address, = [a for n,a in env.image.symbols if n.endswith(tags[-1]) and all(t in n for t in tags[:-1])]
        return address
    spawn = routine(b'__RINvNtNt',b'15spawn_uncheckedNCNCNvNtCs',b'14ensure_workers00uEB14_')
    unix = routine(b'4unixNtB5_6Thread3new')
    start = routine(b'3std3sys6thread',b'12thread_start')
    new_id = routine(b'8ThreadId3new')
    new_thread = routine(b'6thread6threadNtB4_6Thread3new')
    hooks = routine(b'15run_spawn_hooks')
    inherit = routine(b'15inherit_and_run')
    shim = routine(b'35___rust_no_alloc_shim_is_unstable_v2')
    alloc = routine(b'12___rust_alloc')
    free = routine(b'14___rust_dealloc')
    handler = routine(b'14stack_overflow',b'12make_handler')
    drop = routine(b'6thread6thread5Inner',b'6System',b'9drop_slowBM_')
    worker = routine(b'4pool11worker_loop')
    fixups = subprocess.check_output(['xcrun','dyld_info','-fixups',path],text=True)
    rebases = {int(at,16):int(v,16) for at,v in re.findall(
        r'__DATA_CONST\s+__const\s+(0x\w+)\s+rebase\s+(0x\w+)',fixups)}
    thread,packet,closure,record,name = [KEY+0x3200000+256*i for i in range(5)]
    slot,pool,size,flags,ident,recv_refs = [blob(k,8) for k in
        ('slot_arc','pool','stack_size','builder_flags','thread_id','child_thread_refs')]
    hook_bytes = blob('child_spawn_hooks',32)
    # Calls in the two prefixes preserve the Darwin callee-saved registers.
    # The startup record remains owned across TLS and thread-name initialization.
    preserved_prefix(env,spawn,17,99,(),{'x19','x20','x21','x23','x25','sp'},{})
    abort = routine(b'3std7process5abort')
    preserved_prefix(env,start,9,95,range(126,142),{'x19','x22','sp'},
                     {9:('mov','x19, x0'),69:('ldr','x22, [x19]')},{start+33*4:abort})
    prologue = env.blank(spawn)
    prologue.regs.x0,prologue.regs.x3,prologue.regs.x4 = name,flags,0
    prologue.regs.x5,prologue.regs.x6 = pool,slot
    s, = env.project.factory.successors(prologue,num_inst=17).flat_successors
    for reg,v in ((19,name),(20,0),(21,slot),(23,pool),(25,flags)):
        agrees(s,getattr(s.regs,f'x{reg}'),v,'incorrect spawn prologue capture')
    agrees(s,s.regs.sp,STACK-0x140,'incorrect spawn frame')
    s.regs.pc = spawn+99*4
    s.regs.x24 = size
    initial_refs = blob('child_entry_refs',8)
    s.add_constraints(recv_refs!=0,initial_refs!=0,c.ULT(initial_refs,1<<63))
    for key,value in (('allocs',0),('ran_hooks',False),('transferred',False),('freed',False),('inherited',False)):
        s.globals[key] = value
    def storage(st,event):
        at = integer(st,getattr(st.inspect,event+'_address'))
        size = getattr(st.inspect,event+'_length')
        if size is None:
            size = getattr(st.inspect,event+'_expr').size()//8
        top = STACK-(0x10000 if st.globals['transferred'] else 0)
        spans = [(integer(st,st.regs.sp),top),(thread,thread+8)]
        count = st.globals['allocs']
        if count>=1:
            spans.append((packet,packet+48))
        if count>=2:
            spans.append((closure,closure+56))
        if count>=3 and not st.globals['freed']:
            spans.append((record,record+24))
        if at in rebases and size==8 and (event=='mem_read' or st.addr==unix):
            return
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'startup escaped owned storage')
    for event in ('mem_read','mem_write'):
        s.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:storage(st,e))
    def refcount(pc,base,delta,old,opcode):
        word = int.from_bytes(env.image.read(b'__text',pc,4),'little')
        require(word & 0xffe0fc00==opcode,'wrong thread capture Arc operation')
        def op(st):
            agrees(st,getattr(st.regs,f'x{(word>>5)&31}'),base,'wrong thread capture refcount')
            agrees(st,getattr(st.regs,f'x{(word>>16)&31}'),delta%(1<<64),'wrong thread capture refcount delta')
            agrees(st,unsigned(st,base),old,'wrong thread capture prior refcount')
            put(st,base,old+delta,8)
            setattr(st.regs,f'x{word&31}',old)
        env.project.hook(pc,op,length=4)
    one = c.BVV(1,64)
    refcount(spawn+130*4,packet,1,one,0xf8200000)
    refcount(spawn+160*4,thread,1,one,0xf8200000)
    refcount(start+7*4,thread,1,initial_refs,0xf8200000)
    refcount(start+97*4,thread,-1,recv_refs,0xf8600000)
    pending,ends = [(s,0)],[]
    while pending:
        st,steps = pending.pop()
        at = st.addr
        require(steps<75,'thread capture failed to reach worker')
        if at==new_id:
            return_call(st,ident)
        elif at==new_thread:
            agrees(st,st.regs.x0,ident,'thread identity')
            agrees(st,st.regs.x1,name,'thread name descriptor')
            put(st,thread,one,8)
            return_call(st,thread)
        elif at==hooks:
            agrees(st,unsigned(st,st.regs.x0),thread,'parent spawn hook thread')
            wrbytes(st,st.regs.x8,hook_bytes)
            st.globals['ran_hooks'] = True
            return_call(st)
        elif at==shim:
            return_call(st)
        elif at==alloc:
            i = st.globals['allocs']
            require(i<3,'unexpected startup allocation')
            agrees(st,st.regs.x0,(48,56,24)[i],'startup allocation size')
            agrees(st,st.regs.x1,8,'startup allocation alignment')
            st.globals['allocs'] = i+1
            return_call(st,(packet,closure,record)[i])
        elif at==unix:
            require(st.globals['allocs']==3 and not st.globals['transferred'],'incomplete startup allocation')
            agrees(st,st.regs.x0,size,'child requested stack')
            agrees(st,st.regs.x1,record,'published startup record')
            for p,v in ((record,thread),(record+8,closure),(closure+32,pool),(closure+40,slot),
                        (closure+48,packet),(thread,2),(packet,2),(packet+8,1),(packet+16,0),(packet+24,0)):
                agrees(st,unsigned(st,p),v,'incorrect child capture or Arc contents')
            vt = integer(st,unsigned(st,record+16))
            put(st,vt+24,rebases[vt+24],8)
            # OS thread entry receives only the startup record on a fresh stack.
            for i in range(31):
                setattr(st.regs,f'x{i}',blob('child_register',8))
            for i in range(32):
                setattr(st.regs,f'q{i}',blob('child_vector',16))
            st.regs.sp,st.regs.x0,st.regs.pc = STACK-0x10000,record,start
            put(st,thread,initial_refs,8)
            st.globals['transferred'] = True
        elif at==start+9*4:
            agrees(st,st.regs.x0,record,'child entry lost the startup record')
            agrees(st,st.regs.x22,thread,'child entry loaded a different thread')
            agrees(st,st.regs.sp,STACK-0x10000-0xc0,'child entry frame')
            # The checked prefix assigns x19 from x0 and may reload x22 from [x19].
            st.regs.x19 = record
            put(st,thread,recv_refs,8)
            st.regs.pc = start+95*4
        elif at==drop:
            agrees(st,recv_refs,1,'thread Arc dropped while shared')
            agrees(st,st.regs.x0,record,'thread release pointer')
            return_call(st)
        elif at==free:
            require(st.globals['transferred'] and not st.globals['freed'],'invalid startup record release')
            for reg,v in enumerate((record,24,8)):
                agrees(st,getattr(st.regs,f'x{reg}'),v,'startup record deallocation')
            wrbytes(st,record,blob('released_thread_record',24))
            st.globals['freed'] = True
            return_call(st)
        elif at==handler:
            agrees(st,st.regs.x0,0,'child stack handler mode')
            return_call(st,blob('handler',8))
        elif at==inherit:
            args = load(st,st.regs.x0,32)
            agrees(st,args,hook_bytes if st.globals['ran_hooks'] else
                   c.BVV(bytes(8)+(8).to_bytes(8,'little')+bytes(16)),'inherited different spawn hooks')
            require(not st.globals['inherited'],'duplicate hook inheritance')
            st.globals['inherited'] = True
            return_call(st)
        elif at==worker:
            require(st.globals['freed'] and st.globals['inherited'],'worker entered before startup handoff')
            agrees(st,st.regs.x0,pool,'worker received a different pool')
            agrees(st,st.regs.x1,slot,'worker received a different slot')
            ends.append(st)
            continue
        else:
            nx = env.project.factory.successors(st)
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved thread capture control flow')
            pending.extend((u,steps+1) for u in nx.flat_successors)
            continue
        pending.append((st,steps+1))
    agrees(s,c.Or(*(c.And(*t.solver.constraints) for t in ends)),True,'missing child startup path')
