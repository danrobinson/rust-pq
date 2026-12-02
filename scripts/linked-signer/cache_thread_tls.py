"""Check capture ownership through the linked child's TLS, ID and thread-name setup."""
import re
import subprocess
from wots_chains import KEY,STACK,agrees,angr,blob,c,integer,load,put,require,return_call,unsigned,wrbytes


def verify(env,path,imports):
    def sym(*tags):
        p, = [p for n,p in env.image.symbols if n.endswith(tags[-1]) and all(t in n for t in tags[:-1])]
        return p
    start = env.fun(b'12thread_start',b'3std3sys6thread')[0]
    abort = sym(b'3std7process5abort')
    stderr = sym(b'6Stderr',b'5Write9write_allBa_')
    drop = sym(b'4core3ptr9drop_glue',b'6ResultuNtNtNtB4_2io5error5ErrorEECs94ywNuU4lQG_3std')
    once = env.fun(b'0E0zE0EBa_',b'11get_or_initNCNvB18_10try_insert')[0]
    dtor = sym(b'5apple6enable9run_dtors')
    descs = [sym(tag) for tag in (b'7current7CURRENT',b'7current2id2ID',b'5apple6enable10REGISTERED')]
    fixups = subprocess.check_output(['xcrun','dyld_info','-fixups',path],text=True)
    tlvs = {int(at,16) for at in re.findall(r'__thread_vars\s+(0x\w+)\s+bind\s+libSystem/__tlv_bootstrap',fixups)}
    require(set(descs)<=tlvs,'incorrect Darwin TLS descriptor bindings')
    record,thread,name,bootstrap,*cells = [KEY+0x3400000+256*i for i in range(7)]
    fp,sp = STACK-16,STACK-192
    current,oldid,registered,ident,namelen,mainid,osid,status,onceword = [
        blob(n,k) for n,k in (('current',8),('old_id',8),('registered',1),('id',8),('name_length',8),
                              ('main_id',8),('os_thread_id',8),('os_status',4),('once_word',8))]
    remaining = blob('remaining_os_id',8)
    named = c.BVS('worker_named',1)==1
    capture = blob('closure_and_vtable',16)
    main = sym(b'__MergedGlobals.1423')
    # The main-thread ID word is addressed with ADRP/LDR at the unnamed-thread branch.
    pc = start+72*4
    addr,ldr = env.project.factory.block(pc,num_inst=2).capstone.insns
    require(addr.mnemonic=='adrp' and ldr.mnemonic=='ldr' and ldr.op_str.startswith('x8, [x8,'),
            'incorrect main-thread ID access')
    main_word = addr.operands[1].imm+ldr.operands[1].mem.disp
    require(main_word==main+8,'wrong main-thread ID word')
    s = env.blank(start+9*4)
    s.regs.sp,s.regs.x29,s.regs.x0,s.regs.x22 = sp,fp,record,thread
    s.add_constraints(ident!=0,c.Or(~named,namelen!=0))
    put(s,record,thread,8)
    wrbytes(s,record+8,capture)
    for at,v,k in ((thread+16,ident,8),(thread+24,c.If(named,c.BVV(name,64),c.BVV(0,64)),8),
                   (thread+32,namelen,8),(main_word,mainid,8),
                   (cells[0],current,8),(cells[1],oldid,8),(cells[2],registered,1)):
        put(s,at,v,k)
    for addr in descs:
        put(s,addr,bootstrap,8)
    def access(st,ev):
        at = integer(st,getattr(st.inspect,ev+'_address'))
        size = getattr(st.inspect,ev+'_length')
        if size is None:
            size = getattr(st.inspect,ev+'_expr').size()//8
        spans = [(sp,sp+144),*( (p,p+k) for p,k in zip(cells,(8,8,1),strict=True))]
        if ev=='mem_read':
            spans.extend([(record,record+24),(thread+16,thread+40),(main_word,main_word+8)])
            spans.extend((p,p+8) for p in descs)
        require(any(lo<=at and at+size<=hi for lo,hi in spans),'TLS initialization escaped owned storage')
    for ev in ('mem_read','mem_write'):
        s.inspect.b(ev,when=angr.BP_BEFORE,action=lambda st,e=ev:access(st,e))
    word = int.from_bytes(env.image.read(b'__text',start+65*4,4),'little')
    require(word==0xd94282c8,'wrong thread Once acquire')
    def acquire(st):
        agrees(st,st.regs.x22,thread,'thread Once owner')
        st.regs.x8 = onceword
    env.project.hook(start+65*4,acquire,length=4)
    pending,normal,failed = [(s,0)],[],[]
    while pending:
        st,steps = pending.pop()
        at = st.addr
        require(steps<47,'unbounded TLS startup')
        if at in (start+95*4,abort):
            if at!=abort:
                agrees(st,st.regs.sp,sp,'TLS changed the child frame')
                agrees(st,st.regs.x29,fp,'TLS changed the frame pointer')
                agrees(st,st.regs.x19,record,'TLS changed startup record')
                agrees(st,st.regs.x22,thread,'TLS changed owned thread')
                agrees(st,unsigned(st,record),thread,'TLS overwrote thread Arc')
                agrees(st,load(st,record+8,16),capture,'TLS overwrote child closure')
                agrees(st,unsigned(st,cells[0]),thread+16,'TLS published wrong current thread')
                agrees(st,unsigned(st,cells[1]),ident,'wrong TLS thread ID')
                agrees(st,unsigned(st,cells[2],1),1,'missing TLS destructor registration')
            (failed if at==abort else normal).append(c.And(*st.solver.constraints))
            continue
        op = imports.get(at)
        if at==bootstrap:
            descriptor = integer(st,st.regs.x0)
            require(descriptor in descs,'wrong TLS descriptor')
            return_call(st,cells[descs.index(descriptor)])
        elif op=='__tlv_atexit':
            agrees(st,st.regs.x0,dtor,'wrong TLS destructor')
            agrees(st,st.regs.x1,0,'wrong destructor payload')
            return_call(st)
        elif op=='_pthread_threadid_np':
            agrees(st,st.regs.x0,0,'wrong Darwin thread ID selector')
            agrees(st,st.regs.x1,sp+64,'invalid thread ID output pointer')
            put(st,sp+64,osid,8)
            return_call(st,status.zero_extend(32))
        elif at==once:
            agrees(st,st.regs.x0,thread+40,'wrong OS thread ID Once')
            agrees(st,st.regs.x1,sp+64,'wrong Once initializer')
            for i,v in enumerate((sp,thread+48,fp-33)):
                agrees(st,unsigned(st,sp+64+8*i),v,'wrong OS ID initializer capture')
            # After try_insert, the Option on the stack may be occupied or consumed.
            put(st,sp,remaining,8)
            return_call(st)
        elif op=='_memcpy':
            agrees(st,st.regs.x0,sp+64,'invalid thread-name destination')
            agrees(st,c.ULE(st.regs.x2,63),True,'thread name exceeds stack buffer')
            if integer(st,st.regs.x1)==name:
                agrees(st,c.ULE(st.regs.x2,namelen-1),True,'thread-name read out of bounds')
            else:
                source = integer(st,st.regs.x1)
                agrees(st,st.regs.x2,4,'wrong main-thread name length')
                require(env.image.data[source-env.image.base:source-env.image.base+4]==b'main','incorrect main-thread name')
            wrbytes(st,sp+64,blob('copied_thread_name',63))
            return_call(st,sp+64)
        elif op=='_pthread_setname_np':
            agrees(st,st.regs.x0,sp,'wrong thread name pointer')
            agrees(st,unsigned(st,sp+63,1),0,'unterminated thread name')
            return_call(st)
        elif at in (stderr,drop):
            return_call(st)
        else:
            require(start<=at<start+142*4,'unexpected TLS callee')
            nx = env.project.factory.successors(st,extra_stop_points={start+95*4})
            require(nx.flat_successors and not nx.unconstrained_successors,'unresolved TLS startup')
            pending.extend((u,steps+1) for u in nx.flat_successors)
            continue
        pending.append((st,steps+1))
    agrees(s,c.Or(*normal,*failed),True,'uncovered TLS inputs')
    initialized = c.And(current==0,c.Or(oldid==0,oldid==ident))
    accepted = c.Or(status!=0,c.And(onceword!=0,remaining[0:0]==0))
    agrees(s,c.Or(*normal),c.And(initialized,accepted),'wrong normal TLS startup paths')
    agrees(s,c.Or(*failed),~c.And(initialized,accepted),'wrong TLS abort paths')
