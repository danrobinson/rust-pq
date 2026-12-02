"""Bind Darwin dispatch cleanup to the linked LSDA, unwind frame and guard on the caller stack."""
import re
import subprocess
from capstone import Cs,CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN
from pathlib import Path
from reject import branch
from wots_chains import KEY,STACK,agrees,angr,blob,integer,put,require,return_call,unsigned


def guard_routes(image,frame_info,leb,imports):
    from cache_pool_guard import decode_guard
    pc,code,normal = decode_guard(image)
    # Pin the guard's whole LSDA, including both local cleanup entries,
    # resume and the abort-on-double-panic landing pad.
    at,rules = frame_info(pc,pc+4*len(code))
    saved = [(19,-24),(20,-32),(21,-40),(22,-48),(23,-56),(24,-64),(25,-72),(26,-80),(29,-16),(30,-8)]
    expected_cfa = 'CFA=W29+16: '+', '.join(f'W{r}=[CFA{offset}]' for r,offset in saved)
    for ins in code:
        if ins.mnemonic=='bl':
            require([value for address,value in rules if address<=ins.address][-1]==expected_cfa,
                    'wrong guard frame at a potentially unwinding call')
    prologue = [('stp','x26, x25, [sp, #-0x50]!'),('stp','x24, x23, [sp, #0x10]'),
                ('stp','x22, x21, [sp, #0x20]'),('stp','x20, x19, [sp, #0x30]'),
                ('stp','x29, x30, [sp, #0x40]'),('add','x29, sp, #0x40')]
    require([(ins.mnemonic,ins.op_str) for ins in code[:6]]==prologue,'guard frame differs from unwind rules')
    raw = image.read(b'__gcc_except_tab',at,48)
    require(raw[:2]==b'\xff\x9b','wrong guard exception header')
    types,pos = leb(raw,2,len(raw))
    types += pos
    require(types<=len(raw) and raw[pos]==1,'wrong guard exception encoding')
    size,pos = leb(raw,pos+1,types)
    stop = pos+size
    require(stop+2<=types and raw[stop:stop+2]==b'\x7f\x00' and not any(raw[stop+2:types+1]),
            'wrong guard exception action')
    intervals = []
    while pos<stop:
        row = []
        for field in range(4):
            value,pos = leb(raw,pos,stop)
            row.append(value)
        intervals.append(tuple(row))
    require(intervals==[(0,264,0,0),(264,8,464,0),(272,112,0,0),(384,24,468,0),
                        (408,64,0,0),(472,12,492,1),(484,12,0,0)],'unexpected guard unwind routes')
    resume, = [a for a,n in imports.items() if n=='__Unwind_Resume']
    abort, = [a for n,a in image.symbols if b'16panic_in_cleanup' in n and b'4core' in n]
    require(len(code)==124 and code[122].operands[-1].imm==resume and code[123].operands[-1].imm==abort,
            'wrong guard unwind terminal')
    routes = []
    for i,ins in enumerate(code):
        op = ins.mnemonic
        if i==122:
            routes.append((i,'','unwind'))
        elif i==123 or op=='brk':
            continue
        elif op=='ret':
            routes.append((i,'','return'))
        else:
            for dest in normal[ins.address]:
                require(pc<=dest<pc+4*len(code),'guard jumps outside its code')
                routes.append((i,'release' if i==12 else '',(dest-pc)//4))
            if op=='bl':
                pad, = [p for a,length,p,_ in intervals if a<=4*i<a+length]
                routes.append((i,'',pad//4 if pad else 'unwind'))
    return len(code),routes


def flag_edges(pc,words,landing_pads,guard):
    decoder = Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    code = list(decoder.disasm(b''.join(w.to_bytes(4,'little') for w in words),pc))
    require(len(code)==len(words),'incomplete dispatch disassembly')
    require(words[34]==0x08e97d4b and code[35].mnemonic=='cbnz' and code[35].op_str.startswith('w9,'),
            'incorrect pool CAS observation')
    setup = [('mov','w9, #0'),('ldr','x21, [sp, #8]'),('add','x10, x21, #0x78'),('mov','w11, #1')]
    require([(ins.mnemonic,ins.op_str) for ins in code[30:34]]==setup,'wrong busy CAS operands')
    require([(ins.mnemonic,ins.op_str) for ins in code[40:42]]==
            [('lsl','x9, x8, #1'),('str','x9, [x21, #0x50]')],'wrong completion-counter reset')
    require(words[53]==0xb8eb818c,'wrong pending-slot publication')
    edges = []
    terminal = len(words)
    lost_branch = terminal+1
    guard_size,guard_graph = guard
    for i,ins in enumerate(code):
        op = ins.mnemonic
        next_pc = i+1
        if i==34:
            edges.extend([(i,'win',35),(i,'lose',lost_branch)])
        elif i==35:
            taken = (ins.operands[-1].imm-pc)//4
            require(0<=taken<terminal,'CAS failure target outside dispatcher')
            edges.extend([(35,'',next_pc),(lost_branch,'',taken)])
        elif op=='bl':
            pad = landing_pads[i] or terminal
            if i in (81,142):
                base = lost_branch+1+(0 if i==81 else guard_size)
                edges.append((i,'',base))
                for src,tag,dst in guard_graph:
                    if dst=='return':
                        target = next_pc
                    elif dst=='unwind':
                        target = pad
                    else:
                        target = base+dst
                    edges.append((base+src,tag,target))
            else:
                edges.append((i,'',next_pc))
                edges.append((i,'',pad))
        elif op=='b' or op.startswith('b.') or op in ('cbz','cbnz','tbz','tbnz'):
            target = (ins.operands[-1].imm-pc)//4
            if not 0<=target<terminal:
                require(i==13 and op=='b','unclassified dispatcher tail branch')
                target = terminal
            edges.append((i,'',target))
            if op!='b':
                edges.append((i,'',next_pc))
        elif op in ('brk','ret'):
            edges.append((i,'',terminal))
        else:
            require(not op.startswith(('br','blr','ret')),'unknown dispatch branch')
            edges.append((i,'',next_pc))
    for dest in range(31,36):
        require([a for a,_,b in edges if b==dest]==[dest-1],'busy CAS sequence has another predecessor')
    require([a for a,_,b in edges if b==lost_branch]==[34],'failed CAS branch has another predecessor')
    return tuple(edges),(lost_branch+1,lost_branch+1+guard_size)


def check_flag_graph(decoded,root):
    edges,bases = decoded
    seen,todo = set(),[(0,())]
    while todo:
        node,ops = todo.pop()
        if (node,ops) in seen:
            continue
        require(ops in ((),('win',),('lose',),('release','win')),'dispatcher consumed a nonexistent guard')
        seen.add((node,ops))
        todo.extend((dst,(op,)+ops if op else ops) for src,op,dst in edges if src==node)
    reset_states,todo = set(),[(0,0)]
    while todo:
        node,count = todo.pop()
        if (node,count) in reset_states:
            continue
        require(count<=1,'dispatcher reset the completion counter twice')
        reset_states.add((node,count))
        todo.extend((dst,count+int(node==41)) for src,_,dst in edges if src==node)
    counted = ','.join(f'({node},{count})' for node,count in sorted(reset_states))
    transitions = ','.join(f"({a},{'some .'+op if op else 'none'},{b})" for a,op,b in edges)
    states = ','.join(f"({pc},[{','.join('.'+op for op in ops)}])" for pc,ops in sorted(seen))
    text = f"""import Parallel.CacheArmDispatchSites
import Parallel.LinkedWorkerCut
open slhdsa.LinkedWorkerCut
open ParallelCached.ArmBusy
open ParallelPool.Borrow
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
private def graph : List DispatchEdge := [{transitions}]
private def states : List DispatchState := [{states}]
private theorem checked : dispatchCertificate graph states = true := by decide
private def flow := graph.map (fun edge => (edge.1,edge.2.2))
private def counts : List (Nat × Nat) := [{counted}]
private theorem resetsChecked : countCertificate flow counts 41 0 = true := by decide
private theorem ownedReset : states.all (fun s => s.1 != 41 || s.2 == [.win]) = true := by decide
example (run : DispatchWalk graph 41 ops) : ops = [.win] := by
  simpa using List.all_eq_true.mp ownedReset (41,ops) (run.in_certificate checked)
private theorem afterReset : counts.all (fun s =>
    !(s.1 == 53 || s.1 == {bases[0]+12} || s.1 == {bases[1]+12}) || s.2 == 1) = true := by decide
example (run : Counted flow 41 0 pc n) : n ≤ 1 := (counted_at_most_once resetsChecked run).2
example (run : Counted flow 41 0 pc n) (use : pc = 53 ∨ pc = {bases[0]+12} ∨ pc = {bases[1]+12}) :
    n = 1 := by
  have member := (counted_at_most_once resetsChecked run).1
  have ok := List.all_eq_true.mp afterReset (pc,n) member
  rcases use with rfl|rfl|rfl <;> simpa using ok
example (raw : Writes n Unit) (run : StackRun raw (fun _ => graph) t s) (id : Nat)
    (atSwap : (s.frame id).pc = 53) : (visits id 41 s.steps).length = 1 := by
  have count := run.site_count raw (fun _ => graph) 41 id
  have ok := List.all_eq_true.mp afterReset (_,_) (counted_at_most_once resetsChecked count).1
  simpa [atSwap] using ok
example (raw : Writes n Unit) (run : StackRun raw (fun _ => graph) thread s)
    (event : Nat → E) (position : E → Nat)
    (actual : ∀ t id, (t,id,53) ∈ s.steps → position (event t) = t)
    (emit : (t,owner,53) ∈ s.steps) :
    ∃! pair : Nat × Nat, (swapEvents s pair.1 53 event)[pair.2]? = some (event t) :=
  run.publication_owner raw (fun _ => graph) event position actual emit
private theorem sites : graph.all (fun edge =>
    match edge.2.1 with
    | some .win | some .lose => edge.1 == 34
    | some .release => edge.1 == {bases[0]+12} || edge.1 == {bases[1]+12}
    | none => true) = true := by decide
private theorem returns : states.all (fun s =>
    !(s.1 == {bases[0]+19} || s.1 == {bases[1]+19}) || s.2 == [.release,.win]) = true := by decide
example (run : DispatchWalk graph pc ops) (ret : pc = {bases[0]+19} ∨ pc = {bases[1]+19}) :
    ops = [.release,.win] := by
  have ok := List.all_eq_true.mp returns (pc,ops) (run.in_certificate checked)
  rcases ret with rfl|rfl <;> simpa using ok
example {{Call : Type}} [DecidableEq Call] {{pcs : Call → Nat}} {{events : List (Call × FlagAction)}} (run : DispatchRun (fun _ => graph) pcs byte events) :
    ∃ epoch live history, BusyMachine epoch byte live history ∧
      ∀ id, id ∈ live ↔ invocation id events = [.win] :=
  run.ownership (states:=fun _ => states) (fun _ => checked)
example {{Call : Type}} [DecidableEq Call] (w : Writes n Call)
    (paths : ∀ id, ∃ thread pc next xs, FrameWalk w id thread graph pc next xs ∧
      ∀ i, w.actor i = id → i ∈ xs) :
    ∃ epoch live history, BusyMachine epoch (w.byte (Fin.last n)) live history ∧
      ∀ id, id ∈ live ↔ invocation id (w.log n (Nat.le_refl _)) = [.win] :=
  w.frame_ownership (fun _ => graph) (fun _ => states) (fun _ => checked) paths
example (raw : Writes n Unit) (threads : Nat → StackState n)
    (runs : ∀ t, StackRun raw (fun _ => graph) t (threads t))
    (extent : ∀ i : Fin n, raw.counter.position i.succ < (threads (raw.counter.thread i.succ)).time) :
    let w := raw.withActor (attributed raw threads)
    ∃ epoch live history, BusyMachine epoch (w.byte (Fin.last n)) live history ∧
      ∀ id, id ∈ live ↔ invocation id (w.log n (Nat.le_refl _)) = [.win] :=
  stack_ownership raw (fun _ => graph) threads runs extent (fun _ => states) (fun _ => checked)
"""
    subprocess.run(['lake','env','lean','--stdin'],input=text,text=True,cwd=root/'lean-hw',check=True)


def verify(env,path,imports):
    def output(*args):
        return subprocess.check_output(['xcrun',*args,path],text=True)
    image = env.image
    compact = output('llvm-objdump','--macho','--unwind-info')
    frames = output('llvm-dwarfdump','--eh-frame').split('\n\n')
    fixups = output('dyld_info','-fixups')
    lsda = {int(k,16):int(v,16) for k,v in re.findall(r'function offset=(0x\w+), LSDA offset=(0x\w+)',compact)}
    enc = {int(k,16):int(v,16) for k,v in re.findall(r'function offset=(0x\w+), encoding=(0x\w+)',compact)}
    personality, = [a for n,a in image.symbols if n==b'_rust_eh_personality']
    per, = re.findall(r'personality\[1\]: (0x\w+)',compact)
    ptr = image.base+int(per,16)
    rebases = {(int(a,16),int(b,16)) for a,b in re.findall(r'__got\s+(0x\w+)\s+rebase\s+(0x\w+)',fixups)}
    require((ptr,personality) in rebases,'wrong personality for dispatch unwinding')
    guard, = [a for n,a in image.symbols if b'4pool' in n and b'9PoolGuard' in n and n.endswith(b'4Drop4drop')]
    mutex_drops = [a for n,a in image.symbols if b'4core3ptr9drop_glue' in n and b'5mutex10MutexGuarduEE' in n and n.endswith(b'6slhdsa')]
    abort = env.fun(b'16panic_in_cleanup',b'4core')[0]
    resume, = [a for a,n in imports.items() if n=='__Unwind_Resume']
    # The table format uses unsigned LEB128 for every call-site field.
    from runpy import run_path
    leb = run_path(str(Path(__file__).resolve().parents[1]/'parallel-proof/publication_scalar_panic.py'))['leb']
    def frame_info(pc,end):
        off = pc-image.base
        encoding = enc[off]
        require(encoding>>24==0x53,'missing LSDA, Rust personality or DWARF frame')
        fde, = [i for i,f in enumerate(frames) if re.search(fr'^0*{encoding&0xffffff:x} .* FDE .* pc={pc:x}\.\.\.{end:x}$',f,re.M)]
        frame = frames[fde]
        cie, = re.findall(r'FDE cie=(\w+) pc=',frame)
        common, = [f for f in frames if re.search('^'+cie+r' .* CIE$',f,re.M)]
        at = image.base+lsda[off]
        require(f'Personality Address: {ptr:016x}' in common and f'LSDA Address: {at:016x}' in frame,
                'dispatch FDE disagrees with compact unwind')
        rules = [(int(a,16),b) for a,b in re.findall(r'^  (0x\w+): (CFA=.*)$',frames[fde+1],re.M)]
        return at,rules
    guard_graph = guard_routes(image,frame_info,leb,imports)
    names = [n for n,a in image.symbols if b'4pool7execute' in n and
             (b'13sign_parallel' in n or b'21build_leaves_parallel' in n)]
    require(len(names)==12,'missing signing or tree dispatch unwind frame')
    graphs = set()
    control = None
    for name in names:
        pc,words = image.function(name,b'')
        end = pc+len(words)*4
        at,rules = frame_info(pc,end)
        expected_cfa = 'CFA=W29+16: W19=[CFA-24], W20=[CFA-32], W21=[CFA-40], W22=[CFA-48], W29=[CFA-16], W30=[CFA-8]'
        # All 12 functions use the same fixed frame, verified by the dispatcher replay.
        raw = image.read(b'__gcc_except_tab',at,60)
        require(raw[:2]==b'\xff\x9b','wrong dispatch LSDA encodings')
        types,pos = leb(raw,2,len(raw))
        types += pos
        require(types<=len(raw) and raw[pos]==1,'wrong call-site table encoding')
        size,pos = leb(raw,pos+1,types)
        stop = pos+size
        require(stop+2<=types and raw[stop:stop+2]==b'\x7f\x00' and not any(raw[stop+2:types+1]),
                'unexpected exception action or exception specification')
        table = []
        while pos<stop:
            row = []
            for field in range(4):
                if field==2:
                    pad_offset = pos
                val,pos = leb(raw,pos,stop)
                row.append(val)
            begin,length,landing,action = row
            require(begin%4==length%4==landing%4==0 and 0<length and begin+length<=end-pc and
                    (not table or table[-1][1]<=begin//4),'invalid dispatch call-site interval')
            table.append((begin//4,(begin+length)//4,landing//4,action))
            if control is None and begin<=79*4<begin+length:
                control = at-image.base+pad_offset
        mutex = branch(pc+138*4,words[138])
        require(mutex in mutex_drops,'wrong mutex cleanup routine')
        calls = {i for i,w in enumerate(words) if w>>26==37}
        expected = {62:140,71:135,77:140,79:140,81:0,88:0,103:0,112:0,122:140,125:140,127:140,
                    130:140,138:145,142:145,144:0,145:0}
        require(calls==set(expected),'unclassified dispatch call')
        callback, = [a for n,a in image.symbols if n.startswith(b'__RNCINvNtNt') and
                     name.split(b'5cache')[1].split(b'_Es')[0] in n]
        require(words[13]>>26==5 and branch(pc+13*4,words[13])==callback,'wrong direct tail callback')
        for i,landing in expected.items():
            target = branch(pc+4*i,words[i])
            matches = [(pad,action) for a,b,pad,action in table if a<=i<b]
            require(matches==[(landing,int(landing==145))],'incorrect exceptional dispatch route')
            rule = [v for address,v in rules if address<=pc+4*i][-1]
            require(rule==expected_cfa,'incorrect unwind frame for dispatch call')
            if i in (79,112):
                require(target==callback,'wrong protected or fallback callback')
            if i in (81,142,138,144,145):
                require(target=={81:guard,142:guard,138:mutex,144:resume,145:abort}[i],'incorrect dispatch cleanup callee')
        graphs.add(flag_edges(pc,words,expected,guard_graph))
        pool = KEY+0x3600000
        for pad in (135,140,145):
            exc,poison = blob('original_exception',8),blob('mutex_poison',8)
            s = env.blank(pc+4*pad)
            s.regs.sp,s.regs.x29,s.regs.x21 = STACK-64,STACK-16,pool
            s.regs.x0,s.regs.x20 = exc,poison
            put(s,STACK-56,pool,8)
            def guard_frame(st,event):
                pos = integer(st,getattr(st.inspect,event+'_address'))
                size = getattr(st.inspect,event+'_length')
                require(STACK-64<=pos and pos+size<=STACK,'unwind cleanup escaped its active frame')
            for event in ('mem_read','mem_write'):
                s.inspect.b(event,when=angr.BP_BEFORE,action=lambda st,e=event:guard_frame(st,e))
            seen = []
            for _ in range(12):
                if s.addr in (abort,resume):
                    agrees(s,s.addr==abort,pad==145,'wrong cleanup termination')
                    if s.addr==resume:
                        agrees(s,s.regs.x0,exc,'unwind resumed with a different exception')
                    require(seen==({135:[mutex,guard],140:[guard],145:[]}[pad]),'wrong unwind guard count')
                    break
                if s.addr in (guard,mutex):
                    seen.append(s.addr)
                    if s.addr==guard:
                        agrees(s,s.regs.x0,STACK-56,'unwind dropped the wrong guard')
                        agrees(s,unsigned(s,s.regs.x0),pool,'unwind dropped another pool')
                    else:
                        agrees(s,s.regs.x0,pool+48,'unwind dropped the wrong mutex guard')
                        agrees(s,s.regs.x1,poison,'unwind changed mutex poison state')
                    return_call(s)
                else:
                    require(pc+135*4<=s.addr<end,'unexpected unwind continuation')
                    nx = env.project.factory.successors(s)
                    require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'unresolved unwind cleanup')
                    s = nx.flat_successors[0]
            else:
                raise ValueError('unbounded dispatcher cleanup')
    require(len(graphs)==1,'dispatcher flag graphs differ between specializations')
    root = Path(__file__).resolve().parents[2]
    check_flag_graph(graphs.pop(),root)
    changed = words.copy()
    # On a failed CAS jump directly to the explicit guard drop.
    changed[35] = (changed[35]&~(0x7ffff<<5))|((81-35)<<5)
    try:
        check_flag_graph(flag_edges(pc,changed,expected,guard_graph),root)
    except ValueError as exc:
        if 'dispatcher consumed a nonexistent guard' not in str(exc):
            raise
    else:
        raise ValueError('accepted guard release after a failed CAS')
    # Re-enter the reset after publishing a slot without relinquishing busy.
    changed = words.copy()
    changed[55] = 0x14000000 | ((40-55)&0x3ffffff)
    try:
        check_flag_graph(flag_edges(pc,changed,expected,guard_graph),root)
    except ValueError as exc:
        if 'reset the completion counter twice' not in str(exc):
            raise
    else:
        raise ValueError('accepted repeated reset after slot publication')
    return control
