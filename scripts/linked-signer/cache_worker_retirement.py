"""Bind helper eligibility, callback return/unwind, and retirement to Mach-O code and LSDA."""
import re
import runpy
import subprocess
from capstone import Cs,CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN
from image import require
from pure_sign import import_address


def landing_sites(image,path,pc,words):
    dump = subprocess.check_output(['xcrun','llvm-objdump','--macho','--unwind-info',path],text=True)
    def offset(pattern):
        value, = re.findall(pattern,dump,re.M)
        return int(value,16)
    rel = pc-image.base
    lsda = offset(rf'function offset={rel:#010x}, LSDA offset=(0x\w+)')
    enc = offset(rf'function offset={rel:#010x}, encoding=(0x\w+)')
    require(enc&0x7f000000==0x53000000,'unexpected helper unwind personality or frame')
    personality_slot = image.base+offset(r'personality\[1\]: (0x\w+)')
    fixups = subprocess.check_output(['xcrun','dyld_info','-fixups',path],text=True)
    addr, = [int(target,16) for slot,target in re.findall(r'__got\s+(0x\w+)\s+rebase\s+(0x\w+)',fixups)
             if int(slot,16)==personality_slot]
    require((b'_rust_eh_personality',addr) in image.symbols,'unwind uses a different personality')
    start,size,_ = image.sections[b'__gcc_except_tab']
    data = image.read(b'__gcc_except_tab',image.base+lsda,start+size-image.base-lsda)
    def uleb(pos):
        n = 0
        for j in range(10):
            v = data[pos+j]
            n |= (v&127)<<(7*j)
            if v<128:
                return n,pos+j+1
        raise ValueError('malformed unwind table')
    require(data[:2]==bytes((255,155)),'unexpected LPStart or type table encoding')
    off,p = uleb(2)
    types = p+off
    require(data[p]==1,'unexpected call-site encoding')
    length,p = uleb(p+1)
    end = p+length
    rows = []
    while p<end:
        left,p = uleb(p)
        size,p = uleb(p)
        dst,p = uleb(p)
        action,p = uleb(p)
        require(not rows or rows[-1][1]<=left,'overlapping exception handlers')
        rows.append((left,left+size,dst,action))
    require(p==end and rows[-1][1]<=len(words)*4,'unwind table crosses helper')
    def landing(i):
        matches = [(dst,action) for left,right,dst,action in rows if left<=4*i<right]
        if not matches or matches[0][0]==0:
            return None
        dst,action = matches[0]
        require(dst%4==0 and dst//4<len(words),'unwind landing outside worker')
        return dst//4,action
    for site,pad in ((78,123),(131,138)):
        land,act = landing(site)
        require(land==pad and act>0,'incorrect callback or payload catch destination')
        filter_type,_ = uleb(end+act-1)
        require(filter_type==1 and data[types-4:types]==bytes(4),'worker catch does not select catch-all')
    return landing


def verify(image,path,root):
    pc,words = image.function(b'4pool11worker_loop',b'6slhdsa')
    helpers = dict((a,n) for n,a in image.symbols)
    dis = Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    dis.detail = True
    code = list(dis.disasm(b''.join(w.to_bytes(4,'little') for w in words),pc))
    require(len(code)==len(words),'incomplete worker code')
    land = landing_sites(image,path,pc,words)
    def expect(i,op,ops):
        require((code[i].mnemonic,code[i].op_str)==(op,ops),f'incorrect helper instruction {i}')
    def jump(i,mn,dst):
        require(code[i].mnemonic==mn and code[i].operands[-1].imm==pc+dst*4,'incorrect helper branch')
    for i,mn,ops in [
        (8,'mov','x20, x1'),(9,'mov','x19, x0'),(10,'str','x1, [sp, #0x18]'),
        (14,'mov','x28, #-2'),(17,'mov','w23, #1'),(21,'ldr','x20, [sp, #0x18]'),
        (22,'ldapur','w8, [x20, #0x80]'),(23,'cmp','w8, #2'),
        (29,'ldapur','w9, [x20, #0x80]'),(30,'cmp','w9, #2'),
        (34,'mov','w9, #0'),(35,'add','x10, x20, #0x80'),(36,'casal','w9, w23, [x10]'),
        (37,'cmp','w9, #0'),(39,'cmp','w9, #2'),(50,'ldapur','w8, [x20, #0x80]'),
        (51,'cmp','w8, #1'),(74,'ldrb','w21, [x19, #0x28]'),(75,'cmp','w21, #2'),
        (77,'ldp','x0, x1, [x19, #0x18]'),(81,'stlur','wzr, [x20, #0x80]'),
        (82,'add','x8, x19, #0x50'),(83,'ldaddal','x28, x8, [x8]'),
        (84,'cmp','x8, #4'),(86,'add','x8, x19, #0x79'),(87,'ldarb','w8, [x8]'),
        (126,'add','x8, x19, #0x50'),(127,'ldset','x23, x8, [x8]')]:
        expect(i,mn,ops)
    for i,mn,dst in [(24,'b.eq',74),(31,'b.eq',74),(38,'b.eq',42),(40,'b.ne',29),
                     (41,'b',74),(52,'b.ne',68),(76,'b.eq',154),(79,'tbz',81),
                     (85,'b.hs',21),(88,'cbz',21)]:
        jump(i,mn,dst)
    expect(79,'tbz',f'w21, #0, #{pc+81*4:#x}')
    ajob,runner = image.function(b'4pool14run_worker_job',b'6slhdsa')
    require(runner==[0xaa0003e2,0xaa0103e0,0xd61f0040] and code[78].operands[0].imm==ajob,
            'worker runner does not call the installed function on its data')
    require(helpers[code[80].operands[0].imm].endswith(b'18scrub_worker_stack'),'incorrect scrub callee')
    for i in (123,145):
        require(helpers[code[i].operands[0].imm].endswith(b'12catch_unwind7cleanup'),'incorrect panic cleanup')
    require(code[197].mnemonic=='bl' and code[197].operands[0].imm==import_address(image,path,'__Unwind_Resume'),
            'unexpected unwind resume target')
    edges = {}
    for i,ins in enumerate(code):
        op = ins.mnemonic
        fall = pc+4*(i+1)
        dst = ins.operands[-1].imm if ins.operands else None
        if op=='b':
            ds = [dst]
        elif op.startswith('b.') or op in ('cbnz','cbz','tbnz','tbz'):
            ds = [fall,dst]
        elif op in ('blr','bl'):
            callee = helpers.get(dst,b'') if op=='bl' else b''
            noreturn = any(x in callee for x in (b'9panic_fmt',b'13expect_failed',b'19panic_cannot_unwind',b'16panic_in_cleanup'))
            ds = [] if noreturn or i==197 else [fall]
            if land(i) is not None:
                ds.append(pc+4*land(i)[0])
        elif op=='brk':
            ds = []
        else:
            require(op not in ('br','ret'),'unexpected helper indirect exit')
            ds = [fall]
        edges[ins.address] = list(dict.fromkeys(ds))
    def predecessors(i):
        return {j for j in range(len(code)) if pc+4*i in edges[pc+4*j]}
    for i,j in ((23,22),(24,23),(30,29),(31,30),(37,36),(39,38),(40,39),(41,40),
                (51,50),(52,51),(75,74),(76,75),(77,76),(78,77),(82,81),(83,82),(127,126)):
        require(predecessors(i)=={j},'helper bypasses state/address check')
    # All ways of reaching the normal episode preserve the original pool/slot.
    for i,ins in enumerate(code[:161]):
        for reg in ins.regs_access()[1]:
            r = ins.reg_name(reg).lstrip('wx')
            if r in ('19','20','23','28'):
                require((i,int(r)) in ((8,20),(9,19),(14,28),(17,23),(21,20)),
                        'worker changed slot, pool, failure bit or retirement delta')
    # Make the suffix after a prior retirement an independent starting point.
    # The next retirement must satisfy the same cuts on every loop iteration.
    full_loop = edges.copy()
    start = pc-4
    edges[start] = [pc,pc+84*4]
    edges[pc+83*4] = []
    common = runpy.run_path(str(root/'scripts/check-linked-worker-handshake.py'))
    src = ['import Parallel.CacheArmWorkerPath','open slhdsa.LinkedWorkerCut','set_option maxRecDepth 10000',
           'set_option maxHeartbeats 3000000']
    def cert(name,grants,target,graph=edges):
        g = common['cut_graph'](graph,{(pc+4*i,pc+4*j) for i,j in grants},[pc+4*target])
        src.append(common['certificate'](name,g))
    cert('observedPublishedSlot',[(24,74),(31,74),(40,41),(52,68)],77)
    cert('calledInstalledJob',[(77,78)],83)
    cert('releasedSlotBeforeRetire',[(81,82)],83)
    cert('normalOrMarkedPanic',[(78,79),(127,128)],83)
    # After an LDADDAL the next counter update (LDSET or LDADDAL)
    # requires both another pending-slot observation and another job copy.
    post = dict(edges)
    post[start] = [pc+84*4]
    for label,grants in [('newJobAfterRetire',[(77,78)]),
                         ('newPendingAfterRetire',[(24,74),(31,74),(40,41),(52,68)])]:
        cut = common['cut_graph'](post,{(pc+4*i,pc+4*j) for i,j in grants},[pc+83*4,pc+127*4])
        src.append(common['certificate'](label,cut))
    # Even across callbacks, unwinding, spurious wakes, or repeated polls,
    # a parked recheck following an idle store needs a new successful park.
    recheck = dict(full_loop)
    recheck[start] = [pc,pc+82*4]
    cert('parkedAfterLastIdle',[(38,42)],50,recheck)
    next_copy = dict(full_loop)
    next_copy[start] = [pc+78*4]
    clear_cut = common['cut_graph'](next_copy,{(pc+81*4,pc+82*4)},[pc+i*4 for i in (22,29,36,50,77)])
    src.append(common['certificate']('clearedBeforeNextObservation',clear_cut))
    # Preserve instruction indices so time witnesses refer to the decoded code.
    graph = [(i,(dst-pc)//4) for i in range(len(code)) for dst in full_loop[pc+4*i]]
    def region(cut, starts=(0,84)):
        seen = set(starts)
        pending = list(seen)
        while pending:
            i = pending.pop()
            for dst in full_loop[pc+4*i]:
                j = (dst-pc)//4
                if j not in seen and (i,j) not in cut:
                    require(0<=j<len(code),'worker edge leaves decoded body')
                    seen.add(j)
                    pending.append(j)
        return sorted(seen)
    src.extend(['namespace WorkerWitness','open ParallelCached.ArmWorkerPath',
                f'private def graph : List (Nat × Nat) := {graph}',
                f'private def jobs : List Nat := {region({(77,78)})}',
                f'private def polls : List Nat := {region({(24,74),(31,74),(40,41),(52,68)})}',
                f'private def parks : List Nat := {region({(38,42)},(0,82))}',
                f'private def clears : List Nat := {region({(81,82)},(78,))}',
                f'private def afterCopy : List Nat := {region({(83,84)},(78,))}',
                f'private def afterGrant : List Nat := {region({(83,84)},(41,68,74))}',
                f'private def normal : List Nat := {region({(83,84)},(79,))}',
                '''theorem assignment_clear {read copy decision : Nat} (run : Follows graph pc (copy+1) read) (time : copy < read)
                    (called : pc (copy+1) = 78) (seen : Observation pc read decision) :
                    ∃ t, copy < t ∧ t < read ∧ pc t = 81 :=
                  clear_between (region := clears) run time called seen (by decide) (by decide) (by decide)

                  theorem parked_path (run : Follows graph pc 0 last) (root : pc 0 = 0) (read : pc last = 50) :
                    ∃ cas, cas+2 < last ∧ pc cas = 36 ∧ pc (cas+2) = 38 ∧ pc (cas+3) = 42 ∧
                      ∀ i, cas < i → i < last → pc i ≠ 81 :=
                  park_source (region := parks) run root read
                    (by decide) (by decide) (by decide) (by decide) (by decide)

                  theorem update_path (run : Follows graph pc first last) (span : first ≤ last)
                    (start : pc first = 0 ∨ pc first = 84) (update : pc last = 83 ∨ pc last = 127) :
                    ∃ r d c, first ≤ r ∧ r < d ∧ d < c ∧ c < last ∧ Observation pc r d ∧
                      pc c = 77 ∧ pc (c+1) = 78 :=
                  worker_evidence (jobs := jobs) (polls := polls) run span start update
                    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  theorem from_entry (run : Follows graph pc 0 last) (root : pc 0 = 0)
                      (update : pc last = 83 ∨ pc last = 127) :
                      ∃ r d c, r < d ∧ d < c ∧ c < last ∧ Observation pc r d ∧
                        pc c = 77 ∧ pc (c+1) = 78 ∧ ∀ t < last, pc t = 83 → t < r :=
                    update_assignment (jobs := jobs) (polls := polls) run root update
                      (by decide) (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide) (by decide)
                  theorem unique_assignment (run : Follows graph pc 0 last) (a : Assignment pc last r d c)
                      (b : Assignment pc last s e k) : r = s ∧ d = e ∧ c = k := by
                    apply a.unique run b (copies := afterCopy) (granted := afterGrant)
                      (by decide) (by decide) (by decide) (by decide)
                    · intro x hx
                      simp only [destinations,List.mem_cons,List.not_mem_nil,or_false] at hx
                      rcases hx with rfl|rfl|rfl <;> decide
                    · intro x hx
                      simp only [decisions,List.mem_cons,List.not_mem_nil,or_false] at hx
                      rcases hx with rfl|rfl|rfl|rfl <;> decide

                  theorem panic_retirement (run : Follows graph pc 0 last) (root : pc 0 = 0)
                      (panic : pc mark = 127) (retire : pc last = 83) (later : mark < last)
                      (next : ∀ t, mark ≤ t → t < last → pc t ≠ 83) :
                      ∃ r d c, Assignment pc mark r d c ∧ Assignment pc last r d c ∧ pc (c+2) = 123 ∧
                        ∀ s e k, Assignment pc last s e k → r = s ∧ d = e ∧ c = k := by
                    have prefixPath : Follows graph pc 0 mark := fun t lo hi => run t lo (by omega)
                    obtain ⟨r,d,c,hr,hd,hi,seen,copy,call,fresh⟩ := from_entry run root (.inl retire)
                    have b : Assignment pc last r d c := ⟨hr,hd,hi,seen,copy,call,fresh⟩
                    obtain ⟨s,e,k,hs,he,hk,seen',copy',call',fresh'⟩ := from_entry prefixPath root (.inr panic)
                    have a : Assignment pc mark s e k := ⟨hs,he,hk,seen',copy',call',fresh'⟩
                    obtain ⟨rfl,rfl,rfl⟩ := unique_assignment run b (a.next_retirement later next)
                    exact ⟨_,_,_,a,b,a.unwound prefixPath panic (normal := normal)
                      (by decide) (by decide) (by decide) (by decide),fun _ _ _ => unique_assignment run b⟩
                end WorkerWitness'''])
    subprocess.run(['lake','env','lean','--stdin'],cwd=root/'lean-hw',input='\n'.join(src),text=True,check=True)
