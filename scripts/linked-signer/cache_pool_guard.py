"""Certify the acquire and release cuts of the actual linked cached pool destructor."""
import runpy
import subprocess
from capstone import Cs,CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN
from image import require


def decode_guard(image):
    name, = [n for n,_ in image.symbols if b'4pool' in n and b'9PoolGuard' in n and n.endswith(b'4Drop4drop')]
    pc,words = image.function(name,b'')
    decoder = Cs(CS_ARCH_ARM64,CS_MODE_LITTLE_ENDIAN)
    decoder.detail = True
    code = list(decoder.disasm(b''.join(w.to_bytes(4,'little') for w in words),pc))
    require(len(code)==len(words),'incomplete guard disassembly')
    primitives = dict((a,n) for n,a in image.symbols)
    def expect(i,mn,ops):
        require((code[i].mnemonic,code[i].op_str)==(mn,ops),f'wrong guard operation at {i}')
    def target(i):
        return code[i].operands[-1].imm
    def jump(i,mn,dst):
        require(code[i].mnemonic==mn and target(i)==pc+4*dst,'wrong pool guard branch')
    def uniquely_reached(i,preds):
        incoming = {j for j in range(len(code)) if pc+4*i in edges[pc+4*j]}
        require(incoming==set(preds),'unchecked entry into pool guard decision')
    # A returning callee preserves x22. No local instruction may replace the
    # borrowed pool before its acquire and release operations.
    expect(6,'ldr','x22, [x0]')
    for i,ins in enumerate(code[:117]):
        if i not in (6,16):
            require(not any(ins.reg_name(r) in ('x22','w22') for r in ins.regs_access()[1]),
                    'pool register overwritten')
    for i in (7,29,88):
        expect(i,'ldapur','x8, [x22, #0x50]')
        expect(i+1,'cmp','x8, #2')
        require(words[i]==0xd94502c8,'counter observation is not a 64-bit acquire')
    jump(9,'b.hs',20)
    jump(31,'b.lo',10)
    jump(90,'b.hs',32)
    jump(91,'b',10)
    expect(10,'mov','w9, #2')
    expect(11,'strb','w9, [x22, #0x28]')
    expect(12,'stlurb','wzr, [x22, #0x78]')
    require(words[12]==0x190782df,'wrong busy release')
    jump(13,'cbnz',103)
    require(code[13].op_str.startswith('x8,'),'wrong helper-panic flag')
    jump(107,'b.eq',110)
    jump(109,'cbz',14)
    require(code[109].op_str.startswith('w0,') and primitives[target(108)].endswith(b'17is_zero_slow_path'),
            'wrong panic query before suppression')
    edges = {}
    for i,ins in enumerate(code):
        op = ins.mnemonic
        next_pc = ins.address+4
        if op=='b':
            nxt = [target(i)]
        elif op.startswith('b.') or op in ('cbnz','cbz','tbnz','tbz'):
            nxt = [target(i),next_pc]
        elif op=='bl':
            callee = primitives.get(target(i),b'')
            noreturn = any(x in callee for x in (b'9panic_fmt',b'panic_in_cleanup'))
            nxt = [] if noreturn else [next_pc]
        elif op in ('ret','brk'):
            nxt = []
        else:
            require(not ins.mnemonic.startswith(('br','blr','ret')),'unknown guard control transfer')
            nxt = [next_pc]
        edges[ins.address] = nxt
    require([i for i,ins in enumerate(code) if ins.mnemonic=='ret']==[19],'alternate guard return')
    for i,preds in ((7,[6]),(8,[7]),(9,[8]),(10,[9,31,91]),(11,[10]),(12,[11]),(13,[12]),
                    (14,[13,109]),(15,[14]),(16,[15]),(17,[16]),(18,[17]),(19,[18]),
                    (30,[29]),(31,[30]),(89,[88]),(90,[89]),(91,[90]),(109,[108])):
        uniquely_reached(i,preds)
    return pc,code,edges


def verify(image,root):
    pc,code,edges = decode_guard(image)
    graph = runpy.run_path(str(root/'scripts/check-linked-worker-handshake.py'))
    def cert(label,grants,sinks,graph_edges=edges):
        grants = {(pc+4*a,pc+4*b) for a,b in grants}
        return graph['certificate'](label,graph['cut_graph'](graph_edges,grants,[pc+4*j for j in sinks]))
    source = ['import Parallel.LinkedWorkerCut','open slhdsa.LinkedWorkerCut','set_option maxRecDepth 10000',
              'set_option maxHeartbeats 3000000']
    source.append(cert('observedLow',[(9,10),(31,10),(90,91)],[11,12,19]))
    source.append(cert('clearedBeforeRelease',[(11,12)],[19]))
    source.append(cert('releasedBeforeReturn',[(12,13)],[19]))
    # Each invocation consumes its guard exactly once on normal return, and
    # never twice on any prefix (including failure after clearing busy).
    graph_edges = [(a,b) for a,dests in edges.items() for b in dests]
    states,todo = set(),[(pc,0)]
    while todo:
        at,count = todo.pop()
        if (at,count) in states:
            continue
        require(count<=1,'pool guard released busy twice')
        states.add((at,count))
        todo.extend((dst,count+int(at==pc+12*4)) for dst in edges[at])
    def pairs(values):
        return '['+','.join(f'({a},{b})' for a,b in values)+']'
    source.extend([f'private def guardEdges : List (Nat × Nat) := {pairs(graph_edges)}',
        f'private def guardStates : List (Nat × Nat) := {pairs(sorted(states))}',
        f'private theorem guardChecked : countCertificate guardEdges guardStates {pc+12*4} {pc} = true := by decide',
        f'theorem guardAtMostOnce (run : Counted guardEdges {pc+12*4} {pc} ip n) : n ≤ 1 := (counted_at_most_once guardChecked run).2',
        f'theorem guardExactlyOnce (run : Counted guardEdges {pc+12*4} {pc} {pc+19*4} n) : n = 1 := by',
        '  have member := (counted_at_most_once guardChecked run).1',
        '  have bound := (counted_at_most_once guardChecked run).2',
        '  have nonzero : n ≠ 0 := by',
        '    intro eq',
        '    subst n',
        f'    exact (by decide : ({pc+19*4},0) ∉ guardStates) member',
        '  omega'])
    normal = edges.copy()
    # Without an existing panic the std query returns true, so the helper
    # panic path invokes panic_fmt. A normally returning call must observe zero.
    normal[pc+109*4] = [pc+110*4]
    source.append(cert('zeroOnNormalExit',[(13,14)],[19],normal))
    subprocess.run(['lake','env','lean','--stdin'],input='\n'.join(source),text=True,cwd=root/'lean-hw',check=True)
