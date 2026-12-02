"""Check the order of committed chunks along every completing layer visit."""
from image import require


def check_order(code,edges,paths,names,header,advance,loops,transitions):
    wots, = [p for p in paths if code[p].mnemonic=='bl' and
             any(k in names.get(code[p].operands[0].imm,b'') for k in
                 (b'4simd9wots_signK',b'4wots3arm4signK',b'15wots_sign_fusedK'))]
    bulk, = [root for root,(_,_,reg) in transitions.items() if reg is not None]
    rows = {obj.head:obj.back+4 for obj in loops}
    committed = {pc:i for i,pc,_ in transitions.values()}
    pending = [(header,0,None)]
    seen = set()
    completed = set()
    while pending:
        pc,phase,kind = key = pending.pop()
        if key in seen or pc not in paths:
            continue
        seen.add(key)
        if pc==advance:
            require(phase==3,'layer advanced before its WOTS and authentication chunks')
            completed.add(kind)
            continue
        if pc==wots:
            require(phase==0,'repeated WOTS call in one layer')
            phase = 1
        if pc==bulk:
            require(phase==1,'layer bulk append bypassed its WOTS call')
            phase = 2
            destinations = [transitions[bulk][1]]
        elif pc in rows:
            require(phase==2,'authentication run before or duplicated after WOTS append')
            phase,kind = 3,pc
            destinations = [rows[pc]]
        else:
            require(pc not in committed or pc==transitions[bulk][1],
                    'layer reached a signature commit outside its checked append')
            destinations = edges[pc]
        pending.extend((q,phase,kind) for q in destinations)
    require(completed==set(rows),'layer order omitted an authentication branch')
