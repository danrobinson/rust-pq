"""Record incoming register and stack bytes read before definition on a WOTS tail path."""
from wots_chains import STACK,agrees,angr,c,integer


def trace_reads(s, stack_top=STACK):
    incoming = set()
    token = object()
    s.globals['trace_tail'] = token
    s.globals['defined'] = frozenset()
    for space in ('reg','mem'):
        for direction in ('read','write'):
            event = space+'_'+direction
            def trace(st,e=event,space=space,direction=direction):
                if st.globals['trace_tail'] is not token:
                    return
                pos = getattr(st.inspect,e+('_offset' if space=='reg' else '_address'))
                if not isinstance(pos,int) and pos.symbolic:
                    return  # Indexed external objects are checked by the batch replay.
                at = integer(st,pos)
                size = getattr(st.inspect,e+'_length')
                if size is None:
                    size = getattr(st.inspect,e+'_expr').size()//8
                end = at+integer(st,size)
                if space=='mem':
                    at,end = max(at,stack_top-4096),min(end,stack_top)
                keys = {(space,i) for i in range(at,end)}
                if direction=='write':
                    st.globals['defined'] |= keys
                else:
                    incoming.update(keys-st.globals['defined'])
            s.inspect.b(event,when=angr.BP_BEFORE,action=trace)
    return incoming


def check_backedge(st,template,live,mutable,replacements=None):
    checks = []
    for space,at in sorted(live-mutable):
        def byte(t):
            obj = t.memory if space=='mem' else t.registers
            return obj.load(at,1,inspect=False)
        expected = byte(template)
        if replacements:
            expected = c.replace_dict(expected,replacements)
        actual = byte(st)
        if not c.is_true(c.simplify(actual==expected)):
            checks.append((space,at,actual,expected))
    if checks and st.solver.satisfiable(extra_constraints=[c.Or(*(a!=b for _,_,a,b in checks))]):
        for space,at,actual,expected in checks:
            agrees(st,actual,expected,f'loop backedge lost live {space} byte {at:#x}')
