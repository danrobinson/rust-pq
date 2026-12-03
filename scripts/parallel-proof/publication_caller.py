"""Track the initializer's option image through native caller control flow."""

import re
import runpy
from collections import deque
from pathlib import Path


SCALAR_CLAIM = runpy.run_path(str(Path(__file__).with_name('publication_scalar_claim.py')))


SHA2_CLAIM = runpy.run_path(str(Path(__file__).with_name('publication_sha2_claim.py')))


def update(state, register, value):
    if register is None:
        return
    if value is None:
        state.pop(register,None)
    else:
        state[register] = value


def shifted(state, register, delta):
    value = state.get(register)
    return None if value is None else value+delta


def forget_tags(state):
    for key in [key for key in state if isinstance(key,tuple) and key[0]=='tag']:
        del state[key]


def clear_call_image(state):
    forget_tags(state)
    state.pop('writes',None)


def record_write(state,start,end):
    # The footprint is a union of sorted, disjoint half-open intervals.
    combined = []
    for lo,hi in sorted((*state.get('writes',()),(start,end))):
        if combined and lo<=combined[-1][1]:
            lo,previous = combined.pop()
            hi = max(hi,previous)
        combined.append((lo,hi))
    state['writes'] = tuple(combined)


def join(previous, incoming):
    shared = {key:value for key,value in previous.items() if key!='writes' and incoming.get(key)==value}
    overlap = tuple((max(lo,other_lo),min(hi,other_hi))
                    for lo,hi in previous.get('writes',())
                    for other_lo,other_hi in incoming.get('writes',())
                    if max(lo,other_lo)<min(hi,other_hi))
    if overlap:
        shared['writes'] = overlap
    return shared


def trim_stack(state,sp):
    live = () if sp is None else tuple(
        (max(lo,sp),min(hi,0)) for lo,hi in state.get('writes',()) if max(lo,sp)<min(hi,0))
    update(state,'writes',live or None)
    for key in [key for key in state if isinstance(key,int) or isinstance(key,tuple) and key[0]=='tag']:
        address,size = (key,8) if isinstance(key,int) else (key[1],1)
        if sp is None or not sp<=address<=-size:
            del state[key]


def invalidate_spills(state,bounds,size):
    if bounds is None:
        return  # Unresolved stores exclude the compiler-private spill slots.
    lo,hi = bounds
    for key in [key for key in state if isinstance(key,int) and (hi is None or key<hi+size and lo<key+8)]:
        del state[key]


def store(state,bounds,size,value=None,order='little',definite=True):
    if bounds is None:
        forget_tags(state)
        return
    lo,hi = bounds
    if hi is None:
        forget_tags(state)
        return
    for key in [key for key in state if isinstance(key,tuple) and key[0]=='tag' and lo<=key[1]<hi+size]:
        del state[key]
    if lo==hi and definite:
        record_write(state,lo,lo+size)
    if lo==hi and value is not None:
        octets = (value%(1<<(8*size))).to_bytes(size,order)
        state.update({('tag',lo+i):1 for i,byte in enumerate(octets) if byte==1})


def exact_address(address):
    return (address,address) if address is not None else None


def forget_register(state,register):
    update(state,register,None)
    state.pop(('immediate',register),None)
    state.pop(('lowbyte',register),None)


INTEL_REGISTER = re.compile(r'%(r(?:1[0-5]|[8-9])(?:[dwb])?|[er]?(?:[abcd]x|[sd]i|[sb]p)|[abcd][lh]|[sd]il|[sb]pl)$')


def intel_register(operand):
    if not INTEL_REGISTER.fullmatch(operand):
        return None
    name = operand[1:]
    if name.startswith('r') and name[1:].rstrip('dwb').isdigit():
        return name.rstrip('dwb')
    if name[0] in 're':
        name = name[1:]
    if name in ('al','ah','bl','bh','cl','ch','dl','dh'):
        return name[0]+'x'
    return name[:2]


def intel_address(operand,state):
    match = re.fullmatch(r'(-?0x[0-9a-f]+)?\((%\w+)\)',operand)
    if match:
        return shifted(state,intel_register(match[2]),int(match[1],0) if match[1] else 0)


def intel_store_bounds(operand,state):
    address = intel_address(operand,state)
    if address is not None:
        return exact_address(address)
    registers = [intel_register(match) for match in re.findall(r'%\w+',operand)]
    if any(register in state for register in registers):
        return (0,None)


INTEL_STORES = {
    'movb':1,'movw':2,'movl':4,'movq':8,'movd':4,'movsd':8,
    'movaps':16,'movups':16,'movdqa':16,'movdqu':16,
    'xaddq':8,'xaddl':4,
}
INTEL_STORE_SIZE = {'b':1,'w':2,'l':4,'q':8}


def intel_immediate(operand,state,size):
    if operand.startswith('$'):
        return int(operand[1:],0)
    reg = intel_register(operand)
    value = state.get(('immediate',reg))
    if operand in ('%ah','%bh','%ch','%dh'):
        return None if value is None else value>>8
    if value is None and size==1:
        return state.get(('lowbyte',reg))
    return value


def intel_step(obj,nxt,op,args,state,relocations):
    size = obj.pointer
    if op in ('pushq','pushl','popq','popl'):
        update(state,'sp',shifted(state,'sp',-size if op.startswith('push') else size))
        if op.startswith('pop'):
            forget_register(state,intel_register(args[0]))
        else:
            store(state,exact_address(state.get('sp')),size)
        return
    if op in ('callq','calll'):
        if size==4 and args==[hex(nxt)] and not relocations:
            update(state,'sp',shifted(state,'sp',-size))
            store(state,exact_address(state.get('sp')),size)
        else:
            clear_call_image(state)
            clobbered = ('ax','cx','dx') if size==4 else ('ax','cx','dx','r8','r9','r10','r11')
            if size==8 and not obj.windows:
                clobbered += ('di','si')
            for register in clobbered:
                forget_register(state,register)
        return
    if (op.startswith(('j','nop')) or op in ('cmpb','cmpw','cmpl','cmpq','testb','testw','testl','testq',
                                            'lock','ud2','retq','retl','int3')):
        return
    if not args:
        raise ValueError(f'unmodeled Intel caller instruction {op}')
    dest = intel_register(args[-1])
    immediate = lowbyte = None
    if '(' in args[-1]:
        count = INTEL_STORES.get(op)
        if op[:-1] in ('inc','dec','xor','add','sub','and','or','shl','shr','rol','ror'):
            count = INTEL_STORE_SIZE[op[-1]]
        bounds = intel_store_bounds(args[-1],state)
        if bounds is None:
            forget_tags(state)
        else:
            if count is None:
                raise ValueError(f'unmodeled Intel stack store {op}')
            val = intel_immediate(args[0],state,count) if op in ('movb','movw','movl','movq') and not relocations else None
            store(state,bounds,count,val)
    elif op in ('movb','movw','movl','movq') and not relocations:
        count = INTEL_STORES[op]
        val = intel_immediate(args[0],state,count)
        if val is not None and args[-1] not in ('%ah','%bh','%ch','%dh'):
            lowbyte = val%256
            if count>=4:
                immediate = val%(1<<(8*count))
    ptr_suffix = 'q' if size==8 else 'l'
    if op=='mov'+ptr_suffix and not relocations:
        result = state.get(intel_register(args[0]))
    elif op=='lea'+ptr_suffix and not relocations:
        result = intel_address(args[0],state)
    elif op in ('add'+ptr_suffix,'sub'+ptr_suffix) and args[0].startswith('$') and not relocations:
        delta = int(args[0][1:],0)
        result = shifted(state,dest,delta if op.startswith('add') else -delta)
    elif (op.startswith(('mov','cmov','lea','add','sub','and','or','xor','imul','inc','dec','sh','rol','ror','sbb',
                         'padd','pinsr','ps','punpck','pxor','unpck'))
          or op in ('xaddq','xaddl')):
        result = None
    else:
        raise ValueError(f'unmodeled Intel caller instruction {op}')
    update(state,dest,result)
    if dest is not None:
        update(state,('immediate',dest),immediate)
        update(state,('lowbyte',dest),lowbyte)
    if op in ('xaddq','xaddl'):
        forget_register(state,intel_register(args[0]))


def arm_register(operand):
    if re.fullmatch(r'[xw]\d+',operand):
        return 'x'+operand[1:]
    return 'sp' if operand in ('sp','wsp') else None


def arm_immediate(operand,state):
    if operand.startswith('#'):
        return int(operand[1:],0)
    return 0 if operand in ('wzr','xzr') else state.get(('immediate',arm_register(operand)))


def arm_store(op,args,state,bounds):
    kind = {'strb':1,'sturb':1,'strh':2,'sturh':2}
    if op not in ('stp','str','stur',*kind):
        raise ValueError(f'unmodeled Arm caller store {op}')
    regs = args[:2] if op=='stp' else args[:1]
    for reg in regs:
        count = kind.get(op,{'b':1,'h':2,'s':4,'w':4,'d':8,'x':8,'q':16}[reg[0]])
        store(state,bounds,count,arm_immediate(reg,state))
        invalidate_spills(state,bounds,count)
        if op in ('stp','str','stur') and reg.startswith('x') and bounds and bounds[0]==bounds[1]:
            update(state,bounds[0],state.get(arm_register(reg)))
        if bounds and bounds[1] is not None:
            bounds = bounds[0]+count,bounds[1]+count


def arm_step(op,args,state,relocations):
    if op in ('bl','blr'):
        clear_call_image(state)
        for register in (*(f'x{i}' for i in range(19)),'x30'):
            forget_register(state,register)
        return
    if op in ('cmp','tst','nop','ret') or op.startswith(('b.','cb','tb')) or op=='b':
        return
    load_address = None
    for i,operand in enumerate(args):
        if operand.startswith('['):
            base = re.match(r'\[(\w+)',operand)[1]
            mode = re.fullmatch(r'\[\w+(?:, (#-?0x[0-9a-f]+))?\]!?',operand)
            at = shifted(state,base,int(mode[1][1:],0) if mode and mode[1] else 0)
            bounds = exact_address(at) if mode else (0,None) if base in state else None
            if op.startswith('st'):
                arm_store(op,args,state,bounds)
            elif op.startswith('ldadd'):
                count = 4 if args[0].startswith('w') else 8
                store(state,bounds,count)
                invalidate_spills(state,bounds,count)
            elif op in ('ldr','ldur','ldp') and mode and not relocations:
                load_address = at
            if operand.endswith('!') or i+1<len(args):
                displacement = mode[1] if operand.endswith('!') else args[i+1]
                update(state,base,shifted(state,base,int(displacement[1:],0)))
            break
    if op.startswith('st'):
        return
    if not args:
        raise ValueError(f'unmodeled Arm caller instruction {op}')
    if '.' in op or op.startswith(('ld1','fmov')):
        # SIMD source/destination spelling is explicit, including FMOV into a GPR.
        forget_register(state,arm_register(args[0]))
        return
    dest = arm_register(args[0])
    if op in ('ldr','ldur','ldp') and args[0].startswith('x'):
        result = state.get(load_address)
    elif (op in ('add','sub') and len(args)==3 and args[2].startswith('#') and
            not args[0].startswith('w') and not relocations):
        delta = int(args[2][1:],0)
        result = shifted(state,args[1],delta if op=='add' else -delta)
    elif op=='mov' and not args[0].startswith('w') and not relocations:
        result = state.get(args[1])
    elif op=='orr' and args[0].startswith('x') and args[2].startswith('#') and not relocations:
        mask = int(args[2][1:],0)
        offset = state.get(args[1])
        # The entry stack address is 16-byte aligned, so a mask in its
        # low four bits acts on the relative offset without knowing the base.
        result = offset|mask if offset is not None and 0<=mask<16 else None
    elif (op in ('add','sub','mov','adds','subs','and','ands','orr','eor','adr','adrp','cinc','csel',
                 'lsl','lsr','asr','madd','mul','movk','neg','ubfx','sxtw','uxtw','bic','ubfiz')
          or op.startswith(('ld','fmov'))):
        result = None
    else:
        raise ValueError(f'unmodeled Arm caller instruction {op}')
    immediate = arm_immediate(args[1],state) if op=='mov' and not relocations else None
    update(state,dest,result)
    if dest is not None:
        if immediate is not None and args[0].startswith('w'):
            immediate %= 1<<32
        update(state,('immediate',dest),immediate)
    if op in ('ldp','ldadd','ldadda','ldaddal','ldaddl'):
        second = arm_register(args[1])
        forget_register(state,second)
        if op=='ldp' and args[1].startswith('x') and load_address is not None:
            update(state,second,state.get(load_address+8))


def power_address(operand,state):
    match = re.fullmatch(r'(-?\d+)\((\d+)\)',operand)
    return shifted(state,match[2],int(match[1])) if match else None


def power_assign(state,register,pointer=None,integer=None,shift=None):
    if state.get(('compare',), (None,None))[0]==register:
        del state[('compare',)]
    for key in [k for k,v in state.items() if isinstance(k,tuple) and k[0]=='shift' and v[0]==register]:
        del state[key]
    update(state,register,pointer)
    update(state,('integer',register),integer)
    update(state,('shift',register),shift)


def power_store_range(op,args,state):
    if op not in ('stdx','stdcx.','stvx'):
        at = power_address(args[1],state)
        return None if at is None else (at,at)
    ra,rb = args[1:]
    left,right = state.get(ra) if ra!='0' else None,state.get(rb)
    if left is None and right is None:
        return None
    if left is not None and right is not None:
        return left,None
    relative = left if left is not None else right
    index = state.get(('integer',rb if left is not None else ra))
    if ra=='0':
        index = (0,0)
    if index is None:
        return relative,None
    lo,hi = relative+index[0],relative+index[1]
    return (lo&~15,hi&~15) if op=='stvx' else (lo,hi)


def power_step(op,args,state,relocations):
    if op=='bl':
        clear_call_image(state)
        for register in ('0',*(str(i) for i in range(3,13))):
            power_assign(state,register)
        state.pop(('compare',),None)
        return
    if op.startswith(('cmp','andi.','mtocrf')) or op=='stdcx.':
        state.pop(('compare',),None)
    if op=='cmpldi' and len(args)==2:
        state[('compare',)] = args[0],int(args[1])
        return
    if op.startswith(('b','cmp','mt')) or op in ('isync','nop','lwsync'):
        return
    if op in ('std','stdu','stw','stb','sth','stdx','stvx','stdcx.'):
        length = {'std':8,'stdu':8,'stw':4,'stb':1,'sth':2,'stdx':8,'stvx':16,'stdcx.':8}[op]
        bounds = power_store_range(op,args,state)
        if bounds is None:
            # Non-stack stores address the live jobs, cells or atomic counter.
            forget_tags(state)
            return
        lo,_ = bounds
        integer = state.get(('integer',args[0]))
        known = integer[0] if integer and integer[0]==integer[1] else None
        store(state,bounds,length,known if op in ('std','stw','sth','stb','stdx') else None,'big',op!='stdcx.')
        invalidate_spills(state,bounds,length)
        if op=='std':
            update(state,lo,state.get(args[0]))
        if op=='stdu':
            power_assign(state,re.search(r'\((\d+)\)',args[1])[1],pointer=lo)
        return
    integer = shift = None
    if op=='ld':
        result = state.get(power_address(args[1],state))
    elif op=='addi' and args[1]!='0' and not relocations:
        delta = int(args[2])
        result = shifted(state,args[1],delta)
        src = state.get(('integer',args[1]))
        if src is not None and 0<=src[0]+delta<=src[1]+delta<1<<64:
            integer = src[0]+delta,src[1]+delta
    elif op=='li':
        result = None
        integer = (int(args[1])%(1<<64),)*2
    elif op=='mr':
        result = state.get(args[1])
        integer = state.get(('integer',args[1]))
    elif op=='rldicl' and args[2:]==['61','3']:
        result = None
        lo,hi = state.get(('integer',args[1]),(0,(1<<64)-1))
        integer = lo>>3,hi>>3
        if args[0]!=args[1]:
            shift = args[1],3
    elif op=='sldi':
        result = None
        src = state.get(('integer',args[1]))
        bits = int(args[2])
        if src is not None and src[1] < 1<<(64-bits):
            integer = src[0]<<bits,src[1]<<bits
    elif op in ('add','addi','addis','andi.','clrldi','clrlwi','mfcr','mflr','mulld','mulli','rldic','rldicl',
                'rlwinm','sld','sldi','slw','srd','srw','srwi','sub','xor','xori','extsw','extrdi') or op.startswith(('ld','lw','lb','lh')):
        result = None
    elif op.startswith(('v','lv')):
        return
    else:
        raise ValueError(f'unmodeled PowerPC64 caller instruction {op}')
    power_assign(state,args[0],result,integer,shift)
    if op in ('ldux','lwzux'):
        power_assign(state,args[1])


def power_edge(state,op,args,successor_index):
    compare = state.get(('compare',))
    if not compare or op not in ('bt','bt-','bt+','bf','bf-','bf+') or args[0]!='1':
        return state
    register,limit = compare
    lo,hi = state.get(('integer',register),(0,(1<<64)-1))
    greater = (successor_index==0)==op.startswith('bt')
    lo,hi = (max(lo,limit+1),hi) if greater else (lo,min(hi,limit))
    if lo>hi:
        # Preserve the overapproximation when a branch is impossible.
        return state
    refined = dict(state)
    refined[('integer',register)] = lo,hi
    for key,relation in state.items():
        if isinstance(key,tuple) and key[0]=='shift' and relation[0]==register:
            refined[('integer',key[1])] = lo>>relation[1],hi>>relation[1]
    return refined


def successors(obj,pc,nxt,op,args,relocations):
    if op in ('ret','retq','retl','blr','ud2','int3','brk','trap'):
        return ()
    if op in ('bl','calll','callq') and any(re.search(
            r'4core(?:9panicking18panic_bounds_check|6result13unwrap_failed)',ref.symbol)
            for _,ref in relocations):
        return ()
    if obj.arm:
        branch = op=='b' or op.startswith(('b.','cb','tb'))
        indirect = op in ('br','braa','brab')
        unconditional = op=='b'
    elif obj.order=='big':
        branch = op=='b' or op in ('bt','bf','bt-','bf-','bt+','bf+','bdnz','bdz')
        indirect = op in ('bctr','bctar','bclr')
        unconditional = op=='b'
        if op.startswith('b') and not (branch or indirect or op=='bl'):
            raise ValueError(f'unmodeled PowerPC64 branch at {pc:#x}: {op}')
    else:
        branch = op.startswith('j')
        indirect = branch and args[0].startswith('*')
        unconditional = op in ('jmp','jmpq','jmpl')
    if indirect:
        raise ValueError(f'indirect branch in cached setter caller at {pc:#x}')
    if not branch:
        return (nxt,)
    if relocations:
        if unconditional:
            return ()
        raise ValueError(f'relocated conditional branch in cached setter caller at {pc:#x}')
    target = int(args[-1],0)
    return (target,) if unconditional else (target,nxt)


def check(obj,number,code,sites,width,*,scalar_worker=False,shake=False,wide_sha2=False):
    if not sites:
        return
    pcs = sorted(code)
    following = dict(zip(pcs,pcs[1:]+[None]))
    stack = '1' if obj.order=='big' else 'sp'
    argument = 'x1' if obj.arm else '4' if obj.order=='big' else 'dx' if obj.windows or obj.pointer==4 else 'si'
    states = {pcs[0]: {stack: 0}}
    if scalar_worker:
        initial = '3' if obj.order=='big' else 'cx'
        states[pcs[0]][SCALAR_CLAIM['register_key'](initial)] = 'capture'
    if wide_sha2:
        first = 'x0' if obj.arm else 'cx' if obj.windows else 'di'
        states[pcs[0]][SHA2_CLAIM['reg'](first)] = 'capture'
    pending = deque(states)
    while pending:
        pc = pending.popleft()
        state = dict(states[pc])
        op,args = code[pc]
        nxt = following[pc]
        refs = obj.code_relocations(number,pc,nxt or pc+4)
        following_pcs = successors(obj,pc,nxt,op,args,refs)
        if not following_pcs:
            continue
        if wide_sha2:
            SHA2_CLAIM['step'](globals(),obj,op,args,state,refs)
        if scalar_worker:
            step = 'power_step' if obj.order=='big' else 'intel_step'
            SCALAR_CLAIM[step](globals(),nxt,op,args,state,refs)
        if obj.arm:
            if op=='bl' and (not refs or any('OUTLINED_FUNCTION' in ref.symbol for _,ref in refs)):
                raise ValueError('native caller uses a non-ABI Arm subroutine')
            arm_step(op,args,state,refs)
        elif obj.order=='big':
            power_step(op,args,state,refs)
        else:
            intel_step(obj,nxt,op,args,state,refs)
        trim_stack(state,state.get(stack))
        if wide_sha2:
            SHA2_CLAIM['trim'](state)
        if scalar_worker:
            SCALAR_CLAIM['trim'](state,state.get(stack),obj.pointer)
        for index,successor in enumerate(following_pcs):
            if successor not in code:
                raise ValueError(f'native setter caller leaves its body at {pc:#x}: {op} {args} -> {successor}')
            edge = power_edge(state,op,args,index) if obj.order=='big' else state
            previous = states.get(successor)
            shared = edge if previous is None else join(previous,edge)
            if previous != shared:
                states[successor] = shared
                pending.append(successor)
    if scalar_worker:
        SCALAR_CLAIM['check'](obj,number,code,states,successors,width,sites,shake=shake)
    if wide_sha2:
        SHA2_CLAIM['check'](globals(),obj,number,code,states)
    for pc in sites:
        state = states.get(pc,{})
        begin, option = state.get(stack),state.get(argument)
        floor = 32 if obj.windows else 112 if obj.order=='big' else 0
        if begin is None or option is None or not begin+floor <= option <= -width-1:
            raise ValueError(f'cached initializer Option is not inside the live native frame at {pc:#x}')
        entry_alignment = 0 if obj.arm or obj.order=='big' else 16-obj.pointer
        if (entry_alignment+begin)%16:
            raise ValueError(f'cached initializer is called with a misaligned native stack at {pc:#x}')
        if state.get(('tag',option))!=1:
            raise ValueError(f'cached initializer Option tag is not proven present at {pc:#x}')
        if not any(lo<=option+1 and option+1+width<=hi for lo,hi in state.get('writes',())):
            raise ValueError(f'cached initializer digest is not fully written in its native option at {pc:#x}')
