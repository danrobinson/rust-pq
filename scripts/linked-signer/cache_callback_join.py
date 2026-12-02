"""Follow exhausted callbacks to helper retirement and the caller's uncontended guard return."""
from dataclasses import dataclass

from wots_chains import STACK,agrees,angr,blob,c,integer,put,require,unsigned


@dataclass(frozen=True)
class Retirement:
    site: int
    address: int
    value: object
    old: object
    slot: int
    idle: object

    def apply(self,t):
        agrees(t,unsigned(t,self.slot,4),2,'helper slot changed before idle release')
        agrees(t,unsigned(t,self.address),self.old,'guard counter differs from retirement input')
        t.memory.store(self.slot,self.idle,endness='Iend_LE',inspect=False)
        t.memory.store(self.address,self.value,endness='Iend_LE',inspect=False)


def next_instruction(env,t):
    nx = env.project.factory.successors(t,num_inst=1)
    require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'ambiguous callback return instruction')
    return nx.flat_successors[0]


def check_scrub_loop(env):
    """Check the measured store and increment for an arbitrary iteration before batching zeroes."""
    pc,words = env.image.function(b'4pool18scrub_worker_stack',b'6slhdsa')
    # STR XZR,[X8,X9]; ADD X9,X9,#8; CMP X9,#65536; B.NE to STR.
    require(words[8:12]==[0xf829691f,0x91002129,0xf140413f,0x54ffffa1],
            'incorrect scrub zero-store loop')
    s = env.blank(pc+32)
    index = blob('scrub_word_index',8)
    floor = STACK-65536-16
    s.add_constraints(c.ULT(index,8192))
    s.regs.sp,s.regs.x8,s.regs.x9 = floor,floor,index*8
    s.globals['scrub_writes'] = 0
    def store(st):
        agrees(st,st.inspect.mem_write_address,floor+index*8,'scrub store address')
        agrees(st,st.inspect.mem_write_expr,0,'scrub store value')
        require(integer(st,st.inspect.mem_write_length)==8,'scrub store width')
        st.globals['scrub_writes'] += 1
        st.inspect.mem_write_address = c.BVV(floor,64)
    s.inspect.b('mem_write',when=angr.BP_BEFORE,action=store)
    nx = env.project.factory.successors(s)
    require(not nx.unconstrained_successors and {k.addr for k in nx.flat_successors}=={pc+32,pc+48},
            'missing scrub loop edge')
    for k in nx.flat_successors:
        require(k.globals['scrub_writes']==1,'scrub did not zero exactly one word')
        agrees(k,k.regs.x8,floor,'scrub loop lost scratch base')
        agrees(k,k.regs.x9,(index+1)*8,'scrub loop skipped a word')
        agrees(k,index==8191,k.addr==pc+48,'scrub exited at the wrong iteration')
    domain = c.Or(*(c.And(*k.solver.constraints) for k in nx.flat_successors))
    require(not s.solver.satisfiable(extra_constraints=[~domain]),'scrub loop restricted admissible index')
    return pc


def scrub_return(env,t,pc):
    require(t.addr==pc,'helper called another stack scrubber')
    sp,lr = integer(t,t.regs.sp),integer(t,t.regs.lr)
    for _ in range(72):
        if t.addr==pc+32:
            break
        require(pc<=t.addr<pc+32,'scrub prologue escaped its page probe')
        t = next_instruction(env,t)
    require(t.addr==pc+32,'scrub skipped its verified loop')
    floor = sp-16-65536
    agrees(t,t.regs.sp,floor,'scrub stack reservation')
    agrees(t,t.regs.x8,floor,'scrub write base')
    agrees(t,t.regs.x9,0,'scrub initial offset')
    # Materialize the first 8191 stores, then execute the final iteration
    # to set NZCV and follow the real register restore and RET.
    for off in range(0,65536-8,1024):
        size = min(1024,65536-8-off)
        t.memory.store(floor+off,c.BVV(0,size*8),size=size)
    t.regs.x9 = 65536-8
    for j in range(8,15):
        require(t.addr==pc+4*j,'scrub final iteration or return changed')
        t = next_instruction(env,t)
    require(t.addr==lr,'scrub returned outside the worker')
    agrees(t,t.regs.sp,sp,'scrub did not restore the helper frame')
    return t


def retire(env,t,loop,pool,arc,scrub):
    require(t.addr==loop+79*4,'helper missed the callback continuation')
    t = next_instruction(env,t)
    require(t.addr==loop+80*4,'signing helper skipped its stack scrub')
    t = scrub_return(env,next_instruction(env,t),scrub)
    require(t.addr==loop+81*4 and env.image.read(b'__text',t.addr,4)==(0x9908029f).to_bytes(4,'little'),
            'missing helper idle release')
    agrees(t,t.regs.x20+128,arc+128,'helper released a different slot')
    agrees(t,unsigned(t,arc+128,4),2,'helper released a slot without the pending job')
    t.memory.store(arc+128,c.BVV(0,32),endness='Iend_LE',inspect=False)
    t.regs.pc = t.addr+4
    t = next_instruction(env,t)
    require(t.addr==loop+83*4 and env.image.read(b'__text',t.addr,4)==(0xf8fc0108).to_bytes(4,'little'),
            'missing helper retirement RMW')
    address = integer(t,t.regs.x8)
    require(address==pool+80,'helper retired a different counter')
    agrees(t,t.regs.x28,2**64-2,'helper retirement decrement')
    old = unsigned(t,address)
    agrees(t,old,2,'one-helper retirement old word')
    pc = t.addr
    t.memory.store(address,old+t.regs.x28,endness='Iend_LE',inspect=False)
    t.regs.x8,t.regs.pc = old,pc+4
    return Retirement(pc,address,unsigned(t,address),old,arc+128,unsigned(t,arc+128,4)),t


def joined_return(env,t,dispatch,pool,frame,resume,release):
    guard, = [a for name,a in env.image.symbols if b'4pool' in name and b'9PoolGuard' in name
              and name.endswith(b'4Drop4drop')]
    require(t.addr==dispatch+80*4,'caller missed its claimed guard')
    t = next_instruction(env,t)
    guard_arg = integer(t,t.regs.x0)
    require(integer(t,t.regs.sp)<=guard_arg and guard_arg+8<=frame,'guard outside dispatch frame')
    agrees(t,unsigned(t,guard_arg),pool,'returned callback guard belongs to another pool')
    t = next_instruction(env,t)
    t.globals['in_dispatch'] = True
    for j in range(20):
        require(t.addr==guard+j*4,'caller bypassed normal guard exit')
        if j==7:
            require(env.image.read(b'__text',t.addr,4)==(0xd94502c8).to_bytes(4,'little'),'missing guard acquire')
            agrees(t,t.regs.x22+80,release.address,'guard acquired another retirement counter')
            t.regs.x8 = unsigned(t,release.address)
            agrees(t,t.regs.x8,0,'helper supplied a nonzero join')
            t.regs.pc = t.addr+4
        elif j==12:
            require(env.image.read(b'__text',t.addr,4)==(0x190782df).to_bytes(4,'little'),'missing guard release')
            agrees(t,t.regs.x22+120,pool+120,'guard released a different busy byte')
            agrees(t,unsigned(t,pool+40,1),2,'guard did not clear its published callback')
            put(t,pool+120,0,1)
            t.regs.pc = t.addr+4
        else:
            t = next_instruction(env,t)
    require(t.addr==dispatch+82*4,'guard returned outside dispatch')
    for _ in range(12):
        if t.addr==resume:
            agrees(t,t.regs.sp,frame,'dispatch did not restore signer frame')
            agrees(t,unsigned(t,pool+120,1),0,'pool remained busy at signer return')
            return t
        require(dispatch<=t.addr<=dispatch+117*4,'unexpected dispatch epilogue')
        t = next_instruction(env,t)
    raise ValueError('joined dispatch did not return to signer')
