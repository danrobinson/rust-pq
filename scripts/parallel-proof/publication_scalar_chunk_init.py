"""Replay the native Vec callback and its uncontended OnceLock wrapper."""

from dataclasses import dataclass
from pathlib import Path
import runpy


HERE = Path(__file__).parent
NATIVE = runpy.run_path(str(HERE/'publication_initializer.py'))
INTEL, POWER, OPTION = (NATIVE[key] for key in ('INTEL','POWER','OPTION'))
check_descriptor = runpy.run_path(str(HERE/'publication_scalar_digest.py'))['check_descriptor']
require = runpy.run_path(str(HERE/'publication_scalar_xmss.py'))['require']

ARG, CAPTURE, PAYLOAD, COMPLETION = 0x26000,0x27000,0x28000,0x29000


class Transfer:
    def setup(self,word,capacity,payload=PAYLOAD):
        self.extent = word
        self.capacity = capacity
        self.niche = (1<<(8*word))-1
        self.payload_at = payload
        self.descriptor = (capacity,tuple(('allocation',i) for i in range(word)),
                           tuple(('length',i) for i in range(word)))
        self.fields = {ARG:CAPTURE, CAPTURE:OPTION, CAPTURE+word:payload, CAPTURE+2*word:COMPLETION}
        self.fields.update((OPTION+i*word,value) for i,value in enumerate(self.descriptor))
        self.expected = [(CAPTURE,0),(OPTION,self.niche)]
        self.expected.extend((payload+i*word,value) for i,value in enumerate(self.descriptor))
        self.transferred = []

    def read_field(self,address,size):
        if address < OPTION:
            return self.stack_read(address,size)
        require(size == self.extent and address in self.fields,
                'Vec callback reads outside its capture and initialized descriptor')
        return self.fields[address]

    def write_field(self,address,size,value):
        if address < OPTION:
            self.stack_write(address,size,value)
            return
        if isinstance(value,int):
            value %= 1<<(8*size)
        index = len(self.transferred)
        require(size == self.extent and index < len(self.expected) and (address,value) == self.expected[index],
                'Vec callback writes the wrong descriptor word or consumption marker')
        self.fields[address] = value
        self.transferred.append((address,value))

    def returned(self):
        require(self.transferred == self.expected and not self.events,
                'Vec callback fails to transfer the descriptor before release')
        return self.fields[OPTION]


class IntelTransfer(Transfer,INTEL['Machine']):
    stack_read = INTEL['Machine'].load
    stack_write = INTEL['Machine'].store
    load = Transfer.read_field
    store = Transfer.write_field


class PowerTransfer(Transfer,POWER['Machine']):
    stack_read = POWER['Machine'].read
    stack_write = POWER['Machine'].write
    read = Transfer.read_field
    write = Transfer.write_field


def callback(target,native,capacity):
    if target.startswith('i686-'):
        machine = IntelTransfer(target)
        for i,val in enumerate((ARG,COMPLETION)):
            machine.stack.update((INTEL['STACK']+4*i+j,b) for j,b in enumerate(val.to_bytes(4,'little')))
        machine.setup(4,capacity)
        machine.run(native)
        require(all(machine.registers[reg] == value for reg,value in machine.saved.items()),
                'i686 Vec callback changes the nonvolatile state')
    else:
        machine = PowerTransfer(0)
        machine.regs.update({3:ARG,4:COMPLETION})
        machine.setup(8,capacity)

        def compare(pc,nxt,op,args):
            if op != 'cmpdi':
                return False
            reg,imm = args
            word = machine.get(reg) % 2**64
            machine.compare((word ^ 2**63)-2**63,int(imm))
            return True

        machine.run(native,compare)
        require(machine.link == 'return' and all(machine.regs[reg] == value for reg,value in machine.saved.items()),
                'ELFv1 Vec callback changes the nonvolatile state or link')
    return machine.returned()


def member(obj,prefix,fragment):
    (name,) = [n for n in obj.symbols if n.startswith(prefix) and fragment in n and '10try_insert0E' in n]
    return name


def transfer_entries(obj):
    # All three distinct native tables refer to the same two emitted bodies.
    shared = '3vec3VecAhj10_EE10initialize'
    return member(obj,'_RNS',shared),member(obj,'_RNC',shared)


class Wrapper(NATIVE['Publication']):
    def __init__(self,obj,flag,payload,members,target,native,capacity):
        super().__init__(obj,flag,payload,members)
        self.target,self.native = target,native
        self.capacity = capacity
        self.niche = None

    def publish(self,machine,args,floor,ceiling,read,write):
        # This checks exact wrapper capture, vtable and checked ABI before
        # composing the same Once backend as the digest publisher.
        super().publish(machine,args,floor,ceiling,read,write)
        self.niche = callback(self.target,self.native,self.capacity)


@dataclass(frozen=True)
class Binding:
    entry: tuple
    backend: str
    capacities: dict

    def consumed(self,count):
        require(count in self.capacities, 'chunk caller lacks the checked Vec transfer result')
        return self.capacities[count]


@dataclass(frozen=True)
class Callbacks:
    members: tuple
    body: tuple
    capacities: dict


def check_transfer(objdump,path,obj,target):
    machine = POWER if obj.order == 'big' else INTEL
    members = transfer_entries(obj)
    if obj.order == 'big':
        for name in members:
            check_descriptor(obj,name)
    else:
        for name in members:
            require(obj.symbols[name] == obj.symbols['.text.'+name] and obj.symbols[name][1] == 0,
                    'Vec callback lacks its native i686 entry')
    natives = tuple(machine['decode'](objdump,path,name,*(['.text.'] if obj.order == 'big' else []))
                    for name in members)
    capacities = {}
    for length in range(1,65):
        niche = callback(target,natives[0],length)
        require(callback(target,natives[1],length) == niche,
                'Vec callback vtable entries disagree on the consumed option')
        capacities[length] = niche
    print(f'{target}: checked both native Vec callbacks at {len(capacities)} capacities',flush=True)
    return Callbacks(members,natives[1],capacities)


def binding(objdump,path,obj,target,width,selected_backend,callbacks):
    machine = POWER if obj.order == 'big' else INTEL
    setter = member(obj,'_RI',f'3vec3VecAhj{width:x}_EE10initialize')
    if obj.order == 'big':
        check_descriptor(obj,setter,'.text.unlikely.')
    else:
        require(obj.symbols[setter] == obj.symbols['.text.unlikely.'+setter] and obj.symbols[setter][1] == 0,
                'Vec initializer lacks its native i686 entry')
    section,_ = obj.symbols['.text.unlikely.'+setter]
    (backend,) = {ref.symbol for refs in obj.relocations[section].values() for ref in refs
                  if '4sync4once5futex' in ref.symbol and ref.symbol.endswith('4Once4call')}
    require(selected_backend is None or backend == selected_backend,
            'Vec wrapper calls a different Once backend from the checked library')
    flag = machine['FLAG']
    cell = flag-24 if obj.order == 'big' else flag
    payload = cell if obj.order == 'big' else cell+4
    for mode in (0,3):
        wrapper = Wrapper(obj,flag,payload,callbacks.members,target,callbacks.body,64)
        if obj.order == 'big':
            result = NATIVE['power'](objdump,path,obj,setter,backend,cell,mode,wrapper)
        else:
            result = NATIVE['intel'](objdump,path,target,obj,setter,backend,cell,mode,wrapper)
        expected = [('load',mode)]
        if mode == 3:
            expected.extend((('claim',1),('copy',1),('release',0)))
        require(result.state == 0 and result.events == expected and wrapper.calls == int(mode == 3)
                and wrapper.niche == (callbacks.capacities[64] if mode == 3 else None),
                'Vec wrapper fails its fresh or ready normal return')
    return Binding(obj.symbols[setter],backend,callbacks.capacities)


def check_backend(objdump,readobj,target,path,library,backend):
    """Run the actual callback before the library's completion exchange."""
    obj = NATIVE['OBJECT'](readobj,path,target)
    power = obj.order == 'big'
    arch = POWER if power else INTEL
    _,body = transfer_entries(obj)
    native = arch['decode'](objdump,path,body,*(['.text.'] if power else []))
    code,refs = native
    store_op = ('std',['4','8(3)']) if power else ('movl',['%esi','0x4(%eax)'])
    (store_at,) = [pc for pc,step in code.items() if step == store_op]
    modified = dict(code)
    modified[store_at] = ('std',['5','8(3)']) if power else ('movl',['%edx','0x4(%eax)'])
    try:
        callback(target,(modified,refs),1)
    except ValueError as error:
        require('wrong descriptor word' in str(error), 'Vec callback mutation failed for an unrelated reason')
    else:
        raise ValueError('Vec callback accepts a changed allocation pointer')

    backend_code = arch['decode'](objdump,library,backend)
    retries = ((0,0),(0,2),(2,0),(2,2)) if power else ((0,0),)
    traces = 0
    for capacity in (1,64):
        for claim_retries,release_retries in retries:
            machine = arch['Machine'](claim_retries,release_retries) if power else arch['Machine'](target)
            transferred = False

            def at_call(pc,nxt,op,args):
                nonlocal transferred
                indirect = op == 'bctrl' if power else op == 'calll' and args[0].startswith('*')
                if indirect:
                    require(not transferred and machine.state == 1
                            and machine.events == [('load',3),('claim',1)],
                            'Vec callback is outside the claimed Once transition')
                    require(callback(target,native,capacity) == (1<<(8*obj.pointer))-1,
                            'Vec backend fails to consume the published option')
                    transferred = True
                # The backend's native ABI and indirect target checks still run.
                return False

            machine.run(backend_code,at_call)
            registers = machine.regs if power else machine.registers
            require(transferred and machine.state == 0
                    and machine.events == [('load',3),('claim',1),('copy',1),('release',0)]
                    and all(registers[reg] == value for reg,value in machine.saved.items())
                    and (not power or machine.link == 'return'),
                    'Vec backend fails to release the moved descriptor and return')
            traces += 1
    print(f'{target}: checked {traces} native Vec transfer and release traces and rejected a changed pointer store',
          flush=True)
