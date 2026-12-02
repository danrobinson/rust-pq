"""Instantiate worker publications and follow the joined signer through the FORS recovery call."""
from dataclasses import dataclass

from wots_chains import STACK,agrees,angr,blob,c,integer,load,put,require,return_call,unsigned


@dataclass(frozen=True)
class CellSample:
    ticket: int
    ordinal: int
    base: int
    flag: int
    transitions: tuple
    writes: tuple
    digest: object


def cell_samples(done,ticket,row_count,publications,n):
    """Instantiate one checked helper path for every sorted ticket admitted on that path."""
    choices = done.solver.eval_upto(ticket,row_count+1)
    require(choices and all(i<row_count for i in choices),'helper publication outside the queue')
    for i in choices:
        for ordinal,(effects,result,derive) in enumerate(publications):
            dest,updates,returned,writes = effects
            # Specialize a proved hash transcript to this ticket. Opaque callees
            # receive independent outputs even when their instruction paths coincide.
            require(result.op=='BVS','worker producer result is not an independent contract input')
            subst = {ticket.hash():c.BVV(i,64)}
            value = derive(subst) if derive else blob(f'worker_ticket_{i}_output_{ordinal}',n)
            subst[result.hash()] = value
            def apply(expr):
                return c.simplify(c.replace_dict(expr,subst))
            def address(expr):
                resolved = apply(expr)
                require(resolved.concrete,'worker ticket did not determine a physical destination')
                return resolved.concrete_value
            base = address(dest)
            _,_,release,_,new = updates[-1]
            flag = address(release)
            require(flag==base+(0 if n==24 else n),'worker release differs from selected cell')
            require(c.is_true(apply(new)==0) and c.is_true(apply(returned)==value),
                    'worker publication lost the instantiated producer result or release')
            physical = tuple((address(addr),apply(data)) for _,addr,data in writes)
            transitions = tuple((apply(before),apply(after)) for _,_,addr,before,after in updates
                                if address(addr)==flag)
            require(len(transitions)==2,'worker initializer changed its flag location')
            yield CellSample(i,ordinal,base,flag,transitions,physical,value)


def publish_before_join(t,samples):
    """Apply disjoint helper effects to the shared allocation before the guard runs."""
    for sample in samples:
        (fresh,claimed),(running,completed) = sample.transitions
        agrees(t,unsigned(t,sample.flag),fresh,'helper claimed an occupied result cell')
        t.memory.store(sample.flag,claimed,endness='Iend_LE',inspect=False)
        for addr,data in sample.writes:
            t.memory.store(addr,data,endness='Iend_BE',inspect=False)
        agrees(t,unsigned(t,sample.flag),running,'payload overwrote initializer flag')
        t.memory.store(sample.flag,completed,endness='Iend_LE',inspect=False)


@dataclass(frozen=True)
class ForsRecovery:
    call: int
    decoder: int | None
    params: int
    digest: int
    length: int
    height: int
    digits: tuple
    seed: int
    address: object

    def decode(self,t,ids):
        k = len(self.digits)
        for i,arg in enumerate((self.digest,self.length,self.height,k)):
            agrees(t,getattr(t.regs,f'x{i}'),arg,'joined FORS digit decoder arguments')
        for i,digit in enumerate(self.digits):
            t.memory.store(ids+4*i,digit,endness='Iend_LE',inspect=False)
        for i,v in enumerate((k,ids,k)):
            put(t,t.regs.x8+8*i,v,8)
        return_call(t)

    def check(self,t,ptr,length,ids):
        if self.decoder is None:
            args = (self.params,ptr,length,self.digest,self.length,self.seed)
        else:
            require(ids is not None,'joined FORS recovery missed digit decoding')
            args = (self.params,ids,len(self.digits),ptr,length,self.seed)
            for i,digit in enumerate(self.digits):
                agrees(t,unsigned(t,ids+4*i,4),digit,'joined FORS digit differs from original message')
        for i,arg in enumerate(args):
            agrees(t,getattr(t.regs,f'x{i}'),arg,'joined FORS recovery arguments')
        agrees(t,load(t,t.regs.x6,28),self.address,'joined FORS recovery address')


def fors_appends(env,t,signer,length,alloc,shim,signature,capacity,randomizer_ptr,randomizer,samples,recovery):
    """Copy the live randomizer and every FORS publication under the specified reads-from choices."""
    n = env.n
    original_sp = integer(t,t.regs.sp)
    # The binary writes the signature Vec header to the signer's existing stack.
    # Its stack frame runs up to the incoming sign_from_digest SP.
    allocated = False
    rows_read = 0
    width = n*(1+len(samples))
    payload_reads = set()
    signature_bytes = set()
    def write(st):
        addr = integer(st,st.inspect.mem_write_address)
        size = integer(st,st.inspect.mem_write_length)
        if allocated and signature<=addr and addr+size<=signature+width:
            offsets = set(range(addr-signature,addr-signature+size))
            require(not signature_bytes.intersection(offsets),'duplicate signature prefix write')
            signature_bytes.update(offsets)
        else:
            require(original_sp<=addr and addr+size<=STACK,'signature prefix wrote outside its frame')
    write_guard = t.inspect.b('mem_write',when=angr.BP_BEFORE,action=write)
    ids = None
    def read(st):
        addr = integer(st,st.inspect.mem_read_address)
        size = integer(st,st.inspect.mem_read_length)
        if samples[0].base<=addr<samples[-1].base+n+8:
            require(rows_read>0,'caller read a FORS payload before its acquire')
            base = samples[rows_read-1].base+(8 if n==24 else 0)
            require(base<=addr and addr+size<=base+n,'caller read outside the acquired FORS payload')
            payload_reads.update(range(addr-base,addr+size-base))
            return
        if signature<=addr and addr+size<=signature+width:
            require(all(i in signature_bytes for i in range(addr-signature,addr-signature+size)),
                    'signer read unwritten signature bytes')
            return
        ranges = [(original_sp,STACK),(randomizer_ptr,randomizer_ptr+n),(recovery.params,recovery.params+36),
                  (recovery.digest,recovery.digest+recovery.length)]
        if ids is not None:
            ranges.append((ids,ids+4*len(recovery.digits)))
        require(any(lo<=addr and addr+size<=hi for lo,hi in ranges),'joined signer read outside live inputs')
    read_guard = t.inspect.b('mem_read',when=angr.BP_BEFORE,action=read)
    head = None
    def copied():
        require(payload_reads==set(range(n)),'incomplete physical FORS payload read')
        agrees(t,load(t,signature+rows_read*n,n),samples[rows_read-1].digest,'wrong signature FORS digest')
        require(len(signature_bytes)==(rows_read+1)*n,'wrong signature FORS append extent')
    text = env.image.read(b'__text',signer,4*length)
    acquires = {signer+i for i in range(0,len(text),4)
                if int.from_bytes(text[i:i+4],'little')&0xfffffc00==0xf8bfc000}
    for _ in range(100+12*len(samples)):
        pc = t.addr
        if pc==recovery.call:
            require(rows_read==len(samples),'joined signer omitted FORS publications')
            copied()
            recovery.check(t,signature+n,width-n,ids)
            out = integer(t,t.regs.x8)
            require(original_sp<=out and out+n<=STACK,'joined FORS recovery output outside signer frame')
            root = blob('joined_recovered_fors_root',n)
            t.memory.store(out,root,size=n,endness='Iend_BE')
            return_call(t)
            t.inspect.remove_breakpoint('mem_write',bp=write_guard)
            t.inspect.remove_breakpoint('mem_read',bp=read_guard)
            return t,root,ids
        if pc==recovery.decoder:
            require(ids is None and rows_read==len(samples),'misplaced joined FORS decoder')
            ids = signature+65536
            recovery.decode(t,ids)
        elif pc==shim:
            return_call(t)
        elif pc==alloc:
            require(not allocated,'duplicate signature allocation')
            agrees(t,t.regs.x0,capacity,'joined signer signature capacity')
            agrees(t,t.regs.x1,1,'joined signer signature alignment')
            return_call(t,signature)
            allocated = True
        else:
            require(signer<=pc<signer+4*length,'unexpected callee before joined FORS recovery')
            if pc in acquires:
                word = int.from_bytes(text[pc-signer:pc-signer+4],'little')
                require(allocated and rows_read<len(samples),'unexpected FORS acquire')
                sample = samples[rows_read]
                if rows_read:
                    copied()
                    require(head==pc,'unexpected FORS acquire site')
                else:
                    head = pc
                    require(signature_bytes==set(range(n)),'randomizer append footprint')
                    agrees(t,load(t,signature,n),randomizer,'joined signer lost input randomizer')
                payload_reads.clear()
                agrees(t,getattr(t.regs,f'x{(word>>5)&31}'),sample.flag,'caller read a different FORS flag')
                observed = t.memory.load(sample.flag,8,endness='Iend_LE',inspect=False)
                agrees(t,observed,0,'joined FORS flag incomplete at acquire')
                setattr(t.regs,f'x{word&31}',observed)
                t.regs.pc = pc+4
                rows_read += 1
            else:
                nx = env.project.factory.successors(t,extra_stop_points=acquires)
                require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'ambiguous joined FORS loop')
                t = nx.flat_successors[0]
    raise ValueError('incomplete joined FORS signature output')
