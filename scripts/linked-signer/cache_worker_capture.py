"""Bind the closure consumed by each worker to the linked signing caller's actual borrows."""
from cache_seed import check_seed_use
from output_randomizer import argument_locations,track_word
from wots_chains import STACK,agrees,angr,blob,c,integer,put,require,unsigned


def verify(project,code,edges,preds,start,frame,fp,diverging,names,rec,seed_origin,layer_slot,xslots,fslots,address_slot):
    def calls(fragment):
        return [p for p,i in code.items() if i.mnemonic=='bl' and fragment in names.get(i.operands[0].imm,b'')]
    call, = [p for p in calls(b'4pool7execute') if b'13sign_parallel' in names[code[p].operands[0].imm]]
    family = b'9shake_ops' if rec.shake else b'8sha2_ops'
    require(family+f'13sign_parallelKj{rec.width:x}_'.encode() in names[code[call].operands[0].imm],
            'cached caller selected another worker')
    decoder = min(calls(b'4util7base_2b'))
    def reg(ins,j):
        return ins.reg_name(ins.operands[j].reg)
    def borrowed(which,at):
        return argument_locations(project,code,edges,preds,start,frame,fp,{at},diverging,which)[at]
    require('x0' in borrowed('x4',decoder),'worker digit decoder lost digest')
    row, = [i for p,i in code.items() if start<=p<start+100 and i.mnemonic=='ldp' and i.op_str.endswith('[x0, #0x1c]')]
    require('x0' in borrowed('x0',row.address),'worker decoder lost parameter pointer')
    md = next(code[p] for p in range(row.address+4,row.address+44,4) if code[p].mnemonic=='lsr')
    for src,ins,j,size in [('x2',row,0,4),('x3',row,1,4),('x1',md,0,8)]:
        origin = 'x'+reg(ins,j)[1:]
        live = track_word(code,edges,preds,ins.address+4,origin,fp,{decoder},diverging,size,zero_extended=size==4)
        require(src in live[decoder],'worker digit decoder lost geometry')
    address, = [i for p,i in code.items() if decoder-40<=p<decoder and i.mnemonic=='add' and i.op_str.startswith('x8, sp, #')]
    indices = address.operands[2].imm
    require(all(set(preds[p])=={p-4} and 'x8' not in {code[p].reg_name(r) for r in code[p].regs_access()[1]}
                for p in range(address.address+4,decoder,4)),'worker decoder changed output descriptor')
    stride_add,stride_store = code[decoder+4],code[decoder+8]
    require(stride_add.mnemonic=='add' and stride_add.operands[2].imm==1 and
            code[decoder-12].mnemonic=='mov' and reg(code[decoder-12],0)=='x2' and
            reg(code[decoder-12],1)==reg(stride_add,1) and stride_store.mnemonic=='str' and
            reg(stride_store,0)==reg(stride_add,0) and stride_store.op_str.endswith(f'[sp, #{indices+24:#x}]'),
            'worker FORS stride is not height plus one')
    # Start at the last cell-vector installation. Both allocated and empty paths
    # converge here before the closure is assembled.
    entry = next(p for p in range(call-144,call,4) if code[p].mnemonic=='add' and
                 code[p].op_str.endswith(f'sp, #{fslots:#x}'))
    for p in range(entry+4,call+4,4):
        require(set(preds[p])=={p-4},'unchecked entrance into worker preparation')
    sp = STACK-4096
    s = project.factory.blank_state(addr=entry,add_options={
        angr.options.SYMBOL_FILL_UNCONSTRAINED_MEMORY,angr.options.SYMBOL_FILL_UNCONSTRAINED_REGISTERS})
    s.regs.sp,s.regs.x29 = sp,sp+fp
    def place(loc,v):
        if isinstance(loc,int):
            put(s,sp+loc,v,8)
        else:
            setattr(s.regs,loc,v)
    par,sk,pk = [blob(n,8) for n in ('input_parameters','secret_seed_ref','public_seed_ref')]
    for reg_in,v in [('x0',par),('x1',sk)]+([('x2',pk)] if rec.shake else []):
        for loc in borrowed(reg_in,entry):
            place(loc,v)
    jobload, = [i for p,i in code.items() if entry<=p<call and i.mnemonic=='ldr' and
                code[p+4].mnemonic=='cmp' and code[p+4].op_str=='x8, #1']
    workers = code[jobload.address+12]
    require(jobload.op_str.startswith('x8, [sp, #') and workers.mnemonic=='ldr' and
            workers.op_str.startswith('x9, [sp, #'),'unexpected worker limit sources')
    jobs = jobload.operands[1].mem.disp-16
    high = next(p for p in sorted(code) if code[p].mnemonic=='umulh')
    weighted = code[high-(20 if rec.shake else 24)].operands[-1].mem.disp-(0 if rec.shake else 8)
    require(jobs==weighted+24,'closure does not borrow the converted job vector')
    commit = next(p for p in range(high,entry,4) if code[p].mnemonic=='str' and
                  code[p].op_str==f'x8, [sp, #{jobs+16:#x}]')
    live = track_word(code,edges,preds,commit+4,jobs,fp,{call},diverging,24)
    require(jobs in live[call],'converted job descriptor overwritten before dispatch')
    pending,seen = [start],{commit}
    while pending:
        at = pending.pop()
        if at in seen:
            continue
        require(at!=call,'worker launch bypasses conversion of weighted jobs')
        seen.add(at)
        if code[at].mnemonic!='bl' or code[at].operands[0].imm not in diverging:
            pending.extend(edges[at])
    count,available = blob('mapped_queue_length',8),blob('available_threads',8)
    put(s,sp+jobs+16,count,8)
    put(s,sp+workers.operands[1].mem.disp,available,8)
    # Direct address/descriptor identity with the cell and layer readback checks.
    counter = fslots+24
    closure = counter+8
    result = [sp+counter,sp+jobs,sp+layer_slot-16,sk]
    if rec.shake:
        result += [pk,sp+xslots,par,sp+indices,sp+address_slot,sp+indices+24,sp+fslots]
    else:
        check_seed_use(code,edges,preds,start,fp,diverging,rec.width,seed_origin,call)
        result += [sp+seed_origin[1],sp+xslots,sp+address_slot,sp+fslots,sp+indices+24,par]
    for orig,slot,size in [(decoder+4,indices,24),(decoder+12,indices+24,8)]:
        live = track_word(code,edges,preds,orig,slot,fp,{call},diverging,size)
        require(slot in live[call],'worker FORS borrow overwritten')
    def access(t,e):
        at = integer(t,getattr(t.inspect,e+'_address'))
        n = integer(t,getattr(t.inspect,e+'_length'))
        require(sp<=at and at+n<=sp+fp+16,'worker preparation escaped its frame')
        if e=='mem_write':
            require(sp+fslots<=at and at+n<=sp+closure+8*len(result),'worker preparation overwrote a live borrow')
    for e in ('mem_read','mem_write'):
        s.inspect.b(e,when=angr.BP_BEFORE,action=lambda t,ev=e:access(t,ev))
    for p in range(entry,call,4):
        require(s.addr==p,'nonlinear worker preparation')
        nx = project.factory.successors(s,num_inst=1)
        require(len(nx.flat_successors)==1 and not nx.unconstrained_successors,'unexpected capture branch')
        s, = nx.flat_successors
    require(s.addr==call,'missing worker dispatch')
    limit = c.If(count==0,c.BVV(1,64),count)
    agrees(s,s.regs.x0,c.If(c.ULT(available,limit),available,limit),'wrong worker count')
    agrees(s,s.regs.x1,1,'worker scratch scrub disabled')
    agrees(s,s.regs.x2,sp+closure,'wrong worker closure')
    agrees(s,unsigned(s,sp+counter),0,'worker counter not initialized')
    for j,v in enumerate(result):
        agrees(s,unsigned(s,sp+closure+8*j),v,f'worker capture {j} differs from caller operand')
