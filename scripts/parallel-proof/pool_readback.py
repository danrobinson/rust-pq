"""Bind pool retirement and the fast guard load to the target's memory operations."""
import re


def window(code, instructions):
    return any(code[i:i+len(instructions)] == instructions for i in range(len(code)))


def check(sysroot, host, target, obj, ir, scratch, decoders):
    if target == 'aarch64-apple-darwin':
        return decoders['ARM']['check_pool_readback'](
            sysroot/'lib/rustlib'/host/'bin/llvm-objdump', obj, ir)
    functions = re.findall(r'(?m)^define [^\n@]*@([\w.]+)\([^\n]*\{\n([\s\S]*?)^}', ir.read_text())
    worker, = [n for n,b in functions if '4pool14ensure_workers' in n
               and re.search(r'atomicrmw sub ptr [^\n]*i(?:32|64) 2 seq_cst', b)]
    guard, = [n for n,b in functions if '9PoolGuard' in n and '4Drop4drop' in n and 'load atomic' in b]
    dump = sysroot/'lib/rustlib'/host/'bin/llvm-objdump'
    if target.startswith('aarch64-'):
        decoder = decoders['ARM']
        worker_code, refs = decoder['decode'](dump, obj, worker)
        name = '__aarch64_ldadd8_acq_rel'
        pc, = [pc for pc,ref in refs.items() if ref == ('R_AARCH64_CALL26',name)]
        seq = [worker_code[i] for i in range(pc-12,pc+8,4)]
        guard_code, _ = decoder['decode'](dump,obj,guard)
        helper, _ = decoder['linux_helpers'](sysroot, host, scratch, (name,))[name]
        valid = (seq[:3] == [('add',['x1','x20','#0x38']),('mov',['x0','#-0x2']),('stlr',['wzr','[x8]'])]
                 and seq[3][0] == 'bl' and seq[4] == ('cmp',['x0','#0x4'])
                 and window(list(guard_code.values()), [('add',['x8','x20','#0x38']),('ldar',['x8','[x8]']),
                                                        ('cmp',['x8','#0x2'])])
                 and list(helper.values())[2:] == [
                     ('cbz',['w16','0x14']),('ldaddal',['x0','x0','[x1]']),('ret',[]),
                     ('mov',['x16','x0']),('ldaxr',['x0','[x1]']),('add',['x17','x0','x16']),
                     ('stlxr',['w15','x17','[x1]']),('cbnz',['w15','0x18']),('ret',[])])
    elif target.startswith('powerpc64-'):
        decode = decoders['POWER']['decode']
        worker_code, _ = decode(dump,obj,worker,'.text.')
        guard_code, _ = decode(dump,obj,guard,'.text.')
        code = list(worker_code.values())
        valid = (('addi',['18','3','56']) in code and ('li',['17','2']) in code
                 and window(code,[('sync',[]),('ldarx',['3','0','18']),('sub',['4','3','17']),
                                  ('stdcx.',['4','0','18']),('bf-',['2','0x1d0']),('cmpldi',['3','4'])])
                 and window(list(guard_code.values()),[('ld',['3','56(28)']),('cmpldi',['3','2']),
                            ('cmpd',['7','3','3']),('bf-',['30','0x44']),('isync',[])]))
    else:
        decode = decoders['INTEL']['decode']
        prefix = '_' if target.endswith('apple-darwin') else ''
        worker_code, _ = decode(dump,obj,prefix+worker)
        guard_code, _ = decode(dump,obj,prefix+guard)
        count, helper, caller = {
            'x86_64-apple-darwin': ('0x50','%r14','%r13'),
            'x86_64-unknown-linux-gnu': ('0x38','%r14','%r15'),
            'x86_64-pc-windows-msvc': ('0x30','%rcx','%rdi'),
            'i686-unknown-linux-gnu': ('0x24','%edi','%edi'),
        }[target]
        reg, width, minus_two = ('%eax','l','$0xfffffffe') if target.startswith('i686') else ('%rax','q','$-0x2')
        load_base = [('movq',['-0x18(%rbp)','%rcx'])] if target.endswith('msvc') else []
        valid = (window(list(worker_code.values()), [('mov'+width,[minus_two,reg]),*load_base,
                 ('lock',[]),('xadd'+width,[reg,f'{count}({helper})']),('cmp'+width,['$0x4',reg])])
                 and window(list(guard_code.values()), [('mov'+width,[f'{count}({caller})',reg]),
                                                        ('cmp'+width,['$0x2',reg])]))
    if not valid:
        raise ValueError(f'{target}: pool retirement or guard readback instructions changed')
