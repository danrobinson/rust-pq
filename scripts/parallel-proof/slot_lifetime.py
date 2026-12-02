"""Recover the finite slot-vector lifetime graph, including LLVM unwind edges."""
import re


def certificate(blocks, kind, base, accesses):
    events = {}
    successors = {}
    number = 1
    captures = {"table": 0, "publish": 0, "callback": 0, "guard": 0}
    vector = '%' + kind + '_slots.i'
    in_initializer = False
    for block, code in blocks.items():
        entries = []
        lines = [line.split(';', 1)[0].strip() for line in code.splitlines()]
        for line in lines:
            if '@llvm.lifetime.start.p0(' in line:
                if vector + ')' in line:
                    in_initializer = True
                elif ('%fors_slots.i)' in line or '%next.i)' in line):
                    in_initializer = False
            action = None
            if line.startswith(base + ' = phi ptr '):
                action = 'init'
            elif in_initializer and re.search(r'\bstore i(?:32|64) 3, ptr ', line):
                action = 'access'
            elif re.search(r'\bstore ptr ' + re.escape(base) + r', ptr ', line):
                action = 'access'
            elif re.search(r'\bstore ptr ' + re.escape(vector) + r', ptr ', line):
                action = 'access'
                captures['table'] += 1
            elif re.search(r'\bstore ptr %fill\.i, ptr ', line):
                action = 'access'
                captures['publish'] += 1
            elif re.search(r'\b(?:call|invoke) [^@]*@[^ (]*13sign_parallel[^ (]*\([^\n]*%fill\.i\)', line):
                action = 'access'
                captures['callback'] += 1
            elif re.search(r'\b(?:call|invoke) [^@]*@[^ (]*PoolGuard[^ (]*4drop\(', line):
                action = 'access'
                captures['guard'] += 1
            elif '9drop_glue' in line and '8OnceLock' in line and re.search(re.escape(vector) + r'\)', line):
                action = 'drop'
            elif '@llvm.lifetime.end.p0(' in line and vector + ')' in line:
                action = 'finish'
            elif line.startswith("ret "):
                action = "exit"
            elif any(signal in line for signal in accesses.get(block, ())):
                action = 'access'
            if action:
                entries.append((number, action))
                number += 1
        events[block] = entries
        instructions = '\n'.join(lines)
        if not re.search(r'(?m)^(?:br |switch |ret |resume |unreachable\b|cleanupret |catchret |'
                         r'(?:%[\w.-]+ = )?(?:invoke |catchswitch ))', instructions):
            raise ValueError(f'{kind} lifetime projection has an unrecognized terminator in {block}')
        successors[block] = set(re.findall(r'\blabel %([\w.-]+)', instructions))
        if not successors[block] <= blocks.keys():
            raise ValueError(f'{kind} lifetime projection has an unknown successor in {block}')

    if not all(captures.values()):
        raise ValueError(f'{kind} lifetime projection lacks a closure or guard operand: {captures}')

    def first(starts):
        seen, result = set(), set()
        pending = list(starts)
        while pending:
            block = pending.pop()
            if block in seen:
                continue
            seen.add(block)
            if events[block]:
                result.add(events[block][0])
            else:
                pending.extend(successors[block])
        return result

    edges = {(0, event, dest) for dest, event in first(['start'])}
    for block, entries in events.items():
        if entries:
            for (src, _), (dest, event) in zip(entries, entries[1:]):
                edges.add((src, event, dest))
            edges.update((entries[-1][0], event, dest) for dest, event in first(successors[block]))
    actions = {event for _, event, _ in edges}
    if not {'init', 'drop', 'access', 'finish', 'exit'} <= actions:
        raise ValueError(f'{kind} projection lacks lifetime events: {actions}')
    states = {0: {'fresh'}}
    todo = [(0, 'fresh')]
    while todo:
        pc, phase = todo.pop()
        for src, op, dest in edges:
            if src != pc:
                continue
            if ((op == 'init' and phase != 'fresh')
                    or (op in ('access', 'drop') and phase != 'live')
                    or (op in ('finish', 'exit') and phase == 'live')):
                raise ValueError(f'{kind} vector lifetime violation at {op} on edge {src}->{dest}')
            after = 'closed' if op == 'drop' else ('live' if op in ('init', 'access') else phase)
            reached = states.setdefault(dest, set())
            if after not in reached:
                reached.add(after)
                todo.append((dest, after))
    graph = ','.join(f'⟨{src},.{op},{dst}⟩' for src, op, dst in sorted(edges))
    cert = ','.join('[' + ','.join('.' + v for v in sorted(states.get(i, ()))) + ']' for i in range(number))
    return f'example : check [{graph}] (fun i => ([{cert}] : List (List Phase))[i]?.getD []) 0 = true := by decide'
