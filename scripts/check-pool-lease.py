#!/usr/bin/env python3
"""Follow rustc MIR operands across closure erasure, Job publication, capture and indirect call."""
import argparse
import os
import re
import runpy
import subprocess
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parent.parent
facade = runpy.run_path(str(root / "scripts/check-platform-facade.py"))
guard = runpy.run_path(str(root / "scripts/check-pool-guard.py"))
reg = r"(_\d+)"
one = guard["one"]

def function(mir, header):
    return one(r"(?ms)^fn " + header + r" \{([^}]*?\n(?:.*?))^\}", mir)[1]

def rhs(body, output, pattern):
    # Follow unique SSA definitions and require the full right-hand side to match.
    matches = re.findall(r"(?m)^        " + re.escape(output) + r" = ([^\n]+);$", body)
    if len(matches) != 1:
        raise ValueError(f"missing or ambiguous MIR definition for {output}")
    m = re.fullmatch(pattern + r"(?: -> \[[^\]]+\])?", matches[0])
    if not m:
        raise ValueError(f"unexpected producer of {output}: {matches[0]}")
    return m

def field_names(source, struct):
    decl = source.split("struct " + struct + " {", 1)[1].split("\n}", 1)[0]
    return re.findall(r"(?m)^    (\w+):", decl)

def pool_cell(body, ptr, field):
    address = rhs(body, ptr, rf"UnsafeCell::<Option<pool::Job>>::get\(move {reg}\)")[1]
    rhs(body, address, rf"&\(\(\*_1\)\.{field}: core::cell::UnsafeCell<core::option::Option<pool::Job>>\)")

def term(op, *args):
    return "(." + op + (" " if args else "") + " ".join(map(str, args)) + ")"

def input_arg(var, *args):
    if var not in args:
        raise ValueError(f"MIR source {var} is not in function arguments {args}")
    return term("arg", args.index(var))

def project(mir, source):
    if field_names(source, "Job") != ["data","call","scrub"]:
        raise ValueError("review changed Job layout")
    cell = field_names(source, "Pool").index("job")
    claim = function(mir, r"pool::<impl at src/pool.rs:[^\n]+>::claim\(_1: &Pool, _2: usize, _3: bool, _4: &F\) -> Option<PoolGuard<'_>>")
    write = one(rf"(?m)^        \(\*{reg}\) = move {reg};$", claim)
    pool_cell(claim, write[1], cell)
    wrapped = rhs(claim, write[2], rf"Option::<pool::Job>::Some\(move {reg}\)")[1]
    job = rhs(claim, wrapped, rf"pool::Job \{{ data: move {reg}, call: move {reg}, scrub: copy _3 \}}")
    cast = rhs(claim, job[1], rf"core::ptr::const_ptr::<impl \*const F>::cast::<\(\)>\(copy {reg}\)")[1]
    raw = rhs(claim, cast, rf"&raw const \(\*{reg}\)")[1]
    rhs(claim, job[2], r"pool::PoolGuard::<'a>::claim::trampoline::<F> as unsafe fn\(\*const \(\)\) \(PointerCoercion\(ReifyFnPointer\(Unsafe\), Implicit\)\)")
    publish = term("pair", term("erase",term("addressOf",input_arg(raw,"_4"))), term("trampoline"))

    worker = function(mir, r"worker_once\(_1: &Pool, _2: &WorkerSlot\) -> \(\)")
    # Start at the caught callback, then resolve the exact fields of the copied Job.
    closure = one(rf"(?m)^        {reg} = \{{closure@([^}}]+)\}} \{{ job__data: move {reg}, job__call: move {reg} \}};$", worker)
    site = re.escape(closure[2])
    wrapper = one(rf"(?m)^        {reg} = AssertUnwindSafe::<\{{closure@{site}\}}>\(move {closure[1]}\);$", worker)[1]
    caught = one(rf"std::panic::catch_unwind::<AssertUnwindSafe<\{{closure@{site}\}}>, \(\)>\(move {wrapper}\)",worker)
    def captured(var, ty):
        f = rhs(worker,var,rf"&\({reg}\.(\d+): {ty}\)")
        unwrap = rhs(worker,f[1],rf"Option::<pool::Job>::expect\(move {reg}, move _\d+\)")[1]
        pointer = rhs(worker,unwrap,rf"copy \(\*{reg}\)")[1]
        pool_cell(worker,pointer,cell)
        return term("localRef",term("field",term("arg",0),f[2]))
    capture = term("pair",captured(closure[3],r"\*const \(\)"),captured(closure[4],r"unsafe fn\(\*const \(\)\)"))
    callback = function(mir,rf"worker_once::\{{closure#\d+\}}\(_1: &\{{closure@{site}\}}\) -> \(\)")
    enter = one(rf" = run_worker_job\(move {reg}, move {reg}\)",callback)
    def recover(var,ty):
        ref = rhs(callback,var,rf"copy \(\*{reg}\)")[1]
        f = rhs(callback,ref,rf"no_retag copy \(\(\*{reg}\)\.(\d+): &{ty}\)")
        return term("load",term("field",input_arg(f[1],"_1"),f[2]))
    forwarded = term("pair",recover(enter[1],r"unsafe fn\(\*const \(\)\)"),recover(enter[2],r"\*const \(\)"))
    runner = function(mir,r"run_worker_job\(_1: unsafe fn\(\*const \(\)\), _2: \*const \(\)\) -> \(\)")
    call = one(rf" = copy {reg}\(copy {reg}\)",runner)
    indirect = term("pair",input_arg(call[1],"_1","_2"),input_arg(call[2],"_1","_2"))

    trampoline = function(mir,r"trampoline\(_1: \*const \(\)\) -> \(\)")
    invoke = one(rf" = <F as Fn<\(\)>>::call\(copy {reg}, const \(\)\)",trampoline)
    live = rhs(trampoline,invoke[1],rf"&\(\*{reg}\)")[1]
    obj = rhs(trampoline,live,rf"copy {reg} as \*const F \(PtrToPtr\)")[1]
    reborrow = term("call",term("shared",term("castF",input_arg(obj,"_1"))))
    return (publish,capture,forwarded,indirect,reborrow), worker, caught[0]

def certificate(prog):
    return """import Parallel.PoolClaimLease
import Parallel.PoolVisibleLease
import Parallel.PoolBlockLog
open ParallelPool.Lease
def actual : Program := ⟨""" + ",\n".join(prog) + """⟩
example : actual = production := rfl
theorem exact (o : Object) : invoke actual o = some (.called o) := exact_object o
theorem workerLease (epochs : (e : Nat) → ParallelPool.Borrow.Epoch e)
    (co : ParallelPool.Borrow.Coherent epochs) (object : Nat → Object) (e w : Nat)
    (assigned : w < (epochs e).workers) (source : Option Write)
    (seen : Visible epochs (.copyJob e w) source) (k : Nat) :
    fromCell actual object source = some (.called (object e)) ∧
    ParallelPool.Borrow.HB epochs (.useClosure e w) (.endBorrow e) ∧
    ParallelPool.Borrow.HB epochs (.useClosure e w) (.initialize (e+k+1)) :=
  dispatched_closure epochs co object e w assigned source seen k
"""

def worker_graph(mir, body, caught, source):
    blocks = {int(i): " ".join(text.split()) for i,text in
              re.findall(r"    bb(\d+)(?: \(cleanup\))?: \{(.*?)\n    \}",body,re.S)}
    def locate(pattern):
        return next_unique([(i,m) for i,text in blocks.items() for m in re.finditer(pattern,text)],pattern)
    copy, job = locate(rf"{reg} = copy \(\*{reg}\); {reg} = const \"pool job present\"; {reg} = Option::<pool::Job>::expect\(move \1, move \3\)")
    catch, call = locate(rf"{reg} = " + re.escape(caught) + r" -> \[return: bb(\d+), unwind continue\]")
    switch = int(call[2])
    branch = re.fullmatch(rf"{reg} = discriminant\({call[1]}\); switchInt\(move \1\) -> \[1: bb(\d+), 0: bb(\d+), otherwise: bb(\d+)\];",blocks[switch])
    if not branch or "as Err" not in blocks[int(branch[2])]:
        raise ValueError("catch discriminant does not identify both ok and panic paths")
    remaining = field_names(source,"Pool").index("remaining")
    counter = rf"{reg} = &\(\(\*_1\)\.{remaining}: core::sync::atomic::Atomic<usize>\); "
    field = field_names(source,"WorkerSlot").index("state")
    status = rf"{reg} = &\(\(\*_2\)\.{field}: core::sync::atomic::Atomic<u32>\); "
    def operation(base, ordering, ty, method, argument):
        return locate(base + rf"{reg} = core::sync::atomic::Ordering::{ordering}; "
                      + rf"{reg} = Atomic::<{ty}>::{method}\(move \1, const {argument}, move \2\) -> \[return: bb(\d+),")
    mark, ma = operation(counter,"Relaxed","usize","fetch_or","1_usize")
    idle, st = operation(status,"Release","u32","store","pool::IDLE_SPIN")
    decrement, dec = operation(counter,"SeqCst","usize","fetch_sub","2_usize")
    if mark != int(branch[2]):
        raise ValueError("the first panic does not reach its failure flag")
    payload = one(rf"{reg} = move \(\({call[1]} as Err\)\.0: alloc::boxed::Box<dyn core::any::Any \+ core::marker::Send>\);", blocks[mark])[1]
    cleanup = one(rf"{reg} = (\{{closure@[^}}]+\}}) \{{ payload: move {payload} \}}; "
                  rf"{reg} = AssertUnwindSafe::<\2>\(move \1\); {reg} = std::panic::catch_unwind::<AssertUnwindSafe<\2>, \(\)>\(move \3\) -> \[return: bb(\d+),",
                  blocks[int(ma[4])])
    drop_payload = function(mir, rf"worker_once::\{{closure#\d+\}}\(_1: {re.escape(cleanup[2])}\) -> \(\)")
    one(rf"(?s)bb0: \{{\s+{reg} = move \(_1\.0: alloc::boxed::Box<dyn core::any::Any \+ core::marker::Send>\);\s+"
        rf"_0 = core::mem::drop::<Box<dyn Any \+ Send>>\(move \1\) -> \[return: bb1, unwind continue\];\s+\}}\s+bb1: \{{\s+return;\s+\}}\s*$", drop_payload)
    payload_result = int(cleanup[5])
    cleanup_branch = one(rf"^{reg} = discriminant\({cleanup[4]}\); switchInt\(move \1\) -> \[1: bb(\d+), 0: bb(\d+), otherwise: bb\d+\];$", blocks[payload_result])
    forget_pc = int(cleanup_branch[2])
    # A second panic payload is consumed by forget, never dropped again.
    forget = one(rf"^{reg} = move \(\({cleanup[4]} as Err\)\.0: alloc::boxed::Box<dyn core::any::Any \+ core::marker::Send>\); "
                 rf"{reg} = core::mem::forget::<Box<dyn Any \+ Send>>\((?:copy|move) \1\) -> \[return: bb(\d+),", blocks[forget_pc])
    scrub_pc, scrub = locate(r"^_\d+ = scrub_worker_stack\(\) -> \[return: bb(\d+), unwind continue\];$")
    test_scrub, _ = locate(rf"^{reg} = copy \({job[4]}\.2: bool\); switchInt\(move \1\) -> \[0: bb{idle}, otherwise: bb{scrub_pc}\];$")
    if int(scrub[1]) != idle:
        raise ValueError("scrub return does not reach the idle release")
    wipe = function(mir, r"scrub_worker_stack\(\) -> \(\)")
    one(rf"(?s)bb0: \{{\s+{reg} = \[const 0_u64; 8192\];\s+{reg} = &mut \1;\s+"
        rf"_\d+ = <\[u64; 8192\] as Zeroize>::zeroize\(move \2\) -> \[return: bb1, unwind continue\];\s+\}}\s+bb1: \{{\s+return;\s+\}}\s*$", wipe)
    finish, _ = locate(r"^return;$")
    if not re.search(r"(?m)^const IDLE_SPIN: u32 = 0;$",source):
        raise ValueError("review worker idle encoding")
    labels = {(catch,switch):"catchReturn", (switch,int(branch[2])):"panic", (switch,int(branch[3])):"ok",
              (mark,int(ma[4])):"markFailed", (int(ma[4]),payload_result):"payloadReturn",
              (payload_result,forget_pc):"payloadPanic", (payload_result,int(cleanup_branch[3])):"payloadOk",
              (forget_pc,int(forget[3])):"forgetSecond", (test_scrub,idle):"skipScrub",
              (test_scrub,scrub_pc):"needScrub", (scrub_pc,idle):"scrub",
              (idle,int(st[4])):"idle", (decrement,int(dec[4])):"decrement"}
    edges=[]
    synthetic=max(blocks)+1
    for pc, text in blocks.items():
        origin=pc
        if pc==copy:
            edges.append((pc,"copy",synthetic))
            origin,synthetic=synthetic,synthetic+1
        if pc==finish:
            edges.append((pc,"finish",synthetic))
            synthetic+=1
        for dst in map(int,re.findall(r"\bbb(\d+)\b",text)):
            if dst not in blocks:
                raise ValueError("unknown successor")
            edges.append((origin,labels.get((pc,dst),"other"),dst))
    if len(labels)!=13 or not all(label in {a for _,a,_ in edges} for label in labels.values()):
        raise ValueError("missing worker protocol edge")
    return edges

def next_unique(matches, context):
    if len(matches)!=1:
        raise ValueError(f"expected exactly one witness for {context}, got {len(matches)}")
    return matches[0]

def states_for(edges,start,initial,transitions):
    visited={(start,initial):None}
    todo=list(visited)
    while todo:
        pc,phase=todo.pop()
        for src,action,dst in edges:
            if src!=pc:
                continue
            outcome=phase if action=="other" else transitions.get((phase,action),"bad")
            if (dst,outcome) not in visited:
                visited[(dst,outcome)]=(pc,phase,action)
                todo.append((dst,outcome))
    return visited

def witness(visited, target, name, graph, first):
    # Construct an actual kernel-checked edge-by-edge route, so vacuous
    # normal/panic or normal/unwind CFG certificates cannot pass.
    try:
        end=next(s for s in visited if s[1]==target)
    except StopIteration:
        raise ValueError(f"no control flow route to {target}") from None
    path=[]
    current=end
    while visited[current] is not None:
        pc,phase,a=visited[current]
        path.append((pc,a,current[0]))
        current=(pc,phase)
    theorem = [f"example : ∃ hist, {name}.Walk {graph} {end[0]} (.{target}) hist := by",
               f"  have h0 := {first}"]
    for i,(pc,a,dst) in enumerate(reversed(path)):
        g=graph.split()[-1]
        theorem.append(f"  have h{i+1} := h{i}.step (show ({pc},.{a},{dst})∈{g} by decide)")
    theorem.append(f"  exact ⟨_,h{len(path)}⟩")
    return "\n".join(theorem)+"\n"

def worker_certificate(edges):
    transitions = {
        ("waiting","copy"):"copied", ("copied","catchReturn"):"caught",
        ("caught","ok"):"normal", ("caught","panic"):"panicked", ("panicked","markFailed"):"flagged",
        ("flagged","payloadReturn"):"payloadCaught", ("payloadCaught","payloadOk"):"cleaned false",
        ("payloadCaught","payloadPanic"):"secondPending", ("secondPending","forgetSecond"):"cleaned true",
    }
    outcomes = {"normal": "none", "cleaned false": "(some false)", "cleaned true": "(some true)"}
    for phase, result in outcomes.items():
        transitions[phase,"skipScrub"] = f"ready {result} false"
        transitions[phase,"needScrub"] = f"mustScrub {result}"
        transitions[f"mustScrub {result}","scrub"] = f"ready {result} true"
        for scrubbed in ("false", "true"):
            outcome = f"{result} {scrubbed}"
            transitions[f"ready {outcome}","idle"] = f"idle {outcome}"
            transitions[f"idle {outcome}","decrement"] = f"retired {outcome}"
            transitions[f"retired {outcome}","finish"] = f"finished {outcome}"
    visited=states_for(edges,0,"waiting",transitions)
    graph=",".join(f"({s},.{a},{d})" for s,a,d in edges)
    cert=",".join(f"({i},.{p})" for i,p in sorted(visited))
    paths="".join(witness(visited,f"finished {result} {scrubbed}","Worker","graph","@Worker.Walk.start graph")
                  for result in outcomes.values() for scrubbed in ("false", "true"))
    mutants = "\n".join(
        f"example : Worker.check (graph.map (fun e => (e.1,if e.2.1=.{action} then .other else e.2.1,e.2.2))) inv = false := by decide"
        for action in ("markFailed", "forgetSecond", "scrub")
    )
    return f"""
section WorkerProof
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open ParallelPool.Lease.Worker
def graph : List Edge := [{graph}]
def inv : Certificate := [{cert}]
theorem checked : Worker.check graph inv = true := by decide
theorem workerLabels : labelsExact graph = true := by decide
theorem workerRetirement {{pc p hist d}} (path : Walk graph pc p hist) (retire : (pc,.decrement,d)∈graph) :
    ∃ cleanup scrubbed, hist.filter (· != .other) = .idle :: resultEvents cleanup scrubbed :=
  retire_order checked path retire
theorem workerExit {{pc p hist d}} (path : Walk graph pc p hist) (exit : (pc,.finish,d)∈graph) :
    ∃ cleanup scrubbed, hist.filter (· != .other) = .decrement :: .idle :: resultEvents cleanup scrubbed :=
  finish_order checked path exit
theorem normalRetirement {{workers word mods state}} (run : Interleaving graph workers state word mods)
    (normal : ∀ w, ∃ scrubbed, (state w).2 = .retired none scrubbed ∨ (state w).2 = .finished none scrubbed) :
    NormalRetirement workers word mods :=
  ⟨⟨graph,inv,state,checked,run,normal⟩⟩
theorem fairNormalRetirement {{workers left word mods}} {{trace : Nat → Snapshot workers}}
    {{admitted returned : Fin workers → Nat → Prop}}
    (schedule : RetirementSchedule graph trace admitted returned)
    (persists : ∀ w t, returned w t → returned w (t+1))
    (ready : ∃ k, ∀ u ≥ k, ∀ w, admitted w u ∧ returned w u)
    (writes : WritesMatch trace mods) (legal : ParallelPool.Borrow.Trace workers left word mods) :
    NormalRetirement workers word mods :=
  schedule.normal_retirement checked persists ready writes legal
theorem fairWorkerExit {{workers}} (log : Worker.MirLog workers) (path : log.Follows graph)
    (progress : ∀ t, 2 ≤ (log.snapshot t).word → ∃ u ≥ t, ∃ w a dest, a ≠ .other ∧
      log u = some (w,a,dest)) :
    ∃ k, ∀ t ≥ k, (log.snapshot t).word < 2 := by
  apply (log.clock path).eventually_low checked
  intro t high
  obtain ⟨u,later,w,a,dest,productive,edge⟩ := progress t high
  exact ⟨u,later,w,a,productive,log.edge path edge⟩
{paths}
{mutants}
end WorkerProof
"""

def caller_graph(mir):
    body = function(mir, r"dispatch\(_1: &Pool, _2: usize, _3: bool, _4: &F\) -> \(\)")
    blocks = {int(k):" ".join(v.split()) for k,v in
              re.findall(r"    bb(\d+)(?: \(cleanup\))?: \{(.*?)\n    \}",body,re.S)}
    guard_var = one(r"debug _guard => (_\d+);",body)[1]
    claim = one(rf"{reg} = PoolGuard::<'_>::claim::<F>\(copy _1, copy _2, copy _3, copy _4\)",body)[1]
    acquire = rf"{guard_var} = move \(\({claim} as Some\)\.0: pool::PoolGuard<'_>\);"
    [start] = [pc for pc,code in blocks.items() if re.search(acquire,code)]
    callback = (r"<F as Fn<\(\)>>::call\(copy _4, const \(\)\)"
                r" -> \[return: bb(\d+), unwind(?:: bb(\d+)| continue)\];")
    calls = {pc: re.search(callback, code) for pc,code in blocks.items() if "<F as Fn<()>>::call" in code}
    if len(calls) != 3 or not all(calls.values()) or sum(m[2] is not None for m in calls.values()) != 1:
        raise ValueError("review claimed callback return and unwind destinations")
    edges=[]
    synthetic=max(blocks)+1
    for pc,code in blocks.items():
        orig=pc
        for pattern, action in (
            (r"Atomic::<u32>::swap\(move _\d+, const pool::WORK_PENDING, move _\d+\)","publish"),
            (rf"drop\({guard_var}\) ->","drop"),
        ):
            if re.search(pattern,code):
                edges.append((orig,action,synthetic))
                orig,synthetic=synthetic,synthetic+1
        for dst in map(int,re.findall(r"\bbb(\d+)\b",code)):
            if dst not in blocks:
                raise ValueError("unrecognized dispatcher successor")
            call = calls.get(pc)
            action = ("call" if call and call[1] == str(dst) else
                      "callUnwind" if call and call[2] == str(dst) else "other")
            edges.append((orig,action,dst))
        for action,exit_text in (("normal","return;"),("unwind","resume;"),("unwind","unwind continue")):
            if exit_text in code:
                edges.append((orig,action,synthetic))
                synthetic+=1
    return start,edges

def caller_certificate(start,edges):
    transitions = {
        ("owns","publish"):"owns", ("owns","call"):"called", ("owns","callUnwind"):"callUnwound",
        ("owns","drop"):"dropped none", ("called","drop"):"dropped (some true)",
        ("callUnwound","drop"):"dropped (some false)", ("dropped (some true)","normal"):"returned",
        **{(f"dropped {outcome}","unwind"):f"unwound {outcome}"
           for outcome in ("none","(some true)","(some false)")},
    }
    visited=states_for(edges,start,"owns",transitions)
    graph=",".join(f"({s},.{a},{d})" for s,a,d in edges)
    states=",".join(f"({i},.{p})" for i,p in sorted(visited))
    paths="".join(witness(visited,t,"Caller",f"{start} cfg",f"@Caller.Walk.begin {start} cfg")
                  for t in ("returned","unwound (some true)","unwound (some false)","unwound none"))
    drops=[src for src,action,_ in edges if action=="drop"]
    if len(drops)!=2:
        raise ValueError("expected separate normal and unwind guard drops")
    mutants="\n".join(f"example : Caller.check {start} (cfg.map (fun e => (e.1,if e.1={pc} && e.2.1=.drop then .other else e.2.1,e.2.2))) states = false := by decide" for pc in drops)
    mutants += f"\nexample : Caller.check {start} (cfg.map (fun e => (e.1,if e.2.1=.call then .callUnwind else e.2.1,e.2.2))) states = false := by decide"
    return f"""
namespace CallerProof
open ParallelPool.Lease.Caller
def cfg : List Caller.Edge := [{graph}]
def states : Caller.Certificate := [{states}]
theorem valid : Caller.check {start} cfg states = true := by decide
theorem callerLabels : labelsExact cfg = true := by decide
theorem normal {{pc p hist d}} (run : Caller.Walk {start} cfg pc p hist) (exit : (pc,.normal,d)∈cfg) :
    hist.filter Caller.keep=[.drop,.call] := normal_order valid run exit
theorem unwinding {{pc p hist d}} (run : Caller.Walk {start} cfg pc p hist) (exit : (pc,.unwind,d)∈cfg) :
    ∃ invoked, hist.filter Caller.keep=.drop :: calls invoked := unwind_order valid run exit
{paths}
{mutants}
end CallerProof
"""

def claim_certificates(mir,source):
    body=function(mir, r"pool::<impl at src/pool.rs:[^\n]+>::claim\(_1: &Pool, _2: usize, _3: bool, _4: &F\) -> Option<PoolGuard<'_>>")
    blocks={int(k):" ".join(text.split()) for k,text in re.findall(
        r"    bb(\d+)(?: \(cleanup\))?: \{(.*?)\n    \}",body,re.S)}
    def locate(pattern):
        return next_unique([(pc,m) for pc,text in blocks.items() for m in re.finditer(pattern,text)],pattern)
    busy=field_names(source,"Pool").index("busy")
    atomic, cas=locate(rf"{reg} = &\(\(\*_1\)\.{busy}: core::sync::atomic::Atomic<bool>\); "
        +rf"{reg} = core::sync::atomic::Ordering::Acquire; {reg} = core::sync::atomic::Ordering::Relaxed; "
        +rf"{reg} = Atomic::<bool>::compare_exchange\(move \1, const false, const true, move \2, move \3\) -> \[return: bb(\d+),")
    result=int(cas[5])
    failed=re.fullmatch(rf"{reg} = &{cas[4]}; {reg} = Result::<bool, bool>::is_err\(move \1\) -> \[return: bb(\d+), unwind continue\];",blocks[result])
    if not failed:
        raise ValueError("claim no longer branches on its exact CAS result")
    which=int(failed[3])
    branches=re.fullmatch(rf"switchInt\(move {failed[2]}\) -> \[0: bb(\d+), otherwise: bb(\d+)\];",blocks[which])
    if not branches:
        raise ValueError("unexpected CAS discriminant")
    succeed,decline=map(int,branches.groups())
    write,m=locate(rf"\(\*{reg}\) = move {reg};")
    pool_cell(body,m[1],field_names(source,"Pool").index("job"))
    some,_=locate(r"_0 = Option::<PoolGuard<'_>>::Some\(")
    no,_=locate(r"_0 = Option::<PoolGuard<'_>>::None;")
    graph=[(pc,dst) for pc,text in blocks.items() for dst in map(int,re.findall(r"\bbb(\d+)\b",text))]
    # Split the raw write into a graph edge; no outgoing successor bypasses it.
    synthetic=max(blocks)+1
    graph=[(synthetic if p==write else p,d) for p,d in graph]+[(write,synthetic)]
    lines=["namespace ClaimProof","open ParallelPool.Lease.Claim","def g : List Claim.Edge := "+repr(graph)]
    for name,start,target,cut in (("claimBeforeInstall",0,synthetic,[(which,succeed)]),
            ("installBeforeGuard",0,some,[(write,synthetic)]),
            ("busyCannotInstall",decline,synthetic,[]),("installedCannotDecline",synthetic,no,[])):
        seen={start}
        todo=[start]
        while todo:
            pc=todo.pop()
            for edge in graph:
                if edge[0]==pc and edge not in cut and edge[1] not in seen:
                    seen.add(edge[1])
                    todo.append(edge[1])
        lines.extend([f"def {name}Cut : List Claim.Edge := {cut}",
            f"theorem {name}Checked : separated g {start} {target} {name}Cut {sorted(seen)} = true := by decide",
            f"theorem {name} {{trail}} (run : Claim.Path g {start} {target} trail) : ∃ e, e∈trail ∧ e∈{name}Cut :=",
            f"  passes {name}Checked run"])
    return "\n".join(lines+["end ClaimProof",""])

def check(mir, source, scratch):
    guard["CHECK_SLOT_ROUTING"](mir, source)
    program, worker, caught = project(mir,source)
    edges = worker_graph(mir,worker,caught,source)
    start, caller = caller_graph(mir)
    inp = certificate(program) + worker_certificate(edges) + caller_certificate(start,caller) + claim_certificates(mir,source)
    # Verify the guard body reached from each caller drop, including the
    # destructor's explicit worker-panic exit after release.
    guard_edges, _, _, _ = guard["graph_from_mir"](mir,source)
    guard["check_instance"](guard_edges,scratch / "GuardLease.lean")
    facade["run"](["lake","env","lean","--stdin"],root/"lean-hw",input=inp,text=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--toolchain",default="nightly-2026-09-17")
    parser.add_argument("--target", action="append", help="Rust target for MIR replay (repeatable)")
    args = parser.parse_args()
    facade["run"](["lake","build","Parallel.PoolClaimLease","Parallel.PoolVisibleLease","Parallel.PoolBlockLog"],
                  root/"lean-hw")
    facade["audit_theorems"]("Parallel.PoolWorkerLease", ["ParallelPool.Lease.Worker." + name for name in
        ("all_paths", "retire_order", "finish_order")])
    facade["audit_theorems"]("Parallel.PoolRetirement", ["ParallelPool.Lease.Worker." + name for name in (
        "Interleaving.local_history", "Interleaving.counter_trace", "Interleaving.word_fits",
        "Interleaving.decrement_safe", "Interleaving.native_decrement", "Interleaving.native_mark_failed",
        "Interleaving.completed", "Interleaving.low_outcomes",
        "NormalRetirement.exact_history",
    )])
    facade["audit_theorems"]("Parallel.PoolRetirementProgress", ["ParallelPool.Lease.Worker." + name for name in (
        "WorkerClock.unique_copy", "WorkerClock.eventually_low", "WorkerClock.guard_outcomes", "WorkerClock.zero_guard_returned",
        "RetirementSchedule.history_suffix", "RetirementSchedule.normal_retirement",
        "RetirementSchedule.low_read_at", "ObservedRetirement.normal", "ObservedRetirement.joined",
    )])
    facade["audit_theorems"]("Parallel.PoolBlockLog", [
        f"ParallelPool.Lease.{role}.{theorem}" for role in ("Worker", "Caller")
        for theorem in ("BlockLog.decoded_path", "MirLog.decode_blocks")
    ])
    facade["audit_theorems"]("Parallel.PoolMirClock", [
        "ParallelPool.Lease.Worker.MirLog.clock", "ParallelPool.Lease.Worker.MirLog.callback_edge",
        "ParallelPool.Lease.Caller.MirLog.clock",
    ])
    facade["audit_theorems"]("Parallel.PoolCallerLease", ["ParallelPool.Lease.Caller.Clock.normal_returned"])
    source = (root / "rust/src/pool.rs").read_text()
    with tempfile.TemporaryDirectory(prefix="pool-lease-") as temp:
        scratch=Path(temp)
        mir = scratch/"pool.mir"
        for target in args.target or [None]:
            target_args = ["--target", target] if target else []
            subprocess.run(["cargo","+"+args.toolchain,"rustc","--locked","--features","parallel","--lib",
                            *target_args,"--","-C","panic=unwind","--emit=mir="+str(mir)], cwd=root/"rust",
                           env={**os.environ, "CARGO_TARGET_DIR": str(scratch/"target")}, check=True)
            check(mir.read_text(),source,scratch)
            print(f"{target or 'host'}: closure lease, six worker completion paths and caller cleanup checked; mutants rejected.", flush=True)
    facade["audit_theorems"]("Parallel.PoolLease",["ParallelPool.Lease."+n for n in
        ("exact_object","no_address_confusion","scoped_invocation")])
    facade["audit_theorems"]("Parallel.PoolVisibleLease", ["ParallelPool.Lease.dispatched_closure", "ParallelPool.Lease.retired_copy_object"])
    print("Lean checked the claimed object, both worker exits, cleanup and the next dispatch. Mutants were rejected.")

if __name__ == "__main__":
    main()
