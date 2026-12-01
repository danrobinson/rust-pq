"""Relate the live captured closure to its heap-interpreted callback and caller."""

import re


def launch_signature(generated):
    (closure,) = set(
        re.findall(
            r"pool.execute\s+\((shake\.slh\.parallel\.sign\.closure_\d+)\.Insts\.",
            generated,
        )
    )

    def field(index):
        return "call.closure" + ".2" * index + (".1" if index < 29 else "")

    # Captures are in the original Rust order, including the signer's four
    # node tables, three counters, monitor and four output handles.
    operands = [field(i) for i in range(16)]
    allocations = (
        ("xmssSlots", 16),
        ("leafPks", 17),
        ("forsDirect", 18),
        ("forsSplit", 19),
    )
    operands += [
        f"(physicalTable N .{key} _ (fun _ => rfl) {field(i)}.len)"
        for key, i in allocations
    ]
    operands += [".phase1Next", ".phase1Done", ".phase2Next", "()", "()", "()"]
    operands += [f"(physicalSlot N .{key})" for key in ("sigFors", "xmssAuth", "roots")]
    operands += [f"(physicalTable N .wotsSigs _ (fun _ => rfl) {field(29)}.len)"]
    callback = "\n    ".join(operands)
    frame = "⟨" + ",".join(f"arg{i}" for i in range(16)) + ",_,_,_,limit⟩"
    rules = ",".join(f"arg{i}" for i in range(16))
    return f"""
namespace slhdsa.WorkerEffects
open Aeneas Aeneas.Std Result ParallelWorkerHeap ParallelWorkerRuntime ParallelWorkerInterleave ParallelWorkerCounterSafety
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev PoolLaunch (N : Usize) := WorkerSetup.Launch N ({closure} N)

def callerLaunch {{N : Usize}} (p : params.Params) (md : Slice U8) (sk seed : Array U8 N) (a : address.Adrs)
    (r : Array U8 N) (pol : WorkerSetup.Policy) (d : WorkerSetup.Draft) (sorted : alloc.vec.Vec shake.slh.parallel.WorkItem) :
    Result (PoolLaunch N) := match pol with
  | .eight => WorkerSetup.launch0 p md sk seed a r d sorted
  | .vertical => WorkerSetup.launch1 p md sk seed a r d sorted
  | .scalar => WorkerSetup.launch2 p md sk seed a r d sorted

/-- Interpret the shared handles at their constructor sites. Queue bounds and
all five vector lengths are read from the actual dispatched closure. -/
def capturedCallback {{N : Usize}} (call : PoolLaunch N) : Program (Shared N) Unit :=
  (interpreted.flat_worker (certifiedOps N) (certifiedSync N)
    {callback}).raw

def SourceSignature {{N : Usize}} (result : Result (Option (alloc.vec.Vec U8))) (md : Slice U8)
    (sk seed : Array U8 N) (a : address.Adrs) (r : Array U8 N) (tree : U64) (leaf : U32) : Prop :=
    let p := specialization.p
    ∃ sig, result=ok (some sig) ∧
      _root_.slhdsa.bytes sig.val = _root_.slhdsa.bytes r.val ++
        Spec.forsSign (_root_.slhdsa.Shake.params p) (_root_.slhdsa.bytes md.val) (_root_.slhdsa.bytes sk.val)
          (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress a)) ++ Spec.htSign (_root_.slhdsa.Shake.params p)
          (Spec.forsPkFromSig (_root_.slhdsa.Shake.params p)
            (Spec.forsSign (_root_.slhdsa.Shake.params p) (_root_.slhdsa.bytes md.val) (_root_.slhdsa.bytes sk.val)
              (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress a)))
            (_root_.slhdsa.bytes md.val) (_root_.slhdsa.bytes seed.val) (_root_.slhdsa.adrsS (nativeAddress a)))
          (_root_.slhdsa.bytes sk.val) (_root_.slhdsa.bytes seed.val) tree.val leaf.val

theorem launched_executions {{N : Usize}} (d : WorkerSetup.Draft) (md : Slice U8) (sk seed r : Array U8 N)
    (a : address.Adrs) (tree : U64) (leaf : U32) (pol : WorkerSetup.Policy)
    (pn : _root_.slhdsa.PN specialization.p N) (domain : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress a))
    (below : leaf.val<2^specialization.p.hp.val) (digest : md.length=(specialization.p.k.val*specialization.p.a.val+7)/8)
    (built : WorkerSetup.prepare N (stagedParams specialization.p) md tree leaf=ok (some (pol,d)))
    (sorted : alloc.vec.Vec shake.slh.parallel.WorkItem) (order : sorted.val.Perm d.jobs.val)
    (call : PoolLaunch N) (made : callerLaunch (stagedParams specialization.p) md sk seed a r pol d sorted=ok call)
    (pool : _root_.slhdsa.ParallelKeygenHost.PoolOutcome)
    :
    let workers := _root_.slhdsa.ParallelKeygenHost.participants pool call.limit.val
    (∃ final, Steps (fresh N) (List.replicate workers (capturedCallback call)) final (List.replicate workers (pure ()))) ∧
    ∀ final out, Steps (fresh N) (List.replicate workers (capturedCallback call)) final out → (∀ x∈out,x=pure ()) →
      SourceSignature (joinedReadback pol specialization.p r d.d d.hp final) md sk seed a r tree leaf := by
  intro workers
  have active : 0<workers := by unfold workers _root_.slhdsa.ParallelKeygenHost.participants;split <;> omega
  have participants : workers≤max 1 call.limit.val := by
    unfold workers _root_.slhdsa.ParallelKeygenHost.participants;split <;> omega
  have counts := WorkerSetup.prepared_inputs (stagedParams specialization.p) pn.valid.hp_le md tree leaf pol d built
  have dg : 2≤specialization.p.d.val := pn.valid.d_ge
  have stride := (WorkerSetup.prepared_dimensions (stagedParams specialization.p) (by change 0<specialization.p.d.val;omega)
    pn.valid.a_le md tree leaf pol d built).2
  have total : sorted.len.val=sorted.length := Usize.ofNatCore_val_eq ..
  unfold capturedCallback
  cases pol
  all_goals first
    | obtain {frame} := WorkerSetup.launch_frame0 (stagedParams specialization.p) md sk seed a r d sorted call made
    | obtain {frame} := WorkerSetup.launch_frame1 (stagedParams specialization.p) md sk seed a r d sorted call made
    | obtain {frame} := WorkerSetup.launch_frame2 (stagedParams specialization.p) md sk seed a r d sorted call made
  all_goals first
    | obtain ⟨forest,prod,_,_,_,_,_,_,xm,lf,fr,sp,wt⟩ := WorkerSetup.launch_allocations0 (stagedParams specialization.p) md sk seed a r d sorted call made
    | obtain ⟨forest,prod,_,_,_,_,_,_,xm,lf,fr,sp,wt⟩ := WorkerSetup.launch_allocations1 (stagedParams specialization.p) md sk seed a r d sorted call made
    | obtain ⟨forest,prod,_,_,_,_,_,_,xm,lf,fr,sp,wt⟩ := WorkerSetup.launch_allocations2 (stagedParams specialization.p) md sk seed a r d sorted call made
  all_goals
    have bound : workers≤max 1 d.jobs.val.length := by
      rw [limit] at participants
      have eq : sorted.length=d.jobs.val.length := order.length_eq
      omega
    have space := WorkerSetup.prepared_ticket_room (stagedParams specialization.p)
      (by simpa only [native_params_roundtrip] using pn) md tree leaf below _ d built workers bound
    have space' : sorted.len.val+workers+workers<2^System.Platform.numBits := by
      rw [total]; change sorted.val.length+workers+workers < _; rw [order.length_eq];exact space
    have sizes {{T : Type}} {{v : alloc.vec.Vec T}} {{n : Usize}} {{f}}
        (o : WorkerSetup.TableOrigins v n f) : v.len=n := UScalar.eq_of_val_eq ((Usize.ofNatCore_val_eq ..).trans o.1)
    rw [{rules},sizes xm,sizes lf,sizes fr,sizes sp,sizes wt]
    have direct := WorkerSetup.mul_value prod
    rw [counts.2.2.2.2,stride] at direct
    simp only [stagedParams,U32.cast_Usize_val_eq] at direct
    refine ⟨prepared_workers_complete d forest sorted.len a md sk seed r tree leaf _ built sorted order total.symm pn domain
      below digest direct workers active (by rw [total]; change workers≤max 1 sorted.val.length; rwa [order.length_eq]),?_⟩
    intro final out ran normal
    exact prepared_callback_signature d forest sorted.len a md sk seed r tree leaf _ built sorted order total.symm pn domain
      below digest direct workers final out active space' ran normal

theorem launched_signature {{N : Usize}} (d : WorkerSetup.Draft) (md : Slice U8) (sk seed r : Array U8 N)
    (a : address.Adrs) (tree : U64) (leaf : U32) (pol : WorkerSetup.Policy)
    (pn : _root_.slhdsa.PN specialization.p N) (domain : _root_.slhdsa.ForsHorizontal.Domain (nativeAddress a))
    (below : leaf.val<2^specialization.p.hp.val) (digest : md.length=(specialization.p.k.val*specialization.p.a.val+7)/8)
    (built : WorkerSetup.prepare N (stagedParams specialization.p) md tree leaf=ok (some (pol,d)))
    (sorted : alloc.vec.Vec shake.slh.parallel.WorkItem) (order : sorted.val.Perm d.jobs.val)
    (call : PoolLaunch N) (made : callerLaunch (stagedParams specialization.p) md sk seed a r pol d sorted=ok call)
    (pool : _root_.slhdsa.ParallelKeygenHost.PoolOutcome)
    (final : Shared N) (out : List (Program (Shared N) Unit))
    (ran : Steps (fresh N) (List.replicate (_root_.slhdsa.ParallelKeygenHost.participants pool call.limit.val) (capturedCallback call)) final out) (normal : ∀ x∈out,x=pure ()) :
    SourceSignature (joinedReadback pol specialization.p r d.d d.hp final) md sk seed a r tree leaf := by
  exact (launched_executions d md sk seed r a tree leaf pol pn domain below digest built sorted order call made pool).2
    final out ran normal

end
end slhdsa.WorkerEffects
"""
