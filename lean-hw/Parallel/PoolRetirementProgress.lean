import Parallel.PoolRetirement
import Parallel.PoolProgress

namespace ParallelPool.Lease.Worker
open Borrow

/-- The normal callback's remaining protocol stages, through idle release
and the retirement decrement. The notifier may still run afterward. -/
private def remaining : Phase → Nat
  | .waiting => 7
  | .copied => 6
  | .caught => 5
  | .normal => 4
  | .mustScrub none => 3
  | .ready none _ => 2
  | .idle none _ => 1
  | _ => 0

private def normalPhase : Phase → Prop
  | .waiting | .copied | .caught | .normal => True
  | .mustScrub outcome | .ready outcome _ | .idle outcome _
  | .retired outcome _ | .finished outcome _ => outcome = none
  | _ => False

private theorem normal_next (h : normalPhase p) (legal : next p a ≠ .bad) (noPanic : a ≠ .panic) :
    normalPhase (next p a) := by
  cases p <;> cases a <;> simp_all [normalPhase,next]

private theorem remaining_le (h : normalPhase p) (legal : next p a ≠ .bad) :
    remaining (next p a) ≤ remaining p := by
  cases p <;> cases a <;> simp_all [normalPhase,next,remaining]

private theorem remaining_lt (h : normalPhase p) (legal : next p a ≠ .bad)
    (work : 0 < remaining p) (moved : a ≠ .other) :
    remaining (next p a) < remaining p := by
  cases p <;> cases a <;> simp_all [normalPhase,next,remaining]

private theorem phase_done (h : normalPhase p) (done : remaining p = 0) :
    ∃ scrubbed, p = .retired none scrubbed ∨ p = .finished none scrubbed := by
  cases p <;> simp_all [normalPhase,remaining]

private theorem after_done (h : normalPhase p) (done : remaining p = 0) (legal : next p a ≠ .bad) :
    a ≠ .markFailed ∧ a ≠ .decrement := by
  obtain ⟨scrubbed,rfl | rfl⟩ := phase_done h done <;> cases a <;> simp_all [next]

/-- A clock shared with helper admission and callback execution. A worker
copies its closure after admission and passes the wrapper's return after its
callback has completed. A panic branch records a callback that has not returned normally.
After admission and callback completion, a pending worker eventually
performs a productive control edge. Spin or unselected steps can stutter. -/
structure RetirementSchedule (graph : List Edge) (trace : Nat → Snapshot workers)
    (admitted returned : Fin workers → Nat → Prop) : Prop where
  starts : trace 0 = Snapshot.start workers
  steps : ∀ t, trace (t+1) = trace t ∨
    ∃ w a, SnapshotStep graph (trace t) w a (trace (t+1)) ∧
      (a = .copy → admitted w t) ∧ (a = .catchReturn → returned w t) ∧ (a = .panic → ¬returned w t)
  progress : ∀ t w, admitted w t → returned w t → 0 < remaining ((trace t).control w).2 →
    ∃ u ≥ t, ∃ a ≠ .other, SnapshotStep graph (trace u) w a (trace (u+1))

variable {workers : Nat} {trace : Nat → Snapshot workers}
  {admitted returned : Fin workers → Nat → Prop}

private theorem history (schedule : RetirementSchedule graph trace admitted returned) (t : Nat) :
    Interleaving graph workers (trace t).control (trace t).word (trace t).modifications := by
  induction t with
  | zero => rw [schedule.starts]; exact .start
  | succ t ih =>
    rcases schedule.steps t with same | ⟨_,_,step,_⟩
    · rwa [same]
    · exact step.extend ih

private theorem legal_step (checked : check graph certificate = true)
    (schedule : RetirementSchedule graph trace admitted returned)
    (step : SnapshotStep graph (trace t) w a (trace (t+1))) :
    next ((trace t).control w).2 a ≠ .bad :=
  step.legal checked (history schedule t)

private def pastCatch : Phase → Prop
  | .waiting | .copied | .bad => False
  | _ => True

private theorem next_past_catch (arrives : pastCatch (next phase action)) :
    action = .catchReturn ∨ pastCatch phase := by
  cases phase <;> cases action <;> simp_all [next,pastCatch]

private theorem panic_expected (legal : next phase .panic ≠ .bad) : phase = .caught := by
  cases phase <;> simp_all [next]

private theorem callback_returned (schedule : RetirementSchedule graph trace admitted returned)
    (persists : ∀ w t, returned w t → returned w (t+1))
    (w : Fin workers) (t : Nat) (caught : pastCatch ((trace t).control w).2) : returned w t := by
  induction t with
  | zero => simp [schedule.starts,Snapshot.start,pastCatch] at caught
  | succ t ih =>
    rcases schedule.steps t with same | ⟨actor,a,step,_,didReturn,_⟩
    · exact persists w t (ih (same ▸ caught))
    · by_cases assigned : w = actor
      · subst actor
        rw [step.actor] at caught
        rcases next_past_catch caught with arrival | before
        · exact persists w t (didReturn arrival)
        · exact persists w t (ih before)
      · rw [step.other assigned] at caught
        exact persists w t (ih caught)

private theorem normal_at (checked : check graph certificate = true)
    (schedule : RetirementSchedule graph trace admitted returned)
    (persists : ∀ w t, returned w t → returned w (t+1)) (t : Nat) (w : Fin workers) :
    normalPhase ((trace t).control w).2 := by
  induction t with
  | zero => simp [schedule.starts,Snapshot.start,normalPhase]
  | succ t ih =>
    rcases schedule.steps t with same | ⟨actor,a,step,_,_,noPanic⟩
    · rwa [same]
    · by_cases assigned : w = actor
      · subst actor
        rw [step.actor]
        have legal := legal_step checked schedule step
        apply normal_next ih legal
        intro panic
        subst a
        exact noPanic rfl (callback_returned schedule persists w t (by rw [panic_expected legal]; trivial))
      · rwa [step.other assigned]

private theorem monotone (checked : check graph certificate = true)
    (schedule : RetirementSchedule graph trace admitted returned)
    (persists : ∀ w t, returned w t → returned w (t+1)) (w : Fin workers) (t d : Nat) :
    remaining ((trace (t+d)).control w).2 ≤ remaining ((trace t).control w).2 := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    change remaining ((trace (t+d+1)).control w).2 ≤ remaining ((trace t).control w).2
    rcases schedule.steps (t+d) with same | ⟨actor,a,step,_⟩
    · rwa [same]
    · by_cases assigned : w = actor
      · subst actor
        rw [step.actor]
        exact Nat.le_trans (remaining_le (normal_at checked schedule persists _ w)
          (legal_step checked schedule step)) ih
      · rwa [step.other assigned]

private theorem eventually (checked : check graph certificate = true)
    (schedule : RetirementSchedule graph trace admitted returned)
    (persists : ∀ w t, returned w t → returned w (t+1)) (w : Fin workers)
    (ready : Nat) (admit : ∀ t ≥ ready, admitted w t) (returns : ∀ t ≥ ready, returned w t)
    (t : Nat) (after : ready ≤ t) : ∃ u ≥ t, remaining ((trace u).control w).2 = 0 := by
  by_cases done : remaining ((trace t).control w).2 = 0
  · exact ⟨t,Nat.le_refl _,done⟩
  obtain ⟨u,later,a,productive,step⟩ := schedule.progress t w (admit t after) (returns t after) (by omega)
  have bound : remaining ((trace u).control w).2 ≤ remaining ((trace t).control w).2 := by
    simpa only [show t+(u-t)=u by omega] using monotone checked schedule persists w t (u-t)
  by_cases finished : remaining ((trace u).control w).2 = 0
  · exact ⟨u,later,finished⟩
  have decreases : remaining ((trace (u+1)).control w).2 < remaining ((trace u).control w).2 := by
    rw [step.actor]
    exact remaining_lt (normal_at checked schedule persists u w) (legal_step checked schedule step)
      (by omega) productive
  obtain ⟨v,afterMove,terminal⟩ := eventually checked schedule persists w ready admit returns (u+1) (by omega)
  exact ⟨v,by omega,terminal⟩
termination_by remaining ((trace t).control w).2
decreasing_by exact Nat.lt_of_lt_of_le decreases bound

private theorem terminal_counter (checked : check graph certificate = true)
    (schedule : RetirementSchedule graph trace admitted returned)
    (persists : ∀ w t, returned w t → returned w (t+1)) (t : Nat)
    (done : ∀ u ≥ t, ∀ w, remaining ((trace u).control w).2 = 0) :
    ∀ u ≥ t, (trace u).word = (trace t).word ∧ (trace u).modifications = (trace t).modifications := by
  intro u later
  induction later with
  | refl => exact ⟨rfl,rfl⟩
  | @step u after ih =>
    rcases schedule.steps u with same | ⟨w,a,step,_⟩
    · rwa [same]
    · have stays := after_done (normal_at checked schedule persists u w) (done u after w) (legal_step checked schedule step)
      have fixed := step.keeps_counter stays.1 stays.2
      exact ⟨fixed.1.trans ih.1,fixed.2.trans ih.2⟩

/-- The counter's recorded modification order and the worker clock agree
on the actor and operation at each observed write. The reset is outside
this list and precedes every recorded write in the dispatch. -/
def WritesMatch (trace : Nat → Snapshot workers) (recorded : List Modification) : Prop :=
  ∀ t modification, (trace (t+1)).modifications = modification :: (trace t).modifications →
    recorded.reverse[(trace t).modifications.length]? = some modification

theorem RetirementSchedule.history_suffix (schedule : RetirementSchedule graph trace admitted returned)
    (writes : WritesMatch trace recorded) (t : Nat) : (trace t).modifications <:+ recorded := by
  induction t with
  | zero => simp [schedule.starts,Snapshot.start]
  | succ t ih =>
    rcases schedule.steps t with same | ⟨_,_,step,_⟩
    · rwa [same]
    rcases step.counter_history with same | ⟨modification,added⟩
    · rwa [same]
    have atNext := writes t modification added
    obtain ⟨later,parts⟩ := ih.reverse
    rw [←parts,List.getElem?_append_right (by simp),List.length_reverse,Nat.sub_self] at atNext
    cases later with
    | nil => simp at atNext
    | cons next rest =>
      have same : next = modification := by simpa using atNext
      subst next
      rw [added,← List.reverse_prefix, List.reverse_cons,←parts]
      exact ⟨rest,by simp [List.append_assoc]⟩

/-- Fair post-callback execution reaches a common retired state, after
which the packed counter and its modification history remain fixed. -/
theorem RetirementSchedule.normal_snapshot (checked : check graph certificate = true)
    (schedule : RetirementSchedule graph trace admitted returned)
    (persists : ∀ w t, returned w t → returned w (t+1))
    (ready : ∃ k, ∀ u ≥ k, ∀ w, admitted w u ∧ returned w u) :
    ∃ t, NormalRetirement workers (trace t).word (trace t).modifications ∧
      ∀ u ≥ t, (trace u).word = (trace t).word ∧ (trace u).modifications = (trace t).modifications := by
  obtain ⟨first,allReady⟩ := ready
  let P := fun (i : Nat) (u : Nat) => ∀ w : Fin workers, w.val = i → remaining ((trace u).control w).2 = 0
  have each : ∀ i < workers, ∃ t, ∀ u ≥ t, P i u := by
    intro i fits
    let w : Fin workers := ⟨i,fits⟩
    obtain ⟨t,_,finished⟩ := eventually checked schedule persists w first
      (fun u later => (allReady u later w).1) (fun u later => (allReady u later w).2) first (Nat.le_refl _)
    refine ⟨t,fun u later v equal => ?_⟩
    have same : v = w := Fin.ext equal
    subst v
    have bounded := monotone checked schedule persists w t (u-t)
    rw [show t+(u-t)=u by omega,finished] at bounded
    exact Nat.eq_zero_of_le_zero bounded
  obtain ⟨t,allDone⟩ := ParallelPool.Publication.finite_common_instant workers each
  have done : ∀ u ≥ t, ∀ w, remaining ((trace u).control w).2 = 0 :=
    fun u later w => allDone u later w.val w.isLt w rfl
  refine ⟨t,⟨⟨graph,certificate,(trace t).control,checked,history schedule t,?_⟩⟩,
    terminal_counter checked schedule persists t done⟩
  intro w
  exact phase_done (normal_at checked schedule persists t w) (done t (Nat.le_refl _) w)

/-- A completed worker snapshot is a terminal sample in the recorded
counter window, so it determines the word and the full write history. -/
theorem RetirementSchedule.normal_retirement (checked : check graph certificate = true)
    (schedule : RetirementSchedule graph trace admitted returned)
    (persists : ∀ w t, returned w t → returned w (t+1))
    (ready : ∃ k, ∀ u ≥ k, ∀ w, admitted w u ∧ returned w u)
    (writes : WritesMatch trace mods) (legal : Trace workers left word mods) :
    NormalRetirement workers word mods := by
  obtain ⟨t,finished,_⟩ := schedule.normal_snapshot checked persists ready
  have sample := finished.exact_history.1
  have window := counterWindow_prefix (n := workers) (schedule.history_suffix writes t)
  have inside := window.subset sample.sample_in_window
  have low : (trace t).word < 2 := by have count := sample.count_workers; simp at count; omega
  obtain ⟨_,count,history⟩ := terminal_sample legal _ inside low
  rw [←count,←history]
  exact finished

/-- Resolve an acquire against the worker-clock prefix that already exists
at its observation time. A low read identifies that exact prefix. -/
theorem RetirementSchedule.low_read_at (checked : check graph certificate = true)
    (schedule : RetirementSchedule graph trace admitted returned) (writes : WritesMatch trace mods)
    (t : Nat) (read : ReadWindow (counterWindow workers mods))
    (lower : read.older.length ≤ read.source)
    (available : read.source < read.older.length + (counterWindow workers (trace t).modifications).length)
    (low : read.seen.count < 2) :
    read.seen = ⟨(trace t).word,(trace t).modifications⟩ ∧
      Trace workers [] (trace t).word (trace t).modifications := by
  have window := counterWindow_prefix (n := workers) (schedule.history_suffix writes t)
  have upper := window.length_le
  have source := read.rf
  rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_right lower] at source
  obtain ⟨extra,eq⟩ := window
  have index : read.source - read.older.length < (counterWindow workers (trace t).modifications).length := by omega
  have localSource : (counterWindow workers (trace t).modifications)[read.source - read.older.length]? =
      some read.seen :=
    (List.getElem?_append_left (l₂ := extra) index).symm.trans
      ((congrArg (fun ws : List Sample => ws[read.source - read.older.length]?) eq).trans source)
  obtain ⟨left,legal,_⟩ := (history schedule t).counter_trace checked
  obtain ⟨complete,count,log⟩ := terminal_sample legal _ (List.mem_iff_getElem?.mpr ⟨_,localSource⟩) low
  refine ⟨?_,complete ▸ legal⟩
  calc
    read.seen = ⟨read.seen.count,read.seen.mods⟩ := by cases read.seen; rfl
    _ = _ := by rw [count,log]

/-- The cached signing boundary uses the observed worker clock and the
recorded counter writes from the same dispatch. The acquire is projected
at the clock instant at which its reads-from source must already exist. -/
structure ObservedRetirement {workers : Nat} (admitted returned : Fin workers → Nat → Prop)
    (mods : List Modification) (acquires : Nat → Option (ReadWindow (counterWindow workers mods))) : Prop where
  clock : ∃ graph certificate trace, check graph certificate = true ∧
    RetirementSchedule graph trace admitted returned ∧ WritesMatch trace mods ∧
    ∀ t read, acquires t = some read →
      read.source < read.older.length + (counterWindow workers (trace t).modifications).length

theorem ObservedRetirement.normal (obs : ObservedRetirement admitted returned mods acquires)
    (persists : ∀ w t, returned w t → returned w (t+1))
    (ready : ∃ k, ∀ u ≥ k, ∀ w, admitted w u ∧ returned w u)
    (legal : Trace workers left word mods) : NormalRetirement workers word mods := by
  obtain ⟨_,_,_,checked,schedule,writes,_⟩ := obs.clock
  exact schedule.normal_retirement checked persists ready writes legal

theorem ObservedRetirement.joined (obs : ObservedRetirement admitted returned mods acquires)
    (persists : ∀ w u, returned w u → returned w (u+1))
    (read : ReadWindow (counterWindow workers mods))
    (seenAt : acquires t = some read) (lower : read.older.length ≤ read.source)
    (low : read.seen.count < 2) (legal : Trace workers left word mods) :
    read.seen = ⟨word,mods⟩ ∧ Trace workers [] word mods ∧ ∀ w, returned w t := by
  obtain ⟨_,_,trace,checked,schedule,writes,source⟩ := obs.clock
  obtain ⟨observed,retired⟩ := schedule.low_read_at checked writes t read lower (source t read seenAt) low
  have window := counterWindow_prefix (n := workers) (schedule.history_suffix writes t)
  have inside := window.subset retired.sample_in_window
  have terminal : (trace t).word < 2 := by rw [observed] at low; exact low
  obtain ⟨_,count,log⟩ := terminal_sample legal _ inside terminal
  have sameWord : (trace t).word = word := count
  have sameLog : (trace t).modifications = mods := log
  refine ⟨by rw [observed,sameWord,sameLog],sameWord ▸ sameLog ▸ retired,?_⟩
  intro w
  obtain ⟨cleanup,scrubbed,done | done⟩ := (history schedule t).retired_at checked terminal w
  all_goals exact callback_returned schedule persists w t (by rw [done]; trivial)

end ParallelPool.Lease.Worker
