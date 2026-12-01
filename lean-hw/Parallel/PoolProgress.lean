import Parallel.Pool

namespace ParallelPool.Publication

open Worker Sender

abbrev State := Worker × Sender

/-- A worker can see spurious wakes, and the scheduler may leave the same
state visible for arbitrarily many observation instants. -/
def Schedule (trace : Nat → State) : Prop :=
  trace 0=(spinning,beforeSwap) ∧
    ∀ i, trace (i+1)=trace i ∨ Step (trace i) (trace (i+1))

def Recurs (P : Nat → Prop) : Prop := ∀ start, ∃ i, start≤i ∧ P i

/-- The publication, mutex admission, pending-state observation, and notify
actions for this dispatch. Fairness imposes no obligation to produce a
spurious wake, to park an idle worker, or to read a stale value. -/
inductive Progress : State → State → Prop
  | publishSpin : Progress (spinning,beforeSwap) (spinning,done)
  | publishPark {w} : w≠spinning → w≠reading → Progress (w,beforeSwap) (w,needsLock)
  | observe : Progress (spinning,done) (reading,done)
  | lock {s} : s≠notifying → Progress (waitingForLock,s) (checking,s)
  | recheck {s} : s≠beforeSwap → Progress (checking,s) (reading,s)
  | notifyLock {w} : w≠checking → Progress (w,needsLock) (w,notifying)
  | wake : Progress (sleeping,notifying) (waitingForLock,done)
  | finish {w} : w≠sleeping → Progress (w,notifying) (w,done)

theorem Progress.step {s t} (p : Progress s t) : Step s t := by
  cases p with
  | publishSpin => exact .publishSpin
  | publishPark h n => exact .publishPark h n
  | observe => exact .observe
  | lock h => exact .workerLock h
  | recheck h => exact .recheck h
  | notifyLock h => exact .senderLock h
  | wake => exact .wake
  | finish h => exact .finish h

/-- Strong fairness for progress edges. This permits arbitrary finite delays
and arbitrarily many spurious wakes during a dispatch. -/
def Fair (trace : Nat → State) : Prop := ∀ s t, Progress s t →
  Recurs (fun i => trace i=s) → Recurs (fun i => trace i=s ∧ trace (i+1)=t)

private theorem recurring_state {A : Type} (xs : List A) (trace : Nat → A) :
    (∀ i, trace i∈xs) → ∃ s∈xs, Recurs (fun i => trace i=s) := by
  induction xs generalizing trace with
  | nil => intro cover; exact False.elim (by simpa using cover 0)
  | cons a xs ih =>
    intro cover
    by_cases often : Recurs (fun i => trace i=a)
    · exact ⟨a,by simp,often⟩
    · simp only [Recurs,Classical.not_forall,not_exists,not_and] at often
      obtain ⟨n,absent⟩ := often
      have tail (i : Nat) : trace (n+i)∈xs := (List.mem_cons.mp (cover _)).resolve_left (absent _ (by omega))
      obtain ⟨s,member,again⟩ := ih _ tail
      refine ⟨s,List.mem_cons_of_mem a member,?_⟩
      intro j
      obtain ⟨k,b,h⟩ := again j
      exact ⟨n+k,by omega,h⟩

private theorem follows {trace : Nat → State} (fair : Fair trace) {s t}
    (r : Recurs (fun i => trace i=s)) (e : Progress s t) : Recurs (fun i => trace i=t) := by
  intro n
  obtain ⟨k,above,_,got⟩ := fair s t e r n
  exact ⟨k+1,by omega,got⟩

private theorem reachable {trace : Nat → State} (run : Schedule trace) (n : Nat) : Reach (trace n) := by
  induction n with
  | zero => rw [run.1];exact .init
  | succ n ih =>
    rcases run.2 n with same|step
    · rw [same];exact ih
    · exact .step ih step

/-- Every fair run of the publication protocol reaches the helper's read
section, including runs with initially parked helpers and spurious wakes. -/
theorem fair_reader {trace : Nat → State} (run : Schedule trace) (fair : Fair trace) :
    Recurs (fun i => (trace i).1=reading) := by
  let states := [spinning,waitingForLock,checking,sleeping,reading].flatMap
    (fun w => [beforeSwap,needsLock,notifying,done].map (fun s => (w,s)))
  have cover (i) : trace i∈states := by cases e : trace i with | mk w s => cases w <;> cases s <;> decide
  obtain ⟨⟨w,s⟩,_,again⟩ := recurring_state states trace cover
  have seen {s : Sender} (h : Recurs (fun i => trace i=(reading,s))) : Recurs (fun i => (trace i).1=reading) := by
    intro n;obtain ⟨k,b,e⟩ := h n;exact ⟨k,b,congrArg Prod.fst e⟩
  have doneLock (h : Recurs (fun i => trace i=(waitingForLock,done))) :=
    seen (follows fair (follows fair h (.lock (by decide))) (.recheck (by decide)))
  have woke (h : Recurs (fun i => trace i=(sleeping,notifying))) := doneLock (follows fair h .wake)
  cases w with
  | reading => exact seen again
  | spinning =>
    cases s with
    | beforeSwap => exact seen (follows fair (follows fair again .publishSpin) .observe)
    | needsLock => exact seen (follows fair (follows fair (follows fair again (.notifyLock (by decide))) (.finish (by decide))) .observe)
    | notifying => exact seen (follows fair (follows fair again (.finish (by decide))) .observe)
    | done => exact seen (follows fair again .observe)
  | checking =>
    cases s with
    | beforeSwap => exact seen (follows fair (follows fair again (.publishPark (by decide) (by decide))) (.recheck (by decide)))
    | needsLock | notifying | done => exact seen (follows fair again (.recheck (by decide)))
  | waitingForLock =>
    cases s with
    | beforeSwap => exact seen (follows fair (follows fair (follows fair again (.publishPark (by decide) (by decide))) (.lock (by decide))) (.recheck (by decide)))
    | needsLock => exact seen (follows fair (follows fair again (.lock (by decide))) (.recheck (by decide)))
    | notifying => exact doneLock (follows fair again (.finish (by decide)))
    | done => exact doneLock again
  | sleeping =>
    cases s with
    | beforeSwap => exact woke (follows fair (follows fair again (.publishPark (by decide) (by decide))) (.notifyLock (by decide)))
    | needsLock => exact woke (follows fair again (.notifyLock (by decide)))
    | notifying => exact woke again
    | done =>
      obtain ⟨k,_,eq⟩ := again 0
      have reached := reachable run k
      rw [eq] at reached
      exact False.elim ((published reached).1 rfl rfl)

private theorem stays_reading {s t : State} (step : Step s t) (read : s.1=reading) : t.1=reading := by
  cases step <;> simp_all

private theorem after_read {trace : Nat → State} (run : Schedule trace) {n : Nat}
    (read : (trace n).1=reading) (m : Nat) (le : n≤m) : (trace m).1=reading := by
  induction le with
  | refl => exact read
  | @step m _ previous =>
    rcases run.2 m with same|step
    · rw [same];exact previous
    · exact stays_reading step previous

theorem finite_common_instant {P : Nat → Nat → Prop} (n : Nat)
    (each : ∀ w<n, ∃ k, ∀ j≥k, P w j) : ∃ k, ∀ j≥k, ∀ w<n, P w j := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨earlier,h⟩ := ih (fun w hw => each w (by omega))
    obtain ⟨last,found⟩ := each n (by omega)
    refine ⟨max earlier last,?_⟩
    intro j hj w hw
    by_cases prev : w<n
    · exact h j (by omega) w prev
    · exact (show w=n by omega) ▸ found j (by omega)

/-- A finite pool has a common instant after which every helper has passed
its publication check, even if different helpers have arbitrarily different
delays. Each trace is the projection for the same one-shot invocation. -/
theorem all_fair_readers (n : Nat) (trace : Nat → Nat → State)
    (runs : ∀ w<n, Schedule (trace w)) (fair : ∀ w<n, Fair (trace w)) :
    ∃ k, ∀ j≥k, ∀ w<n, (trace w j).1=reading := by
  apply finite_common_instant
  intro w live
  obtain ⟨k,_,read⟩ := fair_reader (runs w live) (fair w live) 0
  exact ⟨k,after_read (runs w live) read⟩

/-- Concrete fair execution through sleep, notification and locked recheck. -/
theorem fair_parked_run : ∃ trace, Schedule trace ∧ Fair trace ∧
    trace 3=(sleeping,beforeSwap) ∧ trace 8=(reading,done) := by
  let trace : Nat → State
    | 0 => (spinning,beforeSwap)
    | 1 => (waitingForLock,beforeSwap)
    | 2 => (checking,beforeSwap)
    | 3 => (sleeping,beforeSwap)
    | 4 => (sleeping,needsLock)
    | 5 => (sleeping,notifying)
    | 6 => (waitingForLock,done)
    | 7 => (checking,done)
    | _+8 => (reading,done)
  refine ⟨trace,⟨rfl,?_⟩,?_,rfl,rfl⟩
  · intro i
    match i with
    | 0 => exact .inr .park
    | 1 => exact .inr (.workerLock (by decide))
    | 2 => exact .inr .wait
    | 3 => exact .inr (.publishPark (by decide) (by decide))
    | 4 => exact .inr (.senderLock (by decide))
    | 5 => exact .inr .wake
    | 6 => exact .inr (.workerLock (by decide))
    | 7 => exact .inr (.recheck (by decide))
    | _+8 => exact .inl rfl
  · intro s t action again
    obtain ⟨k,h,e⟩ := again 8
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    have eq : (reading,done)=s := by simpa only [Nat.add_comm 8 n,trace] using e
    rw [←eq] at action
    cases action

end ParallelPool.Publication
