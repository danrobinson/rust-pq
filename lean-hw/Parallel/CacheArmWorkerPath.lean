import Parallel.CacheArmSlot
import Parallel.LinkedWorkerCut

namespace ParallelCached.ArmWorkerPath

abbrev Edge := Nat × Nat
def Follows (edges : List Edge) (pc : Nat → Nat) (first last : Nat) :=
  ∀ t, first ≤ t → t < last → (pc t,pc (t+1)) ∈ edges

/-- Region reachable without crossing a specified set of edges. The
    checker only needs closure, since the supplied start is in the region. -/
def closed (edges grants : List Edge) (region : List Nat) : Bool :=
  edges.all fun e => !region.contains e.1 || grants.contains e || region.contains e.2

theorem crossing (ok : closed edges grants region = true) (run : Follows edges pc first last)
    (span : first ≤ last) (inside : pc first ∈ region) (outside : pc last ∉ region) :
    ∃ t, first ≤ t ∧ t < last ∧ (pc t,pc (t+1)) ∈ grants := by
  classical
  by_contra missing
  apply outside
  have stay (k : Nat) (le : k ≤ last-first) : pc (first+k) ∈ region := by
    induction k with
    | zero => simpa using inside
    | succ k ih =>
      have past := ih (by omega)
      have edge := run (first+k) (by omega) (by omega)
      have pass := List.all_eq_true.mp ok _ edge
      have no : (pc (first+k),pc (first+k+1)) ∉ grants := fun hit =>
        missing ⟨first+k,by omega,by omega,hit⟩
      rw [← Nat.add_assoc]
      simpa [past,no] using pass
  simpa [Nat.add_sub_of_le span] using stay (last-first) le_rfl

/-- The checked immediate predecessor of a reached instruction. The
    predecessor lies inside this segment if the entry differs from it. -/
theorem previous (run : Follows edges pc first last) (inside : first ≤ t) (endAt : t ≤ last)
    (atPC : pc t = target) (entry : pc first ≠ target)
    (unique : edges.all (fun e => e.2 != target || e.1 == pred) = true) :
    first < t ∧ pc (t-1) = pred := by
  have early : first < t := lt_of_le_of_ne inside (fun eq => entry (eq ▸ atPC))
  have edge := run (t-1) (by omega) (by omega)
  have step := List.all_eq_true.mp unique _ edge
  have back : t-1+1=t := by omega
  exact ⟨early,by simpa [back,atPC] using step⟩

/-- The read that permitted entry into the callback. Hot polls return two,
    a failed CAS observes two, or the parked acquire returns non-parked. -/
inductive Observation (pc : Nat → Nat) (read decision : Nat) : Prop where
  | first : pc read = 22 → pc decision = 24 → pc (decision+1) = 74 → Observation pc read decision
  | spin : pc read = 29 → pc decision = 31 → pc (decision+1) = 74 → Observation pc read decision
  | cas : pc read = 36 → pc decision = 40 → pc (decision+1) = 41 → Observation pc read decision
  | parked : pc read = 50 → pc decision = 52 → pc (decision+1) = 68 → Observation pc read decision

def grants : List Edge := [(24,74),(31,74),(40,41),(52,68)]

def linearPreds : List Nat := [23,24,30,31,37,38,39,40,51,52]
def predCheck (edges : List Edge) : Bool :=
  linearPreds.all fun target => edges.all fun e => e.2 != target || e.1 == target-1

theorem observation (ok : predCheck edges = true) (run : Follows edges pc first last)
    (start : pc first = 0 ∨ pc first = 84) (inside : first ≤ t) (endAt : t ≤ last)
    (hit : (pc t,pc (t+1)) ∈ grants) :
    ∃ r, first ≤ r ∧ r < t ∧ Observation pc r t := by
  have back {u target : Nat} (range : first ≤ u) (limit : u ≤ t) (reached : pc u = target)
      (inSet : target ∈ linearPreds) : first ≤ u-1 ∧ 0 < u ∧ pc (u-1) = target-1 := by
    have exclude : pc first ≠ target := by
      intro eq
      rcases start with left|right <;> simp_all [linearPreds] <;> omega
    obtain ⟨early,pred⟩ := previous run range (by omega) reached exclude (List.all_eq_true.mp ok _ inSet)
    exact ⟨by omega,by omega,pred⟩
  simp only [grants,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  rcases hit with hot|spin|cas|park
  · obtain ⟨before,ht,p⟩ := back inside le_rfl hot.1 (by decide)
    obtain ⟨lower,_,q⟩ := back before (by omega) p (by decide)
    exact ⟨_,lower,by omega,.first q hot.1 hot.2⟩
  · obtain ⟨before,ht,p⟩ := back inside le_rfl spin.1 (by decide)
    obtain ⟨lower,_,q⟩ := back before (by omega) p (by decide)
    exact ⟨_,lower,by omega,.spin q spin.1 spin.2⟩
  · obtain ⟨b0,ht,p0⟩ := back inside le_rfl cas.1 (by decide)
    obtain ⟨b1,_,p1⟩ := back b0 (by omega) p0 (by decide)
    obtain ⟨b2,_,p2⟩ := back b1 (by omega) p1 (by decide)
    obtain ⟨lower,_,q⟩ := back b2 (by omega) p2 (by decide)
    exact ⟨_,lower,by omega,.cas q cas.1 cas.2⟩
  · obtain ⟨before,ht,p⟩ := back inside le_rfl park.1 (by decide)
    obtain ⟨lower,_,q⟩ := back before (by omega) p (by decide)
    exact ⟨_,lower,by omega,.parked q park.1 park.2⟩

/-- Every decrement and panic mark has a preceding slot observation and job
    copy, including in a segment starting immediately after a decrement. -/
theorem worker_evidence (run : Follows edges pc first last) (span : first ≤ last)
    (start : pc first = 0 ∨ pc first = 84) (update : pc last = 83 ∨ pc last = 127)
    (preds : predCheck edges = true)
    (copies : closed edges [(77,78)] jobs = true)
    (jobEntry : 0 ∈ jobs ∧ 84 ∈ jobs) (jobEnd : 83 ∉ jobs ∧ 127 ∉ jobs)
    (reads : closed edges grants polls = true)
    (pollEntry : 0 ∈ polls ∧ 84 ∈ polls) (pollEnd : 77 ∉ polls) :
    ∃ r d c, first ≤ r ∧ r < d ∧ d < c ∧ c < last ∧ Observation pc r d ∧
      pc c = 77 ∧ pc (c+1) = 78 := by
  obtain ⟨c,lo,hi,copy⟩ := crossing copies run span
    (start.elim (fun h => h ▸ jobEntry.1) (fun h => h ▸ jobEntry.2))
    (update.elim (fun h => h ▸ jobEnd.1) (fun h => h ▸ jobEnd.2))
  simp only [List.mem_singleton,Prod.mk.injEq] at copy
  have prefixPath : Follows edges pc first c := fun t a b => run t a (by omega)
  obtain ⟨d,ld,hd,hit⟩ := crossing reads prefixPath lo
    (start.elim (fun h => h ▸ pollEntry.1) (fun h => h ▸ pollEntry.2)) (copy.1 ▸ pollEnd)
  obtain ⟨r,lr,hr,obs⟩ := observation preds run start ld (by omega) hit
  exact ⟨r,d,c,lr,hr,hd,hi,obs,copy⟩

end ParallelCached.ArmWorkerPath
