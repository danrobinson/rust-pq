import Parallel.CacheMachineFill
import Parallel.CacheCopyProgram

open Aeneas Aeneas.Std ParallelOnceRead
namespace CacheopsRust.cache.parallelSign.CachePoolHeap.Replay.MachineFill

/-- An absent entry means the byte still has its pre-fill contents. -/
abbrev Copies := Nat → Option (Option U8)

def laneStore (out : PhysicalReturn N) (xmss slot : Nat) (v : Array U8 N)
    (mem : Copies) (k : Fin N.val) : Copies :=
  Function.update mem (out.payloadByte xmss slot k.val) (some v.val[k.val]?)

def Agrees (out : PhysicalReturn N) (xmss fors : Nat) (state : State N) (mem : Copies) :=
  ∀ i < xmss+fors, ∀ k : Fin N.val,
    let atByte := mem (out.payloadByte xmss i k.val)
    match state.cells i with
    | .empty => atByte = none
    | .running _ v => atByte = none ∨ atByte = some v.val[k.val]?
    | .written _ v | .complete _ v => atByte = some v.val[k.val]?

private theorem store_agrees {out : PhysicalReturn N} {s : State N}
    (g : ArrayGeometry xmss fors out) (prior : Agrees out xmss fors s mem)
    (inside : slot<xmss+fors) (owner : s.cells slot = .running actor v) (lane : Fin N.val) :
    Agrees out xmss fors s (laneStore out xmss slot v mem lane) := by
  intro i hi k
  by_cases same : out.payloadByte xmss i k.val = out.payloadByte xmss slot lane.val
  · obtain ⟨rfl,offset⟩ := g.payloadByte_injective hi inside k.isLt lane.isLt same
    obtain rfl := Fin.ext offset
    simp [laneStore,owner]
  · simpa [laneStore,Function.update,same] using prior i hi k

private theorem stores_agree {out : PhysicalReturn N} {s : State N}
    (g : ArrayGeometry xmss fors out) (prior : Agrees out xmss fors s mem)
    (inside : slot<xmss+fors) (owner : s.cells slot = .running actor v) (lanes : List (Fin N.val)) :
    Agrees out xmss fors s (lanes.foldl (laneStore out xmss slot v) mem) := by
  induction lanes generalizing mem with
  | nil => exact prior
  | cons lane rest ih => exact ih (store_agrees g prior inside owner lane)

/-- Byte stores can pause at any subset of a digest, with arbitrary
    interleavings between workers. A copy can finish only after every byte
    has been stored. Ordinary payload reads start after the observed join. -/
inductive ByteTick (jobs : TypedPlan N) (out : PhysicalReturn N) (xmss fors : Nat) :
    Nat → State N → Copies → State N → Copies → Prop where
  | store (s : State N) (mem : Copies) (lanes : List (Fin N.val))
      (source : s.frames[a]? = some (.write ((slot,v)::tail)))
      (inside : slot<xmss+fors) (owner : s.cells slot = .running a v) :
    ByteTick jobs out xmss fors a s mem s (lanes.foldl (laneStore out xmss slot v) mem)
  | machine (step : Step jobs a s nextState) (mem : Copies)
      (copied : ∀ i<xmss+fors, ∀ actor v, s.cells i = .running actor v →
        nextState.cells i = .written actor v → ∀ k : Fin N.val, mem (out.payloadByte xmss i k.val) ≠ none) :
    ByteTick jobs out xmss fors a s mem nextState mem

private theorem ByteTick.agrees {out : PhysicalReturn N} {s nextState : State N}
    (g : ArrayGeometry xmss fors out) (prior : Agrees out xmss fors s mem)
    (tick : ByteTick jobs out xmss fors a s mem nextState afterMem) :
    Agrees out xmss fors nextState afterMem := by
  cases tick with
  | store _ _ lanes _ inside owner => exact stores_agree g prior inside owner lanes
  | machine step mem copied =>
    intro i hi k
    have old := prior i hi k
    cases step with
    | reserve | lose | fetch | inRange | exhaust | backedge => exact old
    | @cell cells next word r left right slot v tail action one =>
      by_cases atSlot : i = slot
      · subst i
        generalize eq : cells slot = before at one
        cases one with
        | retry | claim | release => simp_all
        | write =>
          have stored := copied slot hi left.length v (by simpa using eq) (by simp) k
          simpa [eq,stored] using old
      · simpa [atSlot] using old

structure ByteClock (jobs : TypedPlan N) (out : PhysicalReturn N) (xmss fors : Nat)
    (trace : Nat → State N) (image : Nat → Copies) (admitted : Nat → Nat → Prop) : Prop where
  fresh : image 0 = fun _ => none
  moves : ∀ t, (trace (t+1) = trace t ∧ image (t+1) = image t) ∨
    ∃ a, admitted t a ∧ ByteTick jobs out xmss fors a (trace t) (image t) (trace (t+1)) (image (t+1))

theorem ByteClock.machine (clock : ByteClock jobs out xmss fors trace image admitted) : Moves jobs trace admitted := by
  intro t
  rcases clock.moves t with same | ⟨a,allowed,tick⟩
  · exact .inl same.1
  · generalize b : trace (t+1) = after at tick ⊢
    generalize m : image (t+1) = post at tick
    cases tick with
    | store => exact .inl rfl
    | machine step => exact .inr ⟨a,allowed,step⟩

theorem ByteClock.agrees (clock : ByteClock jobs out xmss fors trace image admitted)
    (starts : trace 0 = initial workers) (g : ArrayGeometry xmss fors out) (t : Nat) :
    Agrees out xmss fors (trace t) (image t) := by
  induction t with
  | zero => simp [starts,initial,clock.fresh,Agrees]
  | succ t ih =>
    rcases clock.moves t with ⟨same,bytes⟩ | ⟨_,_,tick⟩
    · rwa [same,bytes]
    · exact tick.agrees g ih

private theorem ByteTick.joined {s post : State N} (tick : ByteTick jobs out xmss fors a s mem post afterMem)
    (done : s.frames = List.replicate workers .returned) :
    post.frames = s.frames ∧ post.counter = s.counter ∧ afterMem = mem := by
  have allDone := (List.eq_replicate_iff.mp done).2
  cases tick with
  | store _ _ _ source _ _ =>
    have bad := allDone _ (List.mem_of_getElem? source)
    contradiction
  | machine step _ _ =>
    cases step with
    | lose => simp
    | reserve _ atClaim =>
      have bad := allDone _ (List.mem_of_getElem? atClaim)
      contradiction
    | fetch => cases allDone .ready (by simp)
    | inRange | exhaust => cases allDone _ (List.mem_append_right _ List.mem_cons_self)
    | backedge => cases allDone (.write []) (by simp)
    | cell _ _ slot v tail _ _ => cases allDone (.write ((slot,v)::tail)) (by simp)

theorem ByteClock.after_join {trace : Nat → State N} (clock : ByteClock jobs out xmss fors trace image admitted)
    (done : (trace last).frames = List.replicate workers .returned) (after : last≤u) :
    (trace u).frames = (trace last).frames ∧ (trace u).counter = (trace last).counter ∧ image u = image last := by
  induction after with
  | refl => exact ⟨rfl,rfl,rfl⟩
  | step h ih =>
    rcases clock.moves _ with ⟨s,bytes⟩ | ⟨_,_,step⟩
    · exact ⟨(congrArg State.frames s).trans ih.1, (congrArg State.counter s).trans ih.2.1,bytes.trans ih.2.2⟩
    · obtain ⟨frames,counter,mem⟩ := step.joined (ih.1.trans done)
      exact ⟨frames.trans ih.1, counter.trans ih.2.1, mem.trans ih.2.2⟩

/-- A post-join ordinary load reads the byte at its effective address.
    Pre-fill contents are arbitrary, including for bytes never initialized. -/
def ObservedBytes {N : Usize} (out : PhysicalReturn N) (xmss fors : Nat)
    (initialBytes : Nat → Option U8) (image : Copies) : Prop :=
  ∀ i<xmss+fors, ∀ k : Fin N.val,
    let addr := out.payloadByte xmss i k.val
    (out.payloadAt xmss i (out.layoutAt xmss i).payload).val[k.val]? = (image addr).getD (initialBytes addr)

theorem ByteClock.visible {N : Usize} {jobs : TypedPlan N} {out : PhysicalReturn N}
    {trace : Nat → State N} {image : Nat → Copies} {ordered : ByteStore N → Prop} {actor : Nat} {v : Array U8 N}
    (clock : ByteClock jobs out xmss fors trace image admitted)
    (g : ArrayGeometry xmss fors out) (starts : trace 0 = initial workers)
    (obs : ObservedBytes out xmss fors initialBytes (image last))
    (actual : (trace last).cells i = .complete actor v) (inside : i<xmss+fors) (k : Fin N.val) :
    HeapByte out xmss fors
      (fun s => s.OccurredOn jobs (fun t => (trace t).view jobs) admitted (xmss+fors) last)
      ordered (out.payloadByte xmss i k.val) ((out.payloadAt xmss i (out.layoutAt xmss i).payload).val[k.val]?) := by
  have stored := clock.agrees starts g last i inside k
  simp [actual] at stored
  let projected := fun t => (trace t).view jobs
  have moves := clock.machine.owned starts
  have history := moves.slot_history (by simp [starts,State.view,initial]) i
  have completed : (projected last).cells i = .complete actor v := actual
  obtain ⟨_,u,t,_,before,early,_,copy,_⟩ := history.publication completed
  exact .data (.copied ⟨u,actor,i,k,v⟩ ⟨Nat.lt_trans before early,inside,copy⟩ rfl
    (by simpa [stored] using obs i inside k))

open ParallelCached.CopyProgram

private theorem store_preserves (out : PhysicalReturn N) (v : Array U8 N) (lanes : List (Fin N.val))
    (present : mem addr ≠ none) : lanes.foldl (laneStore out xmss slot v) mem addr ≠ none := by
  induction lanes generalizing mem with
  | nil => exact present
  | cons k rest ih =>
    apply ih
    by_cases eq : addr = out.payloadByte xmss slot k.val <;> simp_all [laneStore, Function.update]

private theorem store_present (out : PhysicalReturn N) (v : Array U8 N) {k : Fin N.val}
    (lanes : List (Fin N.val)) (contains : k ∈ lanes) :
    lanes.foldl (laneStore out xmss slot v) mem (out.payloadByte xmss slot k.val) ≠ none := by
  induction lanes generalizing mem with
  | nil => contradiction
  | cons first rest ih =>
    rcases List.mem_cons.mp contains with rfl | tail
    · exact store_preserves out v rest (by simp [laneStore])
    · exact ih tail

/-- The cursor counts the stores already executed by this cell's callback.
    Other callbacks can execute arbitrary instructions between its stores. -/
inductive ProgramTick (jobs : TypedPlan N) (out : PhysicalReturn N) (xmss fors : Nat)
    (program : Nat → Program N.val) : Nat → State N → Copies → (Nat → Nat) →
      State N → Copies → (Nat → Nat) → Prop where
  | store (s : State N) (mem : Copies) (pc : Nat → Nat)
      (instruction : (program slot)[pc slot]? = some lanes)
      (source : s.frames[a]? = some (.write ((slot,v)::tail))) (inside : slot<xmss+fors)
      (owner : s.cells slot = .running a v) :
    ProgramTick jobs out xmss fors program a s mem pc s (lanes.foldl (laneStore out xmss slot v) mem)
      (Function.update pc slot (pc slot+1))
  | machine (step : Step jobs a s nextState) (mem : Copies) (pc : Nat → Nat)
      (finished : ∀ i<xmss+fors, ∀ actor v, s.cells i = .running actor v →
        nextState.cells i = .written actor v → pc i = (program i).length) :
    ProgramTick jobs out xmss fors program a s mem pc nextState mem pc

private def Prefix (out : PhysicalReturn N) (xmss : Nat) (program : Nat → Program N.val)
    (mem : Copies) (pc : Nat → Nat) :=
  ∀ i n, n < pc i → ∀ (h : n < (program i).length) (k : Fin N.val), k ∈ (program i)[n] →
    mem (out.payloadByte xmss i k.val) ≠ none

private theorem ProgramTick.prefix {out : PhysicalReturn N}
    (tick : ProgramTick jobs out xmss fors program a s mem pc nextState afterMem nextPC)
    (prior : Prefix out xmss program mem pc) : Prefix out xmss program afterMem nextPC := by
  cases tick with
  | machine => exact prior
  | @store slot lanes a v tail s mem pc instruction source inside owner =>
    intro i n before h k member
    by_cases same : i = slot
    · subst i
      simp at before
      by_cases earlier : n < pc slot
      · exact store_preserves out v lanes (prior slot n earlier h k member)
      · have eq : n = pc slot := by omega
        subst n
        have atPC := List.getElem?_eq_getElem h
        rw [atPC] at instruction
        obtain rfl := Option.some.inj instruction
        exact store_present out v _ member
    · exact store_preserves out v lanes (prior i n (by simpa [Function.update,same] using before) h k member)

structure ProgramClock (jobs : TypedPlan N) (out : PhysicalReturn N) (xmss fors : Nat)
    (trace : Nat → State N) (image : Nat → Copies) (admitted : Nat → Nat → Prop) where
  program : Nat → Program N.val
  checked : ∀ i<xmss+fors, check (program i) = true
  cursor : Nat → Nat → Nat
  entry : cursor 0 = fun _ => 0
  fresh : image 0 = fun _ => none
  moves : ∀ t, (trace (t+1) = trace t ∧ image (t+1) = image t ∧ cursor (t+1) = cursor t) ∨
    ∃ a, admitted t a ∧ ProgramTick jobs out xmss fors program a
      (trace t) (image t) (cursor t) (trace (t+1)) (image (t+1)) (cursor (t+1))

theorem ProgramClock.bytes (clock : ProgramClock jobs out xmss fors trace image admitted) :
    ByteClock jobs out xmss fors trace image admitted := by
  have covered (t : Nat) : Prefix out xmss clock.program (image t) (clock.cursor t) := by
    induction t with
    | zero => simp [Prefix, clock.entry]
    | succ t ih =>
      rcases clock.moves t with ⟨_,mem,pc⟩ | ⟨_,_,step⟩
      · rwa [mem,pc]
      · exact step.prefix ih
  refine ⟨clock.fresh, ?_⟩
  intro t
  rcases clock.moves t with ⟨s,mem,_⟩ | ⟨a,allowed,took⟩
  · exact .inl ⟨s,mem⟩
  · have lift {s post : State _} {mem afterMem pc nextPC}
        (tick : ProgramTick jobs out xmss fors clock.program a s mem pc post afterMem nextPC)
        (prior : Prefix out xmss clock.program mem pc) : ByteTick jobs out xmss fors a s mem post afterMem := by
      cases tick with
      | store s mem pc instruction source inside owner => exact .store s mem _ source inside owner
      | machine step mem pc finished =>
        apply ByteTick.machine step mem
        intro i inside actor v running written k
        obtain ⟨n,h,member⟩ := covers _ (clock.checked i inside) k
        exact prior i n ((finished i inside actor v running written) ▸ h) h k member
    exact .inr ⟨a,allowed,lift took (covered t)⟩

/-- Only allocated cells have physical flag addresses. -/
structure FlagReads (jobs : TypedPlan N) (out : PhysicalReturn N) (xmss fors : Nat)
    (dispatch : PostJoin.Dispatch) (trace : Nat → FillState N) (admitted : Nat → Nat → Prop) (last : Nat) where
  load : ∀ i, i<xmss+fors → FlagLoad trace last i
  loaded : ∀ i (hi : i<xmss+fors), out.flagAt xmss i (out.layoutAt xmss i).flag = (load i hi).word
  coherence : ∀ i (hi : i<xmss+fors),
    FillOrder jobs dispatch trace admitted last (.complete i) (.loadFlag i) →
    ∀ t<last, ∀ actor, admitted t actor →
      FillStep jobs actor (.cell i .release) (trace t) (trace (t+1)) →
      flagIndex ((trace (t+1)).1.cells i) ≤ flagIndex ((trace (load i hi).sourceTime).1.cells i)

private def FlagReads.observation {trace : Nat → FillState N}
    (flags : FlagReads jobs out xmss fors dispatch trace admitted last)
    (moves : FillMoves jobs trace admitted) (starts : trace 0=FillState.initial (dispatch.workers+1))
    (inside : ∀ i v, (trace last).1.heap.cells i=some v → i<xmss+fors) :
    PostJoin.FlagObservation dispatch (trace last).1.heap.cells (out.layoutAt xmss) (out.flagAt xmss)
      (releasedBy jobs dispatch trace admitted last) := by
  let load (i : Nat) : FlagLoad trace last i := if hi : i<xmss+fors then flags.load i hi
    else ⟨last,Nat.le_refl _,((trace last).1.cells i).word,rfl⟩
  let observed := moves.flag_observation starts (out.layoutAt xmss) (fun i _ => (load i).word)
    load (fun _ => rfl) (by
      intro i hb t early actor allowed step
      by_cases hi : i<xmss+fors
      · simpa [load,hi] using flags.coherence i hi hb t early actor allowed step
      · simpa [load,hi] using moves.flag_order (i:=i) (Nat.succ_le_of_lt early))
  refine { observed with observedFlag := ?_ }
  intro i v live
  have hi := inside i v live
  exact (flags.loaded i hi).trans (by simpa [load,hi] using observed.observedFlag i v live)

/-- Machine observations for the queue actually prepared by the signer.
    The worker semantics, queue capacity and coverage are supplied by the
    extracted signer proof when the observations are consumed. -/
structure Recorded (computed : Result (TypedPlan N))
    (pool : slhdsa.ParallelKeygenHost.PoolOutcome) (limit xmss fors : Nat) (heap : CachePoolHeap N) where
  jobs : TypedPlan N
  queue : computed = Result.ok jobs
  out : PhysicalReturn N
  samePool : out.pool = pool
  resultHeap : out.readHeap xmss fors = heap
  geometry : ArrayGeometry xmss fors out
  dispatch : PostJoin.Dispatch
  coherent : dispatch.Coherence
  count : slhdsa.ParallelKeygenHost.participants out.pool limit = dispatch.workers+1
  trace : Nat → State N
  admitted : Nat → Nat → Prop
  image : Nat → Copies
  program : ProgramClock jobs out xmss fors trace image admitted
  starts : trace 0 = initial (dispatch.workers+1)
  last : Nat
  done : (trace last).frames = List.replicate (dispatch.workers+1) .returned
  counter : ∃ u ≥ last, out.counter = (trace u).counter.val
  flags : FlagReads jobs out xmss fors dispatch (fun t => ((trace t).view jobs).erase) admitted last
  initialBytes : Nat → Option U8
  observed : ∀ i<xmss+fors, ∀ k : Fin N.val, ∃ u ≥ last,
    let addr := out.payloadByte xmss i k.val
    (out.payloadAt xmss i (out.layoutAt xmss i).payload).val[k.val]? = (image u addr).getD (initialBytes addr)

theorem Recorded.returned {jobs : TypedPlan N} {run : Writes N → Worker N} (raw : Recorded computed pool limit xmss fors heap)
    (ready : computed = Result.ok jobs) (steps : EachInstruction jobs run)
    (capacity : jobs.length+slhdsa.ParallelKeygenHost.participants pool limit<Usize.max)
    (cover : (jobs.flatten.map Prod.fst).Perm (List.range (xmss+fors))) :
    ParallelWorkerPool.Returned pool limit (run []) start heap := by
  have eq : jobs = raw.jobs := by simpa using ready.symm.trans raw.queue
  subst jobs
  have count := raw.count
  rw [raw.samePool] at count
  rw [count] at capacity
  let clock := raw.program.bytes
  obtain ⟨sample,later,counter⟩ := raw.counter
  rw [(clock.after_join raw.done later).2.1] at counter
  have observed : ObservedBytes raw.out xmss fors raw.initialBytes (raw.image raw.last) := by
    intro i hi k
    obtain ⟨u,after,load⟩ := raw.observed i hi k
    simpa only [(clock.after_join raw.done after).2.2] using load
  let moves := clock.machine
  let fill := moves.sourceFill run steps raw.geometry raw.dispatch raw.coherent raw.count raw.trace raw.admitted
    raw.starts raw.last raw.done
  have stopped : (fill.trace raw.last).frames = List.replicate (raw.dispatch.workers+1) .returned := by
    change (raw.trace raw.last).frames.map _ = _
    simp [raw.done,Local.view]
  let projected := fun t => (fill.trace t).erase
  have initial : projected 0 = FillState.initial (raw.dispatch.workers+1) := by change (fill.trace 0).erase = _; rw [fill.starts]; rfl
  have inside (i : Nat) (v : Array U8 N) (live : (projected raw.last).1.heap.cells i=some v) :
      i<xmss+fors := (fill.terminal_slots_iff raw.last stopped capacity cover i).mp ⟨v,live⟩
  let obs := raw.flags.observation fill.moves.erase initial inside
  have result := fill.moves.erase.physical_return run steps raw.out limit xmss fors raw.geometry
    raw.dispatch raw.coherent raw.count cover capacity projected raw.admitted initial raw.last stopped counter obs (by
      intro i hi hb k hk
      obtain ⟨actor,v,complete⟩ := fill.terminal_range _ stopped capacity cover i hi
      have read := clock.visible (ordered := fun s => FillOrder raw.jobs raw.dispatch projected raw.admitted raw.last
        (.writePayload s.slot) (.readPayload i)) raw.geometry raw.starts observed complete hi ⟨k,hk⟩
      exact fill.byte_sources raw.last stopped capacity cover i hi hb ⟨k,hk⟩ (read.data_at raw.geometry hi hk))
  simpa only [raw.samePool,raw.resultHeap] using result.1

end CacheopsRust.cache.parallelSign.CachePoolHeap.Replay.MachineFill
