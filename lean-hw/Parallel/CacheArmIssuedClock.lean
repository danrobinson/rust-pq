import Parallel.CacheArmCellStores
import Parallel.CacheArmCallbackWords

namespace CacheopsRust.cache.parallelSign.CachePoolHeap.Replay.MachineFill
open Aeneas Aeneas.Std ParallelCached.CopyProgram

/-- One observation in a call's event order. A pair store has two
    addressable operand parts at the same instruction site. -/
inductive Issued (N : Usize) where
  | other
  | machine (actor : Nat)
  | store (actor slot : Nat) (site : StoreSite) (word : Nat) (input : Array U8 N)

namespace Issued

/-- The number of earlier copy rows issued to each result slot. -/
def cursor (log : Nat → Issued N) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | t+1 => match log t with
    | .store _ slot _ _ _ => Function.update (cursor log t) slot (cursor log t slot+1)
    | _ => cursor log t

/-- Replay writes from the captured input and the decoded register operands. -/
def image (log : Nat → Issued N) (out : PhysicalReturn N) (xmss : Nat)
    (code : Nat → List (Transfer N.val)) : Nat → Copies
  | 0 => fun _ => none
  | t+1 => match log t with
    | .store _ slot _ _ input =>
      let row := ((decodedOperands (code slot))[cursor log t slot]?).getD []
      row.foldl (operandStore out xmss slot input) (image log out xmss code t)
    | _ => image log out xmss code t

/-- Local obligations for classifying issued instructions. Both the
    expected row index and the byte image are computed from the log. -/
structure Classified (log : Nat → Issued N) (jobs : TypedPlan N) (out : PhysicalReturn N)
    (xmss fors : Nat) (trace : Nat → State N) (admitted : Nat → Nat → Prop) where
  text : Nat → Option Nat
  body : Nat → CallbackWords
  fetched : ∀ i < xmss+fors, ∀ pc w, (body i).wordAt pc = some w → text pc = some w
  checked : ∀ i < xmss+fors, (body i).check N.val = true
  other : ∀ t, log t = .other → trace (t+1) = trace t
  machine : ∀ t a, log t = .machine a → admitted t a ∧ Step jobs a (trace t) (trace (t+1)) ∧
    ∀ i < xmss+fors, ∀ actor v, (trace t).cells i = .running actor v →
      (trace (t+1)).cells i = .written actor v → cursor log t i = ((body i).storeSites N.val).length
  store : ∀ t a i site word v, log t = .store a i site word v →
    admitted t a ∧ i < xmss+fors ∧ ((body i).storeSites N.val)[cursor log t i]? = some (site,word) ∧
    trace (t+1) = trace t ∧ (∃ tail, (trace t).frames[a]? = some (.write ((i,v)::tail))) ∧
    (trace t).cells i = .running a v

variable {N : Usize} {log : Nat → Issued N} {jobs : TypedPlan N} {out : PhysicalReturn N}
  {trace : Nat → State N}

def Classified.code (c : Classified log jobs out xmss fors trace admitted) (i : Nat) :=
  (((c.body i).decode N.val).getD ([],[])).1

def Classified.sites (c : Classified log jobs out xmss fors trace admitted) (i : Nat) :=
  (c.body i).storeSites N.val

theorem Classified.accepted (c : Classified log jobs out xmss fors trace admitted) (hi : i < xmss+fors) :
    accepts (c.code i) = true := by
  obtain ⟨_,_,decoded,valid,_⟩ := CallbackWords.checked (c.checked i hi)
  simpa [code,decoded] using valid

theorem Classified.linked (c : Classified log jobs out xmss fors trace admitted) (hi : i < xmss+fors) :
    armSites (c.code i) (c.sites i) = true := by
  obtain ⟨_,_,decoded,_,valid⟩ := CallbackWords.checked (c.checked i hi)
  simpa [code,sites,CallbackWords.storeSites,decoded] using valid

theorem Classified.fetch_store {v : Array U8 N} (c : Classified log jobs out xmss fors trace admitted)
    (issued : log t = .store a i site w v) : c.text site.1 = some w := by
  obtain ⟨_,live,hit,_⟩ := c.store t a i site w v issued
  exact c.fetched i live _ _ (CallbackWords.store_word (c.checked i live) (List.mem_of_getElem? hit))

private theorem site_length {code : List (Transfer w)} {sites : List (StoreSite × Nat)}
    (ok : armSites code sites = true) : sites.length = (decodedOperands code).length := by
  have lens := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (armSites_sound ok).1).1).1
  simpa using lens

def Classified.program (c : Classified log jobs out xmss fors trace admitted) :
    ProgramClock jobs out xmss fors trace (image log out xmss c.code) admitted where
  code := c.code
  checked := fun _ hi => c.accepted hi
  cursor := cursor log
  entry := rfl
  fresh := rfl
  moves := by
    intro t
    cases h : log t with
    | other => exact .inl ⟨c.other t h, by simp [image,h], by simp [cursor,h]⟩
    | machine a =>
      obtain ⟨allow,step,done⟩ := c.machine t a h
      refine .inr ⟨a,allow,?_⟩
      simp only [image,cursor,h]
      exact .machine step _ _ (fun i hi actor v old new =>
        (done i hi actor v old new).trans (site_length (c.linked hi)))
    | store a i site word v =>
      obtain ⟨allow,hi,hit,st,⟨tail,frame⟩,owner⟩ := c.store t a i site word v h
      change (c.sites i)[cursor log t i]? = some (site,word) at hit
      have bound : cursor log t i < (c.sites i).length := by
        by_contra! outside
        simp [List.getElem?_eq_none outside] at hit
      rw [site_length (c.linked hi)] at bound
      refine .inr ⟨a,allow,?_⟩
      simp only [st,image,cursor,h,List.getElem?_eq_getElem bound,Option.getD_some]
      exact .store _ _ _ (List.getElem?_eq_getElem bound) frame hi owner

/-- A byte in the address range of an issued linked store occurs in the
    decoded operand row. This includes the second part of a pair store. -/
theorem Classified.storeAt {N : Usize} {log : Nat → Issued N} {v : Array U8 N}
    {jobs : TypedPlan N} {out : PhysicalReturn N} {trace : Nat → State N}
    (c : Classified log jobs out xmss fors trace admitted)
    (issued : log t = .store a i site word v) (lane : Fin N.val)
    (range : armStoreRow word site.2 = some (offset,len))
    (lo : offset ≤ lane.val) (hi : lane.val < offset+len) :
    c.program.StoreAt t i lane := by
  obtain ⟨_,live,hit,_⟩ := c.store t a i site word v issued
  change (c.sites i)[cursor log t i]? = some (site,word) at hit
  have bound : cursor log t i < (c.sites i).length := by
    by_contra! outside
    simp [List.getElem?_eq_none outside] at hit
  have br := bound
  rw [site_length (c.linked live)] at br
  let row := (decodedOperands (c.code i))[cursor log t i]
  have entry : ((site,word),row) ∈ (c.sites i).zip (decodedOperands (c.code i)) := by
    apply List.mem_of_getElem? (i := cursor log t i)
    exact List.getElem?_zip_eq_some.mpr ⟨hit,List.getElem?_eq_getElem br⟩
  obtain ⟨off,n,decoded,lanes⟩ := (armSites_sound (c.linked live)).2 _ entry
  rw [range] at decoded
  cases decoded
  have member : lane.val ∈ row.map (fun p => p.1.val) := by
    rw [lanes]
    exact List.mem_map.mpr ⟨lane.val-offset,List.mem_range.mpr (by omega),by omega⟩
  obtain ⟨⟨dst,src⟩,present,eq⟩ := List.mem_map.mp member
  have d : dst = lane := Fin.ext eq
  have r := (operands_sound (ParallelCached.CopyProgram.accepted (c.accepted live)).2).2 row
    (List.mem_of_getElem? (List.getElem?_eq_getElem br)) dst src present
  subst dst
  subst src
  exact ⟨by simp [Classified.program,cursor,issued],row,List.getElem?_eq_getElem br,present⟩

/-- Recover the issuing instruction and its displacement for any published byte. -/
theorem Classified.issued_store {N : Usize} {log : Nat → Issued N} {jobs : TypedPlan N}
    {out : PhysicalReturn N} {trace : Nat → State N}
    (c : Classified log jobs out xmss fors trace admitted) (lane : Fin N.val)
    (ev : c.program.StoreAt t i lane) :
    ∃ a site word v off len, log t = .store a i site word v ∧
      armStoreRow word site.2 = some (off,len) ∧ off ≤ lane.val ∧ lane.val < off+len := by
  obtain ⟨adv,row,idx,member⟩ := ev
  change cursor log (t+1) i = cursor log t i + 1 at adv
  cases h : log t with
  | other => simp [cursor,h] at adv
  | machine => simp [cursor,h] at adv
  | store a slot site word v =>
    by_cases same : i = slot
    · subst slot
      obtain ⟨_,live,hit,_⟩ := c.store t a i site word v h
      have entry : ((site,word),row) ∈ (c.sites i).zip (decodedOperands (c.code i)) :=
        List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hit,idx⟩)
      obtain ⟨off,len,range,lanes⟩ := (armSites_sound (c.linked live)).2 _ entry
      have inside := List.mem_map_of_mem (f := fun p : Fin N.val × Fin N.val => p.1.val) member
      change lane.val ∈ row.map _ at inside
      rw [lanes] at inside
      obtain ⟨j,hj,e⟩ := List.mem_map.mp inside
      have := List.mem_range.mp hj
      exact ⟨a,site,word,v,off,len,rfl,range,by omega,by omega⟩
    · simp [cursor,h,Function.update,same] at adv

/-- Identify noninitial reads-from sources using the dynamically issued
    store instruction, operand part, and address displacement. -/
structure CapturedValues {N : Usize} {log : Nat → Issued N} {jobs : TypedPlan N}
    {out : PhysicalReturn N} {trace : Nat → State N} (samples : ReadSamples out xmss fors last)
    (c : Classified log jobs out xmss fors trace admitted) (initialBytes : Nat → Option U8)
    extends SampleLoads samples jobs trace initialBytes where
  writer : ∀ i (hi : i < xmss+fors), ∀ k t, (samples.byte i hi k).source = t+1 →
    let addr := out.payloadByte xmss i k.val
    ∃ a slot site word v, ∃ lane : Fin N.val, ∃ off len,
      log t = .store a slot site word v ∧ armStoreRow word site.2 = some (off,len) ∧
      off ≤ lane.val ∧ lane.val < off+len ∧ out.payloadByte xmss slot lane.val = addr ∧
      valueAt ((samples.location addr).event (t+1)) = v.val[lane.val]?

def CapturedValues.sampleValues {N : Usize} {log : Nat → Issued N} {jobs : TypedPlan N}
    {out : PhysicalReturn N} {trace : Nat → State N} {samples : ReadSamples out xmss fors last}
    {c : Classified log jobs out xmss fors trace admitted} (cap : CapturedValues samples c initialBytes) :
    SampleValues samples c.program initialBytes where
  toSampleLoads := cap.toSampleLoads
  source := by
    intro i hi k t stamp
    obtain ⟨a,slot,site,word,v,lane,off,len,issued,range,lo,bound,addr,data⟩ := cap.writer i hi k t stamp
    obtain ⟨_,live,_,_,_,owner⟩ := c.store t a slot site word v issued
    exact ⟨slot,live,lane,a,v,addr,c.storeAt issued lane range lo bound,owner,data⟩

end Issued
end CacheopsRust.cache.parallelSign.CachePoolHeap.Replay.MachineFill
