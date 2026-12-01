namespace PhysicalPrehash
open Aeneas Aeneas.Std Result
open slhdsa.ParallelCaller.Sh
open slhdsa.prehash.digest
open PrehashDigestRust

/-- The SHAKE branch of the extracted HashSLH-DSA frontend, with its inner
signer supplied by the traced worker invocation. -/
def prehashedRequest (digest ctx : Slice U8) (ph : prehash.PreHash)
    (sign : Slice U8 → Result (alloc.vec.Vec U8)) := do
  let frame ← prehash.format_prehash_message ctx ph digest
  match frame with
  | none => ok none
  | some (mp,len) =>
    let s ← core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) mp ⟨len⟩
    let sig ← sign s
    ok (some sig)

def hashRequest (m ctx : Slice U8) (ph : prehash.PreHash) (sign : Slice U8 → Result (alloc.vec.Vec U8)) := do
  if Slice.len ctx>255#usize then ok none
  else
    let (digest,len) ← prehash.PreHash.hash_stack ph m
    let s ← core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) digest ⟨len⟩
    prehashedRequest s ctx ph sign

theorem prehashed_source {N} (p : params.Params) (digest ctx sk : Slice U8) (ph : prehash.PreHash) (rnd : Array U8 N) :
    prehashedRequest digest ctx ph (fun s => PrehashDigestRust.shake.slh.slh_sign_internal p s sk rnd) =
      prehash.hash_slh_sign_prehashed .Shake p digest ctx ph sk rnd := by
  unfold prehashedRequest prehash.hash_slh_sign_prehashed
  congr 1
  funext o; cases o with
  | none => rfl
  | some pair => cases pair; rfl

theorem hash_source {N} (p : params.Params) (m ctx sk : Slice U8) (ph : prehash.PreHash) (rnd : Array U8 N) :
    hashRequest m ctx ph (fun s => PrehashDigestRust.shake.slh.slh_sign_internal p s sk rnd) =
      prehash.hash_slh_sign .Shake p m ctx ph sk rnd := by
  unfold hashRequest prehash.hash_slh_sign
  dsimp only
  split
  · rfl
  congr 1
  funext pair; cases pair
  congr 1; funext field; exact prehashed_source p field ctx sk ph rnd

private theorem prehashed_agrees {sign reference : Slice U8 → Result (alloc.vec.Vec U8)}
    (agree : ∀ msg,Agrees (sign msg) (reference msg)) (d ctx : Slice U8) (ph : prehash.PreHash) :
    Agrees (prehashedRequest d ctx ph sign) (prehashedRequest d ctx ph reference) := by
  unfold prehashedRequest
  apply agrees_prefix; intro o
  cases o with
  | none => exact fun _ => id
  | some pair =>
    apply agrees_prefix; intro s
    exact agrees_bind (agree s) (fun _ _ => id)

private theorem hash_agrees {sign reference : Slice U8 → Result (alloc.vec.Vec U8)}
    (agree : ∀ msg,Agrees (sign msg) (reference msg)) (m ctx : Slice U8) (ph : prehash.PreHash) :
    Agrees (hashRequest m ctx ph sign) (hashRequest m ctx ph reference) := by
  unfold hashRequest; split
  · exact fun _ => id
  · apply agrees_prefix; rintro ⟨buf,len⟩
    apply agrees_prefix; intro s; exact prehashed_agrees agree s ctx ph

def packed (p : slhdsa.params.Params) : params.Params := ⟨p.n,p.h,p.d,p.hp,p.a,p.k,p.m⟩

theorem normal_prehashed {N} (p : slhdsa.params.Params) (pn : slhdsa.PN p N)
    (d ctx sk : Slice U8) (ph : prehash.PreHash) (rnd : Array U8 N) (size : sk.length=4*N.val)
    (sign : Slice U8 → Result (alloc.vec.Vec U8)) (agree : ∀ s,Agrees (sign s)
      (slhdsa.shake.slh.slh_sign_internal p s sk rnd)) {out} (run : prehashedRequest d ctx ph sign=ok out) :
    out.map (fun v => slhdsa.bytes v.val)=Spec.PreHash.hashSlhSignPrehashed (slhdsa.Shake.params p)
      (slhdsa.bytes d.val) (slhdsa.bytes ctx.val) (preHashS ph) (slhdsa.bytes sk.val) (slhdsa.bytes rnd.val) := by
  have observed := prehashed_agrees agree d ctx ph _ run
  have sourceRun := (prehashed_source (packed p) d ctx sk ph rnd).symm.trans observed
  obtain ⟨sig,executed,verified⟩ := slhdsa.spec_imp_exists (hash_slh_sign_prehashed_spec .Shake (packed p) pn d ctx ph sk rnd size)
  have eq := Result.ok_injective (executed.symm.trans sourceRun)
  exact eq ▸ verified

theorem normal_hashed {N} (p : slhdsa.params.Params) (pn : slhdsa.PN p N)
    (m ctx sk : Slice U8) (ph : prehash.PreHash) (rnd : Array U8 N) (size : sk.length=4*N.val) (room : HashRoom ph m.length)
    (sign : Slice U8 → Result (alloc.vec.Vec U8)) (agree : ∀ s,Agrees (sign s)
      (slhdsa.shake.slh.slh_sign_internal p s sk rnd)) {out} (run : hashRequest m ctx ph sign=ok out) :
    out.map (fun v => slhdsa.bytes v.val)=Spec.PreHash.hashSlhSign (slhdsa.Shake.params p)
      (slhdsa.bytes m.val) (slhdsa.bytes ctx.val) (preHashS ph) (slhdsa.bytes sk.val) (slhdsa.bytes rnd.val) := by
  have observed := hash_agrees agree m ctx ph _ run
  have sourceRun := (hash_source (packed p) m ctx sk ph rnd).symm.trans observed
  obtain ⟨sig,executed,verified⟩ := slhdsa.spec_imp_exists (hash_slh_sign_spec .Shake (packed p) pn m ctx ph sk rnd size room)
  have eq := Result.ok_injective (executed.symm.trans sourceRun)
  exact eq ▸ verified

end PhysicalPrehash
