import Shakebatch.ForsDispatch
/-! `shake::fors::fors_sign` as the batched builds compile it.

With the feature `platform-sha2`, `fors_node` first asks whether the subtree can
be built by the horizontal batch (`fors_batch::fors_subtree_horiz`): the parallel
signer calls `fors_node` for whole subtrees. `fors_sign` reaches `fors_node` only
after the same availability test has answered no, so it never takes that branch.

This file states the program with the branch and proves it equal to the one
`ForsDispatch.lean` is about. The equality holds for any number of lanes and
does not depend on what `fors_subtree_horiz` returns: here it stands as a call
that fails, so a theorem that gives `fors_sign` a result also shows the call is
not made. -/
open Aeneas Aeneas.Std Result ControlFlow Error
open slhdsa
namespace slhdsa.ShakeBatch.Subtree
set_option linter.concreteInstances false
noncomputable section
variable [machine : Machine] (available : Usize → Result Bool) (lanes : Usize)

/-- Stands for `shake::fors_batch::fors_subtree_horiz`. -/
def shake.fors_batch.fors_subtree_horiz {N : Std.Usize} (_sk _seed : Array Std.U8 N)
    (_adrs : address.Adrs) (_i _z : Std.U32) : Result (Array Std.U8 N) := fail .panic

def shake.fors.fors_node
  {N : Std.Usize} (sk : Array Std.U8 N) (i : Std.U32) (z : Std.U32)
  (seed : Array Std.U8 N) (adrs : address.Adrs) :
  Result (Array Std.U8 N)
  := do
  if z >= 3#u32
  then
    if lanes = 8#usize
    then
      let b ← available N
      if b
      then shake.fors_batch.fors_subtree_horiz sk seed adrs i z
      else
        let a ← address.Adrs.with_word2 adrs z
        let a1 ← address.Adrs.with_word3 a i
        if z = 0#u32
        then
          let a2 ← shake.fors.fors_sk_gen sk seed adrs i
          shake.hash.thash seed a1 a2
        else
          let i1 ← 2#u32 * i
          let i2 ← z - 1#u32
          let left ← shake.fors.fors_node sk i1 i2 seed adrs
          let i3 ← i1 + 1#u32
          let right ← shake.fors.fors_node sk i3 i2 seed adrs
          shake.hash.thash_pair seed a1 left right
    else
      let a ← address.Adrs.with_word2 adrs z
      let a1 ← address.Adrs.with_word3 a i
      if z = 0#u32
      then
        let a2 ← shake.fors.fors_sk_gen sk seed adrs i
        shake.hash.thash seed a1 a2
      else
        let i1 ← 2#u32 * i
        let i2 ← z - 1#u32
        let left ← shake.fors.fors_node sk i1 i2 seed adrs
        let i3 ← i1 + 1#u32
        let right ← shake.fors.fors_node sk i3 i2 seed adrs
        shake.hash.thash_pair seed a1 left right
  else
    let a ← address.Adrs.with_word2 adrs z
    let a1 ← address.Adrs.with_word3 a i
    if z = 0#u32
    then
      let a2 ← shake.fors.fors_sk_gen sk seed adrs i
      shake.hash.thash seed a1 a2
    else
      let i1 ← 2#u32 * i
      let i2 ← z - 1#u32
      let left ← shake.fors.fors_node sk i1 i2 seed adrs
      let i3 ← i1 + 1#u32
      let right ← shake.fors.fors_node sk i3 i2 seed adrs
      shake.hash.thash_pair seed a1 left right
partial_fixpoint

def shake.fors.fors_sign_loop0_loop0.body
  {N : Std.Usize} (sk_seed : Array Std.U8 N) (seed : Array Std.U8 N)
  (adrs : address.Adrs) (a : Std.U32) (i : Std.U32) (idx : Std.U32)
  (sig : alloc.vec.Vec Std.U8) (j : Std.U32) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U32) (alloc.vec.Vec
    Std.U8))
  := do
  if j < a
  then
    let i1 ← idx >>> j
    let s ← lift (i1 ^^^ 1#u32)
    let i2 ← a - j
    let i3 ← i <<< i2
    let i4 ← i3 + s
    let node ← shake.fors.fors_node available lanes sk_seed i4 j seed adrs
    let s1 ← lift (Array.to_slice node)
    let sig1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 sig s1
    let j1 ← j + 1#u32
    ok (cont (sig1, j1))
  else ok (done sig)

def shake.fors.fors_sign_loop0_loop0
  {N : Std.Usize} (sk_seed : Array Std.U8 N) (seed : Array Std.U8 N)
  (adrs : address.Adrs) (a : Std.U32) (sig : alloc.vec.Vec Std.U8)
  (i : Std.U32) (idx : Std.U32) (j : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (sig1, j1) => shake.fors.fors_sign_loop0_loop0.body available lanes sk_seed seed adrs
      a i idx sig1 j1)
    (sig, j)

def shake.fors.fors_sign_loop0.body
  {N : Std.Usize} (i : Std.U32) (sk_seed : Array Std.U8 N)
  (seed : Array Std.U8 N) (adrs : address.Adrs) (a : Std.U32)
  (indices : alloc.vec.Vec Std.U32) (sig : alloc.vec.Vec Std.U8) (i1 : Std.U32)
  :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U32) (alloc.vec.Vec
    Std.U8))
  := do
  if i1 < i
  then
    let i2 ← lift (UScalar.cast .Usize i1)
    let idx ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        indices i2
    let i3 ← i1 <<< a
    let i4 ← i3 + idx
    let sk ← shake.fors.fors_sk_gen sk_seed seed adrs i4
    let s ← lift (Array.to_slice sk)
    let sig1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 sig s
    let sig2 ←
      shake.fors.fors_sign_loop0_loop0 available lanes sk_seed seed adrs a sig1 i1 idx 0#u32
    let i5 ← i1 + 1#u32
    ok (cont (sig2, i5))
  else ok (done sig)

def shake.fors.fors_sign_loop0
  {N : Std.Usize} (i : Std.U32) (sk_seed : Array Std.U8 N)
  (seed : Array Std.U8 N) (adrs : address.Adrs) (a : Std.U32)
  (indices : alloc.vec.Vec Std.U32) (sig : alloc.vec.Vec Std.U8) (i1 : Std.U32)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (sig1, i2) => shake.fors.fors_sign_loop0.body available lanes i sk_seed seed adrs a
      indices sig1 i2)
    (sig, i1)

def shake.fors.fors_sign
  {N : Std.Usize} (p : params.Params) (md : Slice Std.U8)
  (sk_seed : Array Std.U8 N) (seed : Array Std.U8 N) (adrs : address.Adrs) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .Usize p.k)
  let indices ← util.base_2b md p.a i
  let b ← available N
  if b
  then
    let s := alloc.vec.Vec.deref indices
    ShakeBatch.shake.fors_batch.sign p s sk_seed seed adrs
  else
    shake.fors.fors_sign_loop0 available lanes p.k sk_seed seed adrs p.a indices
      (alloc.vec.Vec.new Std.U8) 0#u32

omit machine in
/-- Where the batch is not available, `fors_node` is the scalar recursion. -/
theorem fors_node_eq {N : Usize} (off : available N = .ok false) (sk seed : Array U8 N)
    (adrs : address.Adrs) (i z : U32) :
    shake.fors.fors_node available lanes sk i z seed adrs = slhdsa.shake.fors.fors_node sk i z seed adrs := by
  suffices h : ∀ (n : Nat) (i z : U32), z.val = n →
      shake.fors.fors_node available lanes sk i z seed adrs = slhdsa.shake.fors.fors_node sk i z seed adrs from
    h z.val i z rfl
  intro n
  induction n with
  | zero =>
    intro i z hz
    have z0 : z = 0#u32 := by scalar_tac
    subst z0
    unfold shake.fors.fors_node slhdsa.shake.fors.fors_node
    simp
  | succ n ih =>
    intro i z hz
    obtain ⟨z', hsub, hz'⟩ := spec_imp_exists (U32.sub_spec (x := z) (y := 1#u32) (by scalar_tac))
    have step : ∀ i, shake.fors.fors_node available lanes sk i z' seed adrs =
        slhdsa.shake.fors.fors_node sk i z' seed adrs := fun i => ih i z' (by scalar_tac)
    unfold shake.fors.fors_node slhdsa.shake.fors.fors_node
    simp only [off, hsub, bind_ok, step, Bool.false_eq_true, ite_false, ite_self]

omit machine in
theorem fors_sign_loop0_eq {N : Usize} (off : available N = .ok false) (k : U32) (sk seed : Array U8 N)
    (adrs : address.Adrs) (a : U32) (indices : alloc.vec.Vec U32) (sig : alloc.vec.Vec U8) (i : U32) :
    shake.fors.fors_sign_loop0 available lanes k sk seed adrs a indices sig i =
      slhdsa.shake.fors.fors_sign_loop0 k sk seed adrs a indices sig i := by
  have node := fors_node_eq available lanes off sk seed adrs
  have inner : ∀ sig i idx j, shake.fors.fors_sign_loop0_loop0 available lanes sk seed adrs a sig i idx j =
      slhdsa.shake.fors.fors_sign_loop0_loop0 sk seed adrs a sig i idx j := by
    intro sig i idx j
    unfold shake.fors.fors_sign_loop0_loop0 slhdsa.shake.fors.fors_sign_loop0_loop0
    simp only [shake.fors.fors_sign_loop0_loop0.body, slhdsa.shake.fors.fors_sign_loop0_loop0.body, node]
  unfold shake.fors.fors_sign_loop0 slhdsa.shake.fors.fors_sign_loop0
  simp only [shake.fors.fors_sign_loop0.body, slhdsa.shake.fors.fors_sign_loop0.body, inner]

/-- The program with the subtree branch is the program without it. -/
theorem fors_sign_eq {N : Usize} (p : params.Params) (md : Slice U8) (sk seed : Array U8 N)
    (adrs : address.Adrs) (on : Bool) (select : available N = .ok on) :
    shake.fors.fors_sign available lanes p md sk seed adrs =
      ShakeBatch.shake.fors.fors_sign available p md sk seed adrs := by
  unfold shake.fors.fors_sign ShakeBatch.shake.fors.fors_sign
  cases on with
  | true => simp only [select, bind_ok, ite_true]
  | false => simp only [select, bind_ok, Bool.false_eq_true, ite_false, fors_sign_loop0_eq available lanes select]

theorem sign_dispatched [stream : Stream] [correct : StreamCorrect] {N : Usize} (p : slhdsa.params.Params) (hp : PN p N) (md : Slice U8)
    (sk seed : Array U8 N) (a : address.Adrs) (hmd : md.length=(p.k.val*p.a.val+7)/8)
    (on : Bool) (select : available N=.ok on)
    (perms : on=true → PermutationCorrect) (width : on=true → 0 < machine.width.val) :
    shake.fors.fors_sign available lanes p md sk seed a ⦃ out =>
      bytes out.val=Spec.forsSign (Shake.params p) (bytes md.val) (bytes sk.val) (bytes seed.val) (adrsS a) ∧
      out.length=p.k.val*(1+p.a.val)*N.val ⦄ := by
  rw [fors_sign_eq available lanes p md sk seed a on select]
  exact ShakeBatch.sign_dispatched available p hp md sk seed a hmd on select perms width

end
end slhdsa.ShakeBatch.Subtree
