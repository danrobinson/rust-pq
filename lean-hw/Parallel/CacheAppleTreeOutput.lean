import Parallel.CacheAppleXmssOutput

namespace CacheopsRust.cache.parallelSign.AppleAllocator
open slhdsa.cache.endtoend

def siblingWord (hp h : Nat) (leaf : BitVec 32) : BitVec 64 :=
  let sibling := ((leaf >>> (h &&& 31)) ^^^ 1).toNat
  (((-1 : BitVec 64) <<< ((hp+1-h) &&& 63)) + ((1 : BitVec 64) <<< ((hp+1) &&& 63))) +
    BitVec.ofNat 64 sibling

/-- The cache slice is a contiguous array of fixed-width nodes. The base,
    extent and lane relation describe its live borrowed representation. -/
structure TreeView (width : Nat) (nodes : List Spec.Bytes) where
  base : Nat
  memory : Nat → BitVec 8
  live : base+nodes.length*width ≤ 2^64
  sizes : ∀ i (hi : i<nodes.length), nodes[i].length=width
  data : ∀ i (hi : i<nodes.length) k (hk : k<nodes[i].length),
    memory (base+i*width+k)=nodes[i][k]

def TreeView.load (view : TreeView width nodes) (index : BitVec 64) : Option Spec.Bytes :=
  if index.toNat<nodes.length then some ((List.range width).map fun k =>
    view.memory ((BitVec.ofNat 64 view.base+index*BitVec.ofNat 64 width+BitVec.ofNat 64 k).toNat))
  else none

theorem TreeView.load_node (view : TreeView width nodes) (index : BitVec 64) (inside : index.toNat<nodes.length) :
    view.load index=some nodes[index.toNat] := by
  unfold TreeView.load
  rw [ite_eq_left inside]
  apply congrArg some
  apply List.ext_getElem (by simp [view.sizes _ inside])
  intro k hk hk'
  have small : k<width := by simpa using hk
  have endRow := Nat.mul_le_mul_right width (Nat.succ_le_of_lt inside)
  rw [Nat.succ_mul] at endRow
  have room := view.live
  have addr : view.base+index.toNat*width+k<2^64 := by omega
  have word : index*BitVec.ofNat 64 width=BitVec.ofNat 64 (index.toNat*width) := by
    simp [BitVec.ofNat_mul]
  simp only [List.getElem_map,List.getElem_range,word,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt addr]
  exact view.data _ inside k hk'

def cachedWalk (view : TreeView width nodes) (hp : Nat) (leaf : BitVec 32) :=
  walkAuth 0 (fun h _ => view.load (siblingWord hp h.toNat leaf)) hp 0 0 (BitVec.ofNat 64 hp)

/-- The native cache loop increments height and decrements the exponent
    used to find the next level. Its post-append test exits at height hp. -/
theorem cached_height_step (hp h : Nat) (levels : hp≤9) (inside : h<hp) :
    let left := BitVec.ofNat 32 (hp+1-h)
    left-1=BitVec.ofNat 32 (hp+1-(h+1)) ∧
      (left-1=1 ↔ h+1=hp) ∧ BitVec.ofNat 32 h+1=BitVec.ofNat 32 (h+1) := by
  have natStep : hp+1-h=(hp+1-(h+1))+1 := by omega
  dsimp only
  have down : BitVec.ofNat 32 (hp+1-h)-1=BitVec.ofNat 32 (hp+1-(h+1)) := by
    rw [natStep,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel ..
  rw [down,BitVec.ofNat_add]
  refine ⟨rfl,⟨fun eq => ?_,fun eq => by simp [eq]⟩,rfl⟩
  have hval := congrArg BitVec.toNat eq
  change (hp+1-(h+1))%(2^32)=1 at hval
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  omega

theorem cached_xmss_layer (p : Spec.Params) (valid : p.Valid) (sk pk message : Spec.Bytes)
    (adrs : Spec.Adrs) (leaf : BitVec 32) (bounded : leaf.toNat<2^p.hp) (nodes : List Spec.Bytes)
    (tree : SpecTreeOk p sk pk adrs nodes) (view : TreeView p.n nodes) :
    let wots := Spec.wotsSign p message sk pk {adrs.setTypeAndClear Spec.WOTS_HASH with keypair := leaf.toNat}
    ∃ rows, cachedWalk view p.hp leaf=some rows ∧
      ∀ {first last prior}, first.contains prior → Appends first (wots :: rows) last →
        last.contains (prior++Spec.xmssSign p message sk leaf.toNat pk adrs) := by
  intro wots
  let row := fun h => nodes[slhdsa.cache.pathIndex p.hp leaf.toNat h]!
  have walk := walkAuth_complete 0 0 p.hp (fun h _ => view.load (siblingWord p.hp h.toNat leaf))
    row valid.hp_pos (by have := valid.hp_le; omega)
  have step (h : Nat) (_ : 0≤h) (hh : h<0+p.hp) :
      view.load (siblingWord p.hp (BitVec.ofNat 64 h).toNat leaf)=some (row h) := by
    have live : h<p.hp := by omega
    have hi : (BitVec.ofNat 64 h).toNat=h := Nat.mod_eq_of_lt (by have := valid.hp_le; omega)
    rw [hi]
    have found := cached_auth_machine_index 64 p.hp h leaf (Or.inr rfl) valid.hp_le live bounded
    change (siblingWord p.hp h leaf).toNat=slhdsa.cache.pathIndex p.hp leaf.toNat h ∧ _ at found
    have inTree : (siblingWord p.hp h leaf).toNat<nodes.length := by rw [tree.1]; exact found.2
    rw [view.load_node _ inTree]
    have inRow : slhdsa.cache.pathIndex p.hp leaf.toNat h<nodes.length := found.1 ▸ inTree
    simp [row,found.1,List.getElem?_eq_getElem inRow]
  refine ⟨(List.range p.hp).map row,?_,?_⟩
  · simpa [cachedWalk,List.range_eq_range'] using walk (fun h lo hi => by simpa using step h lo hi)
  intro first last prior stored steps
  have bytes := steps.contents stored
  have rows : ((List.range p.hp).map row).flatten=cachedAuthPath p nodes leaf.toNat := by
    simp [row,cachedAuthPath,List.flatMap_def,slhdsa.cache.pathIndex,levelOff,Nat.shiftRight_eq_div_pow]
  rw [List.flatten_cons,rows,cachedAuthPath_eq p sk pk adrs nodes leaf.toNat bounded tree] at bytes
  exact bytes

/-- Comparing the advanced 40-byte record cursor with the saved end
    detects exactly the last layer, even if the one-past address wraps. -/
theorem layer_record_step (base : BitVec 64) (count layer : Nat) (inside : layer<count)
    (fits : count*40<2^64) :
    let cursor := base+BitVec.ofNat 64 (layer*40)
    let endPtr := base+BitVec.ofNat 64 (count*40)
    cursor+40=base+BitVec.ofNat 64 ((layer+1)*40) ∧ (cursor+40=endPtr ↔ layer+1=count) := by
  dsimp only
  have next : base+BitVec.ofNat 64 (layer*40)+40=base+BitVec.ofNat 64 ((layer+1)*40) := by
    rw [Nat.succ_mul,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  refine ⟨next,⟨fun eq => ?_,fun eq => by rw [next,eq]⟩⟩
  rw [next,BitVec.add_right_inj] at eq
  have val := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits,Nat.mod_eq_of_lt (show (layer+1)*40<2^64 by omega)] at val
  omega

end CacheopsRust.cache.parallelSign.AppleAllocator
