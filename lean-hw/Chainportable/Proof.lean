import Chainportable.Funs
import X86remainder.Proof
import Slhdsa.Proofs.CompressTop
import Slhdsa.Proofs.Hash
open Aeneas Aeneas.Std Result ControlFlow Error

/-! `hash::chain_blocks_portable` as compiled for x86-64.

The x86-64 chain kernels hand it the blocks that do not fill a vector, and every
block on a processor without AVX2 and SHA-NI. Its text is the same on every
target, but the `sha256::compress` it calls is not. `Chainportable/Funs.lean` is
its translation for x86-64, with that call bound to the x86-64 function
(`Chainportable/FunsExternal.lean`).

Both builds' `compress` are proved to compute the SHA-256 compression function
on a whole block, so the two translations of the loop are the same function, and
the theorem about the `hw-sha2` one holds for this one. -/
namespace ChainPortableRust
open slhdsa

theorem wv_inj {a b : Array U32 8#usize} (h : wv a.val = wv b.val) : a = b := by
  apply Aeneas.Std.Array.ext
  apply List.map_injective_iff.2 _ h
  intro x y hxy
  exact (U32.eq_equiv_bv_eq x y).mpr hxy

/-- The two builds' `sha256::compress` agree on a whole block. -/
theorem compress_block_eq (st : Array U32 8#usize) (b : Array U8 64#usize) :
    X86RemainderRust.sha256.compress st (Array.to_slice b) 0#usize =
      slhdsa.sha256.compress st (Array.to_slice b) 0#usize := by
  have room : (0#usize).val + 64 ≤ (Array.to_slice b).length := by simp
  obtain ⟨x, hx, ex⟩ := spec_imp_exists (slhdsa.X86.Stream.single256 st _ _ room)
  obtain ⟨y, hy, ey⟩ := spec_imp_exists (slhdsa.compress_spec st _ _ room)
  rw [hx, hy]
  exact congrArg ok (wv_inj (ex.trans ey.symm))

theorem trunc_eq : @ChainPortableRust.hash.trunc = @slhdsa.hash.trunc := by
  with_unfolding_all rfl

theorem inner_body_eq :
    @ChainPortableRust.hash.chain_blocks_portable_loop0_loop0.body =
      @slhdsa.hash.chain_blocks_portable_loop0_loop0.body := by
  funext N state e i blocks t
  unfold ChainPortableRust.hash.chain_blocks_portable_loop0_loop0.body
    slhdsa.hash.chain_blocks_portable_loop0_loop0.body
  simp only [lift, bind_ok, ChainPortableRust.sha256.compress, compress_block_eq, trunc_eq]

/-- The x86-64 translation and the `hw-sha2` translation are the same function. -/
theorem portable_eq (N : Usize) (state : Array U32 8#usize) (blocks : Slice (Array U8 64#usize))
    (start «end» : Slice U32) :
    ChainPortableRust.hash.chain_blocks_portable N state blocks start «end» =
      slhdsa.hash.chain_blocks_portable N state blocks start «end» := by
  unfold ChainPortableRust.hash.chain_blocks_portable slhdsa.hash.chain_blocks_portable
    ChainPortableRust.hash.chain_blocks_portable_loop0 slhdsa.hash.chain_blocks_portable_loop0
  congr 1
  funext ⟨b, i⟩
  unfold ChainPortableRust.hash.chain_blocks_portable_loop0.body slhdsa.hash.chain_blocks_portable_loop0.body
    ChainPortableRust.hash.chain_blocks_portable_loop0_loop0 slhdsa.hash.chain_blocks_portable_loop0_loop0
  simp only [inner_body_eq]

/-- `chain_blocks_portable`: block `i` takes the steps `start[i]`, …, `end[i] − 1`. -/
theorem chain_blocks_portable_spec (N : Usize) (hN : N.val ≤ 32) (state : Array U32 8#usize)
    (blocks : Slice (Array U8 64#usize)) (start «end» : Slice U32)
    (hs : blocks.length ≤ start.length) (he : blocks.length ≤ «end».length) :
    ChainPortableRust.hash.chain_blocks_portable N state blocks start «end» ⦃ r =>
      r.length = blocks.length ∧ ∀ i, i < blocks.length → bytes (r.val[i]!).val =
        runBlock N.val (wv state.val) (bytes (blocks.val[i]!).val) (start.val[i]!).val («end».val[i]!).val ⦄ := by
  rw [portable_eq]
  exact slhdsa.chain_blocks_portable_spec N hN state blocks start «end» hs he

end ChainPortableRust

#print axioms ChainPortableRust.portable_eq
#print axioms ChainPortableRust.chain_blocks_portable_spec
