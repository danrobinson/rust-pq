module
public import Shani.Funs
public import Slhdsa.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
namespace ChainNiRust
-- This model is here, not in FunsExternal.lean, because Rcni uses it too and
-- FunsExternal.lean now sits above Rcni (through Chainportable).
namespace core.core_arch.x86.sse41
/-- Each immediate bit selects one 16-bit element from the second operand. -/
def _mm_blend_epi16 (imm : I32) (a b : slhdsa.Intel.Reg) : Result slhdsa.Intel.Reg :=
  let atWord := fun i =>
    let mask : BitVec 32 := (if imm.bv.getLsbD (2*i+1) then 0xffff0000 else 0) |||
      (if imm.bv.getLsbD (2*i) then 0xffff else 0)
    (slhdsa.Intel.get a i &&& ~~~mask) ||| (slhdsa.Intel.get b i &&& mask)
  ok ⟨atWord 0,atWord 1,atWord 2,atWord 3⟩
end core.core_arch.x86.sse41
end ChainNiRust
