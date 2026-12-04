module
public import Keccakasm.Registers
@[expose] public section
open Aeneas Aeneas.Std Result
namespace slhdsa.KeccakRegisters

/-- Two adjacent little-endian state words fill the two 64-bit lanes of one 128-bit register in
memory order: the word at the lower address is lane 0. -/
def pairBits (pair : Array U64 2#usize) : Fin 2 → BitVec 64 :=
  fun j => pair.val[j.val]!.bv

/-- The two 64-bit lanes of one 128-bit register, as two adjacent little-endian words. -/
def bitsPair (v : Fin 2 → BitVec 64) : Array U64 2#usize :=
  Array.make 2#usize [⟨v 0⟩, ⟨v 1⟩]

instance : Cast (Array U64 2#usize) (Fin 2 → BitVec 64) := ⟨pairBits⟩
instance : Cast (Fin 2 → BitVec 64) (Array U64 2#usize) := ⟨bitsPair⟩
end slhdsa.KeccakRegisters
