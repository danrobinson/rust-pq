module
public import Kneonperm.Types
public import Kneon.Funs
public import Keccakasm.Pair
@[expose] public section
namespace KneonpermRust
open Aeneas Aeneas.Std slhdsa.KeccakRegisters
abbrev core.intrinsics.transmute {Source : Type} (Target : Type) [slhdsa.KeccakRegisters.Cast Source Target] := @slhdsa.KeccakRegisters.transmute Source Target _
abbrev shake256.parallel.neon.round := KneonRust.shake256.parallel.neon.round
end KneonpermRust
