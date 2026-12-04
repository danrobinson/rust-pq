module
public import Chainportable.Types
public import X86remainder.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
namespace ChainPortableRust
/-- On x86-64 the portable chain loop calls the x86-64 `sha256::compress`. -/
abbrev sha256.compress := X86RemainderRust.sha256.compress
end ChainPortableRust
