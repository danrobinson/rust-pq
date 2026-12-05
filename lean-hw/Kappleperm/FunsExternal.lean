module
public import Kappleperm.Types
public import Ksha3.Funs
public import Keccakasm.Pair
@[expose] public section
namespace KapplepermRust
open Aeneas Aeneas.Std slhdsa.KeccakRegisters
abbrev core.intrinsics.transmute {Source : Type} (Target : Type) [slhdsa.KeccakRegisters.Cast Source Target] := @slhdsa.KeccakRegisters.transmute Source Target _
namespace core.core_arch
abbrev aarch64.neon.generated.vbcaxq_u64 := Ksha3Rust.core.core_arch.aarch64.neon.generated.vbcaxq_u64
abbrev aarch64.neon.generated.veor3q_u64 := Ksha3Rust.core.core_arch.aarch64.neon.generated.veor3q_u64
abbrev aarch64.neon.generated.vrax1q_u64 := Ksha3Rust.core.core_arch.aarch64.neon.generated.vrax1q_u64
abbrev aarch64.neon.generated.vxarq_u64 := Ksha3Rust.core.core_arch.aarch64.neon.generated.vxarq_u64
abbrev arm_shared.neon.generated.vdupq_n_u64 := Ksha3Rust.core.core_arch.arm_shared.neon.generated.vdupq_n_u64
abbrev arm_shared.neon.generated.veorq_u64 := Ksha3Rust.core.core_arch.arm_shared.neon.generated.veorq_u64
end core.core_arch
end KapplepermRust
