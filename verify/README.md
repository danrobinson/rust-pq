# slhdsa-verify

SLH-DSA (FIPS 205) signature verification for the six SHA-2 parameter sets, and
nothing else. It is the part of [`../rust`](../rust) a verifier runs, with the
proof that goes with it and one command that checks the proof against the code.

```rust
use slhdsa_verify::sha2_128s;

fn accept(message: &[u8], signature: &[u8], public_key: &[u8; sha2_128s::PK_BYTES]) -> bool {
    sha2_128s::verify(message, signature, b"", public_key)
}
```

Each module (`sha2_128s`, `sha2_128f`, `sha2_192s`, `sha2_192f`, `sha2_256s`,
`sha2_256f`) has `verify`, `PK_BYTES` and `SIG_BYTES`. `verify` takes the
message, the signature, the context string and the public key, and returns
whether the signature is valid. A signature of the wrong length or a context
longer than 255 bytes is rejected, not a panic. There is no state, no allocation
and no thread pool: verifying many signatures is one call per signature, on
whatever threads the caller has.

## What is proved

For each of the six sets, a Lean theorem says that `verify` returns exactly what
`slh_verify` of FIPS 205 returns, and does not panic, for every signature,
context and public key and every message shorter than 2^61 − 561 bytes. The
theorem is about the Rust in `../rust`, translated to Lean by Charon and Aeneas;
its only axioms are Lean's `propext`, `Classical.choice` and `Quot.sound`.

The proof is of two builds, which `Cargo.toml` selects by architecture:

| Target | Feature of `slhdsa` | SHA-2 code |
|---|---|---|
| Linux x86-64 | `platform-sha2` | AVX-512, AVX2 and SHA-NI kernels chosen at run time; for single blocks, RustCrypto `sha2` 0.11.1 where the processor has SHA-NI (SHA-256) or AVX2 (SHA-512) |
| Linux AArch64 | `hw-sha2` | the Armv8 SHA-256 and Armv8.2 SHA-512 instructions, with a portable path for processors without them |

Other targets build (macOS, Windows, other architectures get the same features
by architecture) and pass the tests, but this crate's check does not cover them.

## Checking it

```bash
scripts/check-verify.sh
```

run from the repository root, with the tools the root README lists under
Reproducing. It builds the Lean proofs, then runs its checks at the same time,
one per processor, and reports every one that failed; with the proofs already
built that takes about 8 minutes on a 36-core machine, and about 15 with nothing
built. It runs
the NIST vectors through this crate, translates the Rust afresh for both targets, has Lean check the theorems
against the fresh translation, and fails if any translated file the six
functions reach was not compared with a fresh translation.

## What is trusted

[`proof/x86_64-unknown-linux-gnu.txt`](proof/x86_64-unknown-linux-gnu.txt) and
[`proof/aarch64-unknown-linux-gnu.txt`](proof/aarch64-unknown-linux-gnu.txt)
list, for each target, everything the theorems rest on that is not itself
proved. Lean computes the lists from the theorems, and the check fails if they
change. In short:

- **The specification**: `../lean/Spec`, a transcription of FIPS 205, FIPS 180-4
  and FIPS 202 into Lean.
- **Models of processor instructions.** On AArch64, one-line wrappers around
  NEON and SHA instructions, each with a Lean definition; `verify` reaches 26 of
  them. The check runs the definitions on 3,025 cases recorded from a processor
  (`../vectors/arm-wrappers.txt`). On x86-64, Lean definitions of about a
  hundred `core::arch` intrinsics and raw-pointer reads; these are not yet
  compared with a processor.
- **Processor-feature constants**: the theorems hold for every combination of
  the features the code tests for.
- **The tools**: Lean, Charon and Aeneas (including Aeneas's model of the Rust
  core library), and rustc.

Side channels are out of scope here: verification handles only public data.

## Licence

MIT or Apache-2.0, as `../rust`.
