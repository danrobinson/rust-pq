//! SLH-DSA signature verification (FIPS 205, Algorithm 24 `slh_verify`) for the
//! six SHA-2 parameter sets, and nothing else.
//!
//! Each `verify` below is the function of the same name in the `slhdsa` crate
//! (`slhdsa::sets::sha2_*::verify`), re-exported, not wrapped. For every input
//! it returns the verdict FIPS 205 defines and it does not panic. That is a
//! Lean theorem about the Rust source, for messages shorter than 2^61 − 561
//! bytes. `scripts/check-verify.sh` checks the theorem against the source as
//! compiled for Linux on x86-64 and on AArch64, and `proof/` lists what it
//! rests on.
//!
//! A verifier holds no secret, so this crate has no key generation, signing,
//! caching or thread pool. Verifying many signatures is `verify` called once
//! per signature; the calls are independent and can run on any threads.
//!
//! ```
//! use slhdsa_verify::sha2_128s;
//! let pk = [0u8; sha2_128s::PK_BYTES];
//! let sig = [0u8; sha2_128s::SIG_BYTES];
//! assert!(!sha2_128s::verify(b"message", &sig, b"", &pk));
//! ```
#![no_std]
#![forbid(unsafe_code)]

macro_rules! parameter_set {
    ($name:ident, $title:literal) => {
        #[doc = $title]
        pub mod $name {
            /// Length of a public key in bytes.
            pub use slhdsa::sets::$name::params::PK_BYTES;
            /// Length of a signature in bytes.
            pub use slhdsa::sets::$name::params::SIG_BYTES;
            /// FIPS 205 Algorithm 24: whether `sig` is a signature of the message
            /// `m` with the context string `ctx` under the public key `pk`.
            /// A signature of the wrong length or a context longer than 255
            /// bytes is rejected.
            pub use slhdsa::sets::$name::verify;
        }
    };
}

parameter_set!(sha2_128s, "SLH-DSA-SHA2-128s.");
parameter_set!(sha2_128f, "SLH-DSA-SHA2-128f.");
parameter_set!(sha2_192s, "SLH-DSA-SHA2-192s.");
parameter_set!(sha2_192f, "SLH-DSA-SHA2-192f.");
parameter_set!(sha2_256s, "SLH-DSA-SHA2-256s.");
parameter_set!(sha2_256f, "SLH-DSA-SHA2-256f.");
