//! The NIST ACVP signature-verification vectors of the six SHA-2 sets (pure
//! SLH-DSA, external interface) through this crate, and rejection of altered
//! inputs.

use serde_json::Value;

fn vectors(set: &str) -> Value {
    let path = format!("{}/../vectors/slh-dsa-sha2-{}.json", env!("CARGO_MANIFEST_DIR"), set);
    serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
}

fn h(v: &Value) -> Vec<u8> {
    hex::decode(v.as_str().unwrap()).unwrap()
}

macro_rules! set {
    ($name:ident, $set:literal) => {
        mod $name {
            use super::{h, vectors};
            use slhdsa_verify::$name::{verify, PK_BYTES, SIG_BYTES};

            #[test]
            fn sigver() {
                let v = vectors($set);
                let (mut pass, mut fail) = (0, 0);
                for g in v["sigVer"].as_array().unwrap() {
                    if g["signatureInterface"] == "internal" {
                        continue;
                    }
                    for t in g["tests"].as_array().unwrap() {
                        let pk: [u8; PK_BYTES] = h(&t["pk"]).try_into().unwrap();
                        let (msg, sig, ctx) = (h(&t["message"]), h(&t["signature"]), h(&t["context"]));
                        let expected = t["testPassed"].as_bool().unwrap();
                        assert_eq!(verify(&msg, &sig, &ctx, &pk), expected, "{} tcId {} ({})", $set, t["tcId"], t["reason"]);
                        if !expected {
                            fail += 1;
                            continue;
                        }
                        pass += 1;
                        assert_eq!(sig.len(), SIG_BYTES);
                        // A valid case stops verifying when any one input changes.
                        let mut other = sig.clone();
                        for pos in [0, PK_BYTES / 2, SIG_BYTES / 2, SIG_BYTES - 1] {
                            other[pos] ^= 1;
                            assert!(!verify(&msg, &other, &ctx, &pk));
                            other[pos] ^= 1;
                        }
                        assert!(!verify(&msg, &sig[..SIG_BYTES - 1], &ctx, &pk));
                        let mut longer = sig.clone();
                        longer.push(0);
                        assert!(!verify(&msg, &longer, &ctx, &pk));
                        let mut key = pk;
                        key[PK_BYTES - 1] ^= 1;
                        assert!(!verify(&msg, &sig, &ctx, &key));
                        let mut message = msg.clone();
                        message.push(0);
                        assert!(!verify(&message, &sig, &ctx, &pk));
                        let mut context = ctx.clone();
                        context.push(0);
                        assert!(!verify(&msg, &sig, &context, &pk));
                        assert!(!verify(&msg, &sig, &[0; 256], &pk));
                    }
                }
                assert!(pass > 0 && fail > 0, "{} passing and {} failing cases", pass, fail);
            }
        }
    };
}

set!(sha2_128s, "128s");
set!(sha2_128f, "128f");
set!(sha2_192s, "192s");
set!(sha2_192f, "192f");
set!(sha2_256s, "256s");
set!(sha2_256f, "256f");
