"""Instantiate public signing with the target's native SHAKE and fallbacks."""

from pathlib import Path


def public_signer(target):
    hosts = {
        "aarch64-apple-darwin": ("ParallelApple", "(.apple specialization.sha3)"),
        "x86_64-unknown-linux-gnu": ("ParallelX86", ".x86"),
        "aarch64-unknown-linux-gnu": ("WidthThreeLinux", None),
    }
    host, platform = hosts[target]
    if platform is None:
        base = f"_root_.{host}.slhdsa.WidthThree"
        primitives = "_root_.slhdsa.WidthThree.linuxSigning"
        args = f"{primitives}.wots {primitives}.fors"
        fallback = f"({base}.fallback {args})"
        checked = f"{base}.fallback_spec {args}"
    else:
        base = f"_root_.{host}.slhdsa.WidthEight.ParallelSign"
        fallback = f"({base}.fallback {platform})"
        checked = f"{base}.fallback_correct {platform}"
    if platform is None:
        keygen = "_root_.WidthThreeKeygenSDK.slhdsa.shake.slh.slh_keygen_internal p"
        keys = "_root_.WidthThreeKeygenSDK.slhdsa.Shake.slh_keygen_internal_spec p pn"
        verify = "_root_.WidthThreeVerifySDK.ShakeoptSeg.shake.slh.slh_verify N p"
        verifier = "_root_.WidthThreeVerifySDK.Shakeopt.Segmented.slh_verify_spec p pn"
    else:
        wide = "_root_.slhdsa.WidthEight"
        keygen = (f"@_root_.slhdsa.ParallelKeygenHost.Sh.shake.slh.slh_keygen_internal "
                  f"({wide}.keyEngine {platform} p) ⟨({platform} : {wide}.Platform).isX86,threads,pool⟩ N p")
        keys = f"{wide}.keys {platform} p pn threads pool"
        verify = f"{wide}.verify {platform} N p"
        verifier = f"{wide}.verify_spec {platform} p pn"
    tables = []
    for i, (name, length) in enumerate((
        ("xmss_slots", "draft.xmss_slot_count"), ("leaf_pks", "draft.leaf_pk_count"),
        ("fors_direct", "direct"), ("fors_split", "draft.fors_split_count"), ("wots_sigs", "draft.d")
    ), 1):
        closure = f"shake.slh.parallel.sign.closure_{i}.Insts.CoreOpsFunctionFnMutTupleUsizeOnceLock"
        closure += "VecU8" if i == 5 else "ArrayU8N"
        cell, constructor = ("vecCell", "newVec") if i == 5 else ("cell", "newCell")
        tables.append(f"obtain ⟨_,{name},_⟩ := table ({closure} N) {cell} (fun i => by "
                      f"change (std.sync.once_lock.OnceLock.new _ >>= fun x => ok (x,()))=_; "
                      f"simp only [{constructor},bind_tc_eq,bind_ok]) {length}")
    return (
        Path(__file__).with_name("worker-public-signature.lean").read_text()
        .replace("GROUP_PLAN_TOTAL", Path(__file__).with_name("worker-group-plan-total.lean").read_text())
        .replace("FORS_PLAN_TOTAL", Path(__file__).with_name("worker-fors-plan-total.lean").read_text())
        .replace("XMSS_PLAN_TOTAL", Path(__file__).with_name("worker-xmss-plan-total.lean").read_text())
        .replace("ALLOCATION_TABLES", "\n  ".join(tables))
        .replace("SESSION_CONFIG", "" if platform is None else "(threads : Nat) (pool : _root_.slhdsa.ParallelKeygenHost.PoolOutcome)")
        .replace("SESSION_ARGS", "" if platform is None else "threads pool")
        .replace("SESSION_KEYGEN", keygen)
        .replace("SESSION_KEYS", keys)
        .replace("SESSION_VERIFY_SPEC", verifier)
        .replace("SESSION_VERIFY", verify)
        .replace("FALLBACK_SPEC", checked)
        .replace("FALLBACK", fallback)
        .replace("HOST", "_root_." + host)
    )
