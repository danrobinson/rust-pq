"""Lift the production scheduler to symbolic bytes and symbolic input-index bits."""

import re
import subprocess
import tempfile
from pathlib import Path

from build import SRC, function
import cached


def once(s, before, after):
    if s.count(before) != 1:
        raise ValueError(f"review the proof binding for {before!r}")
    return s.replace(before, after)


def check_phase_order(sign):
    """Bind the queue events in the Lean trace to their Rust publication points."""
    text = re.sub(r"//[^\n]*|\s+", "", sign)
    markers = [
        "let total_phase1=jobs.len();",
        "let phase1_next=AtomicUsize::new(0);",
        "let phase1_done=AtomicUsize::new(0);",
        "let phase2_state=AtomicU8::new(PHASE1_RUNNING);",
        "let phase2_next=AtomicUsize::new(0);",
        "let run=||{",
        "loop{let job_idx=phase1_next.fetch_add(1,Ordering::Relaxed);"
        "let Some(&item)=jobs.get(job_idx)else{break;};match item.kind{",
        "if phase1_done.fetch_add(1,Ordering::AcqRel)+1==total_phase1{",
        "let _=sig_fors_cell.set(sig_fors);let _=xmss_auth_cell.set(xmss_auth);let _=roots_cell.set(roots);",
        "phase2_state.store(PHASE2_READY,Ordering::Release);phase2_cv.notify_all();",
        "let st=phase2_state.load(Ordering::Acquire);if st==PHASE2_READY{break;}",
        "while phase2_state.load(Ordering::Acquire)==PHASE1_RUNNING{",
        "if phase2_state.load(Ordering::Acquire)!=PHASE2_READY{abort_guard.armed=false;return;}break;",
        'let roots=roots_cell.get().expect("roots ready");',
        "loop{let j=phase2_next.fetch_add(1,Ordering::Relaxed);let Some(slot)=wots_sigs.get(j)else{break;};",
        'slot.set(sig).expect("unique WOTS sign job");',
        "crate::pool::execute(threads.min(total_phase1),true,&run);",
    ]
    markers = [re.sub(r"\s+", "", m) for m in markers]
    if any(text.count(m) != 1 for m in markers):
        raise ValueError(
            "review ticket claims, publications and barrier against ParallelFused"
        )
    indices = [text.index(m) for m in markers]
    if indices != sorted(indices):
        raise ValueError("parallel publication order changed")
    # A result assembled by the last finisher must be independent of its ticket.
    if re.search(r"item|job_idx", text[indices[7] + len(markers[7]) : indices[9]]):
        raise ValueError("last-finisher identity used in the reduction")
    if text.count(".fetch_add(") != 3:
        raise ValueError("unexpected scheduler counter update")


def symbolic_source(source):
    # Keep the job allocation, sorting, slot writes and two-phase assembly.
    # Digest/address bits are symbolic only where the production type carries
    # a cryptographic index. Job sizes, counters and array offsets stay concrete.
    sign = once(function(source, "sign"), "pub(super) fn sign", "pub(crate) fn sign")
    check_phase_order(sign)
    # Each dispatched worker makes at most one terminating fetch per phase.
    # Production caps the number of workers at total_phase1, caller included.
    sign = once(
        sign,
        "let total_phase1 = jobs.len();",
        """let total_phase1 = jobs.len();
        assert!(total_phase1 > 0);
        assert!(total_phase1 * 2 <= u32::MAX as usize);
        assert!(total_phase1 + p.d as usize <= u32::MAX as usize);""",
    )
    # Keep full symbolic work items when assigning pre-sort ticket identities.
    # Identical items can swap freely during an unstable sort.
    sort = "jobs.sort_unstable_by(|x, y| y.weight.cmp(&x.weight));"
    sign = once(sign, sort, """
    let certify = std::env::var_os("RUST_PQ_SIGNING_CERTIFICATE").is_some()
        && WORKERS.load(Ordering::Relaxed) == 1;
    let before_sort = if certify { jobs.clone() } else { Vec::new() };
    """ + sort + """
    if certify {
        let mut positions = std::collections::HashMap::new();
        let mut fields = Vec::new();
        for (i, item) in before_sort.into_iter().enumerate() {
            positions.entry(item).or_insert_with(Vec::new).push(i);
            let shape = match item.kind {
                WorkKind::XmssSubtree { slot, .. } => vec![0, slot],
                WorkKind::XmssLeafPk { layer } => vec![1, layer as usize],
                WorkKind::ForsTreeLow { tree, low_h } => vec![2, tree as usize, low_h as usize],
                WorkKind::ForsNodeDirect { slot, .. } => vec![3, slot],
                WorkKind::ForsNodeSplit { slot, .. } => vec![4, slot],
                WorkKind::ForsShakeLow { first, active, low_h } =>
                    vec![5, first as usize, active as usize, low_h as usize],
                WorkKind::ForsShakeDirect { first, active, height } =>
                    vec![6, first as usize, active as usize, height as usize],
                WorkKind::ForsShakeSplit { active, chunk, split_base, chunks, .. } =>
                    vec![7, active as usize, chunk as usize, split_base, chunks],
            };
            fields.push((item.weight, shape));
        }
        let order: Vec<_> = jobs.iter().map(|item|
            positions.get_mut(item).unwrap().pop().unwrap()).collect();
        assert!(positions.values().all(Vec::is_empty));
        let weights: Vec<_> = fields.iter().map(|(w, _)| *w).collect();
        let shapes: Vec<_> = fields.into_iter().map(|(_, shape)| shape).collect();
        let xmss: Vec<_> = xmss_meta.iter().enumerate().map(|(q, m)| {
            assert_eq!(m.root_idx, (layers[q / hp].1 >> m.height) ^ 1);
            [m.slot_start, m.split as usize, m.height as usize]
        }).collect();
        let forest: Vec<_> = fors_split_meta.iter().map(|m| {
            let t = m.tree as usize;
            assert_eq!(m.root_idx, (m.tree << (a - m.height)) + ((fors_indices[t] >> m.height) ^ 1));
            [t, m.height as usize, m.sub_h as usize, m.slot_start, m.chunks]
        }).collect();
        println!("SETUP {:?}|{:?}|{:?}|{:?}|{:?}", weights, shapes, order, xmss, forest);
    }
    """)
    # Record each physical publication with its actual ticket and complete
    # symbolic bytes. The reducer owns the holes in the direct FORS array.
    start = sign.index("match item.kind {")
    end = sign.index("if phase1_done.fetch_add", start)
    writes = re.compile(
        r"(xmss_slots|leaf_pks|fors_direct|fors_split)\[([^\]]+)\]\s*"
        r"\.set\((val|node|secret(?:\[lane\])?|sibs\[lane\]|vals\[lane\])\)"
    )
    def record(match):
        table, index, value = match.groups()
        return f'{table}[record_write(job_idx, "{table}", {index}, &{value})].set({value})'
    traced, count = writes.subn(record, sign[start:end])
    if count != 10 or traced.count(".set(") != count:
        raise ValueError("review phase-one output publications")
    sign = sign[:start] + traced + sign[end:]
    sign = once(sign, "for meta in &fors_split_meta {", """check_ledger(
        total_phase1, xmss_slots.len(), leaf_pks.len(), fors_direct.len(), fors_split.len(),
        fors_split_meta.iter().map(|m| m.tree as usize * fors_stride + 1 + m.height as usize)
    );
    for meta in &fors_split_meta {""")
    sign = sign.replace("[u8; N]", "[Token; N]").replace("Vec<u8>", "Vec<Token>")
    sign = once(sign, "md: &[u8]", "md: &[Token]")
    sign = once(sign, "mut tree: u64", "mut tree: Word")
    sign = once(sign, "mut leaf: u32", "mut leaf: Word")
    sign = once(
        sign,
        "(tree & ((1u64 << p.hp) - 1)) as u32",
        "(tree & ((1u64 << p.hp) - 1)).low32()",
    )
    sign = once(
        sign,
        """if index & 1 == 0 {
                            hash2::<N>(seed, &a_node, &node, sibling)
                        } else {
                            hash2::<N>(seed, &a_node, sibling, &node)
                        }""",
        "climb_step(index, seed, &a_node, &node, sibling)",
    )
    # Every other control decision in the lifted signer must operate on
    # public geometry, scheduling metadata or a concrete worker ticket.
    meta = source[
        source.index("struct XmssAuthMeta") : source.index("pub(super) fn sign<")
    ]
    for name in ("enum WorkKind", "struct WorkItem"):
        meta = once(meta, "#[derive(Clone, Copy)]\n" + name,
                    "#[derive(Clone, Copy, Hash, Eq, PartialEq)]\n" + name)
    meta = re.sub(r"\b(root_idx|idx): u32", r"\1: Word", meta)
    reduce = (
        function(source, "reduce_tree")
        .replace("[u8; N]", "[Token; N]")
        .replace("root_idx: u32", "root_idx: Word")
    )
    return meta + reduce + "\n" + sign


def probe_source(cache_source, source=None):
    if source is None:
        source = (SRC / "slh/parallel.rs").read_text()
    probe = Path(__file__).with_name("signer.rs").read_text()
    cached_probe = Path(__file__).with_name("cached.rs").read_text()
    probe = probe.replace("// CACHED_HARNESS", cached.harness(cached_probe, cache_source))
    probe = probe.replace("// PRODUCTION_SIGNER", symbolic_source(source))
    probe = probe.replace("PARAMS_PATH", str(SRC / "params.rs"))
    probe = probe.replace("ADDRESS_PATH", str(SRC / "address.rs"))
    return probe


def main():
    width_source = (SRC / "shake256/parallel.rs").read_text()
    widths = re.findall(r"const WIDTH: usize = ([^;]+);", width_source)
    if set(widths) != {"3", "8"}:
        raise ValueError("replay all production Keccak lane widths")
    probe = probe_source((SRC / "cache.rs").read_text())
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp, "signer.rs")
        binary = Path(tmp, "signer")
        for width, simd in ((3, False), (3, True), (8, True)):
            print(f"Checking cached and uncached signing at width {width}, cached SIMD {simd}", flush=True)
            src.write_text(probe.replace("PROOF_WIDTH", str(width)))
            subprocess.run(
                [
                    "rustc",
                    "--edition=2021",
                    *(["--cfg", "proof_simd"] if simd else []),
                    "-O",
                    "-C",
                    "overflow-checks=yes",
                    "-Awarnings",
                    src,
                    "-o",
                    binary,
                ],
                check=True,
            )
            subprocess.run([binary], check=True)


if __name__ == "__main__":
    main()
