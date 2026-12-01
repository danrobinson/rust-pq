"""Bind pool slot identities to the pinned Rust MIR and its normal paths."""
import re


def check_slot_routing(mir, source):
    fields = re.findall(r"(?m)^    (\w+):", source.split("struct Pool {", 1)[1].split("\n}", 1)[0])
    workers = fields.index("workers")
    slots = "alloc::vec::Vec<alloc::sync::Arc<pool::WorkerSlot>>"
    arc = "alloc::sync::Arc<pool::WorkerSlot>"
    source_location = r"\{closure@src/pool\.rs:\d+:\d+: \d+:\d+\}"

    def body_blocks(name):
        pattern = rf"(?ms)^fn {re.escape(name)}\([^\n]+\{{(.*?)^\}}"
        bodies = re.findall(pattern, mir)
        if len(bodies) != 1:
            raise ValueError(f"expected one MIR body for {name}")
        blocks = re.findall(r"    bb(\d+): \{(.*?)\n    \}", bodies[0], re.S)
        normal_ids = {pc: i for i, (pc, _) in enumerate(blocks)}
        normal = {}
        for pc, body in blocks:
            code = " ".join(body.split())
            code = code.replace("<usize as Ord>::min", "<usize as core::cmp::Ord>::min")
            code = re.sub(r", unwind(?:: bb\d+| continue| unreachable| terminate\(cleanup\))(?=\])", "", code)
            code = re.sub(r"\bbb(\d+)\b", lambda m: f"bb{normal_ids[m[1]]}" if m[1] in normal_ids else m[0], code)
            normal[normal_ids[pc]] = re.sub(source_location, "CLOSURE", code)
        return normal

    def verify(name, count, expected):
        blocks = body_blocks(name)
        if count is not None and len(blocks) != count:
            raise ValueError(f"unexpected number of normal blocks in {name}")
        for pc, code in expected.items():
            if blocks.get(pc) != code:
                raise ValueError(f"{name} bb{pc} changed slot routing: {blocks.get(pc)!r}")
        return blocks

    # Vec::push installs one separately allocated slot per iteration. No
    # vector/slot access is permitted in the remaining initialization blocks.
    create = verify("new_pool", 19, {
        0: "_23 = const false; _23 = const true; _2 = alloc::vec::Vec::<Arc<WorkerSlot>>::with_capacity(copy _1) -> [return: bb1];",
        1: "_4 = core::ops::Range::<usize> { start: const 0_usize, end: copy _1 }; _3 = <core::ops::Range<usize> as IntoIterator>::into_iter(move _4) -> [return: bb2];",
        2: "_5 = move _3; goto -> bb3;",
        3: "_7 = &mut _5; _6 = <core::ops::Range<usize> as Iterator>::next(copy _7) -> [return: bb4];",
        4: "_8 = discriminant(_6); switchInt(move _8) -> [0: bb7, 1: bb6, otherwise: bb5];",
        5: "unreachable;",
        6: "_10 = &mut _2; _12 = WorkerSlot::new() -> [return: bb8];",
        8: "_11 = Arc::<WorkerSlot>::new(move _12) -> [return: bb9];",
        9: "_9 = alloc::vec::Vec::<Arc<WorkerSlot>>::push(move _10, move _11) -> [return: bb18];",
        17: "_0 = Pool { busy: move _13, job: move _14, workers: move _16, park_lock: move _17, park_cv: move _18, remaining: move _19, caller_parked: move _20, done_lock: move _21, done_cv: move _22 }; _23 = const false; return;",
        18: "goto -> bb3;",
    })
    for pc, successor in zip((7, *range(10, 17)), range(10, 18)):
        code = create[pc]
        if re.findall(r"\bbb(\d+)\b", code) != [str(successor)]:
            raise ValueError("new_pool initialization changes the slot allocation path")
        if pc == 11:
            code, count = re.subn(r"\b_16 = move _2; ", "", code)
            if count != 1:
                raise ValueError("new_pool does not install the constructed slot vector")
        if re.search(r"\b_(?:0|2|10|11|12|16)\b", code):
            raise ValueError("new_pool initialization uses a slot outside its allocation path")

    # Both identities survive subsequent calls through their OnceLock cells.
    pool_init = body_blocks("global_pool")
    pool_cell = re.fullmatch(r"_1 = const \{(alloc\d+): &OnceLock<Pool>\}; _0 = OnceLock::<Pool>::get_or_init::<CLOSURE>\(move _1, const ZeroSized: CLOSURE\) -> \[return: bb1\];", pool_init.get(0, ""))
    if (set(pool_init) != {0, 1} or pool_init[1] != "return;" or not pool_cell or
            not re.search(rf"(?m)^{pool_cell[1]} \(static: POOL,", mir)):
        raise ValueError("global_pool uses the wrong storage or initializer")
    verify("global_pool::{closure#0}", 4, {
        0: "_3 = available_threads() -> [return: bb1];",
        1: "_2 = core::num::<impl usize>::saturating_sub(move _3, const 1_usize) -> [return: bb2];",
        2: "_0 = new_pool(move _2) -> [return: bb3];",
        3: "return;",
    })
    cached = body_blocks("ensure_workers")
    if set(cached) != {0, 1, 2} or cached[0] != "_1 = global_pool() -> [return: bb1];" or cached[2] != "_2 = copy (*_3); _0 = (copy _1, copy _2); return;":
        raise ValueError("ensure_workers returns the wrong pool or spawn count")
    cache = re.fullmatch(r"_4 = const \{(alloc\d+): &OnceLock<usize>\}; _6 = &_1; _5 = CLOSURE \{ pool: move _6 \}; _3 = OnceLock::<usize>::get_or_init::<CLOSURE>\(move _4, move _5\) -> \[return: bb2\];", cached[1])
    if not cache or not re.search(rf"(?m)^{cache[1]} \(static: WORKERS_SPAWNED,", mir):
        raise ValueError("ensure_workers initializes the wrong spawn-count cell or closure")

    spawn = verify("ensure_workers::{closure#0}", 21, {
        0: f"_32 = const false; _31 = const false; _2 = const 0_usize; _27 = no_retag copy (_1.0: &&pool::Pool); _28 = no_retag copy (*_27); _4 = &((*_28).{workers}: {slots}); _3 = <&alloc::vec::Vec<Arc<WorkerSlot>> as IntoIterator>::into_iter(move _4) -> [return: bb1];",
        1: "_5 = move _3; goto -> bb2;",
        2: "_7 = &mut _5; _6 = <core::slice::Iter<'_, Arc<WorkerSlot>> as Iterator>::next(copy _7) -> [return: bb3];",
        3: "_8 = discriminant(_6); switchInt(move _8) -> [0: bb20, 1: bb5, otherwise: bb4];",
        4: "unreachable;",
        5: f"_9 = copy ((_6 as Some).0: &{arc}); _32 = const true; _10 = <Arc<WorkerSlot> as Clone>::clone(copy _9) -> [return: bb6];",
        12: "_31 = const false; _30 = no_retag copy (_1.0: &&pool::Pool); _32 = const false; _25 = CLOSURE { pool: copy (*_30), slot_clone: move _10 }; _13 = Builder::spawn::<CLOSURE, ()>(move _14, move _25) -> [return: bb13];",
        13: "_12 = &_13; _11 = Result::<JoinHandle<()>, core::io::Error>::is_ok(move _12) -> [return: bb14];",
        14: "switchInt(move _11) -> [0: bb18, otherwise: bb15];",
        15: "drop(_13) -> [return: bb16];",
        16: '_26 = AddWithOverflow(copy _2, const 1_usize); assert(!move (_26.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _2, const 1_usize) -> [success: bb17];',
        17: "_2 = move (_26.0: usize); _32 = const false; goto -> bb2;",
        18: "drop(_13) -> [return: bb19];",
        19: "_32 = const false; goto -> bb20;",
        20: "_0 = copy _2; return;",
    })
    for pc in range(6, 12):
        code = spawn[pc]
        if (re.findall(r"\bbb(\d+)\b", code) != [str(pc + 1)] or
                re.search(r"\b_(?:0|5|6|7|9|10|11|12|13|25|26)\b|\b_2 =|&mut _2\b|::spawn", code)):
            raise ValueError("thread-name formatting changes the slot, count or spawn path")
    verify("ensure_workers::{closure#0}::{closure#0}", 2, {
        0: f"_3 = no_retag copy (_1.0: &pool::Pool); _2 = move (_1.1: {arc}); _0 = worker_loop(copy _3, move _2) -> [return: bb1];",
        1: "return;",
    })
    verify("worker_loop", 4, {
        0: "goto -> bb1;",
        1: "_5 = &_2; _4 = <Arc<WorkerSlot> as Deref>::deref(copy _5) -> [return: bb2];",
        2: "_3 = worker_once(copy _1, copy _4) -> [return: bb3];",
        3: "goto -> bb1;",
    })
    verify("execute", 7, {
        0: "_4 = Le(copy _1, const 1_usize); switchInt(move _4) -> [0: bb2, otherwise: bb1];",
        1: "_5 = <F as Fn<()>>::call(copy _3, const ()) -> [return: bb6];",
        2: "_8 = ensure_workers() -> [return: bb3];",
        3: '_6 = copy (_8.0: &pool::Pool); _7 = copy (_8.1: usize); _11 = SubWithOverflow(copy _1, const 1_usize); assert(!move (_11.1: bool), "attempt to compute `{} - {}`, which would overflow", copy _1, const 1_usize) -> [success: bb4];',
        4: "_10 = move (_11.0: usize); _9 = <usize as core::cmp::Ord>::min(move _10, copy _7) -> [return: bb5];",
        5: "_12 = dispatch::<F>(copy _6, copy _9, copy _2, copy _3) -> [return: bb6];",
        6: "return;",
    })
    park_lock, park_cv = (fields.index(name) for name in ("park_lock", "park_cv"))
    verify("dispatch", 23, {
        0: "_5 = Eq(copy _2, const 0_usize); switchInt(move _5) -> [0: bb2, otherwise: bb1];",
        1: "_6 = <F as Fn<()>>::call(copy _4, const ()) -> [return: bb22];",
        2: "_9 = PoolGuard::<'_>::claim::<F>(copy _1, copy _2, copy _3, copy _4) -> [return: bb3];",
        3: "_10 = discriminant(_9); switchInt(move _10) -> [1: bb4, 0: bb5, otherwise: bb10];",
        4: f"_8 = move ((_9 as Some).0: pool::PoolGuard<'_>); _11 = const false; _14 = &((*_1).{workers}: {slots}); _15 = RangeTo::<usize> {{ end: copy _2 }}; _13 = <alloc::vec::Vec<Arc<WorkerSlot>> as Index<RangeTo<usize>>>::index(move _14, move _15) -> [return: bb6];",
        5: "_7 = <F as Fn<()>>::call(copy _4, const ()) -> [return: bb22];",
        6: "_12 = <&[Arc<WorkerSlot>] as IntoIterator>::into_iter(copy _13) -> [return: bb7];",
        7: "_16 = move _12; goto -> bb8;",
        8: "_18 = &mut _16; _17 = <core::slice::Iter<'_, Arc<WorkerSlot>> as Iterator>::next(copy _18) -> [return: bb9];",
        9: "_19 = discriminant(_17); switchInt(move _19) -> [0: bb12, 1: bb11, otherwise: bb10];",
        10: "unreachable;",
        11: f"_20 = copy ((_17 as Some).0: &{arc}); _23 = <Arc<WorkerSlot> as Deref>::deref(copy _20) -> [return: bb13];",
        12: "_26 = copy _11; switchInt(move _26) -> [0: bb20, otherwise: bb16];",
        13: "_22 = &((*_23).0: core::sync::atomic::Atomic<u32>); _24 = core::sync::atomic::Ordering::AcqRel; _21 = Atomic::<u32>::swap(move _22, const pool::WORK_PENDING, move _24) -> [return: bb14];",
        14: "_25 = Eq(copy _21, const pool::IDLE_PARKED); switchInt(move _25) -> [0: bb8, otherwise: bb15];",
        15: "_11 = const true; goto -> bb8;",
        16: f"_29 = &((*_1).{park_lock}: std::sync::Mutex<()>); _28 = std::sync::Mutex::<()>::lock(move _29) -> [return: bb17];",
        17: "_27 = Result::<std::sync::MutexGuard<'_, ()>, PoisonError<std::sync::MutexGuard<'_, ()>>>::unwrap_or_else::<CLOSURE>(move _28, const ZeroSized: CLOSURE) -> [return: bb18];",
        18: f"_31 = &((*_1).{park_cv}: std::sync::Condvar); _30 = std::sync::Condvar::notify_all(move _31) -> [return: bb19];",
        19: "drop(_27) -> [return: bb20];",
        20: "_32 = <F as Fn<()>>::call(copy _4, const ()) -> [return: bb21];",
        21: "drop(_8) -> [return: bb22];",
        22: "return;",
    })

    # The count passed to claim is the same as the slice limit. Bind the
    # doubled reset and the guard's pool to that parameter and dispatch.
    claims = re.findall(r"(?m)^fn (pool::<impl at src/pool\.rs:[^\n]+>::claim)\(_1: &Pool,", mir)
    if len(claims) != 1:
        raise ValueError("expected one pool guard claim")
    busy, remaining, parked = (fields.index(name) for name in ("busy", "remaining", "caller_parked"))
    claim = verify(claims[0], 13, {
        0: f"_8 = &((*_1).{busy}: core::sync::atomic::Atomic<bool>); _9 = core::sync::atomic::Ordering::Acquire; _10 = core::sync::atomic::Ordering::Relaxed; _7 = Atomic::<bool>::compare_exchange(move _8, const false, const true, move _9, move _10) -> [return: bb1];",
        1: "_6 = &_7; _5 = Result::<bool, bool>::is_err(move _6) -> [return: bb2];",
        2: "switchInt(move _5) -> [0: bb4, otherwise: bb3];",
        3: "_0 = Option::<PoolGuard<'_>>::None; goto -> bb10;",
        7: "_20 = move (_21.0: usize); _22 = core::sync::atomic::Ordering::Relaxed; _18 = Atomic::<usize>::store(move _19, move _20, move _22) -> [return: bb8];",
        8: f"_24 = &((*_1).{parked}: core::sync::atomic::Atomic<bool>); _25 = core::sync::atomic::Ordering::Relaxed; _23 = Atomic::<bool>::store(move _24, const false, move _25) -> [return: bb9];",
        9: "_26 = PoolGuard::<'_> { pool: copy _1 }; _0 = Option::<PoolGuard<'_>>::Some(move _26); goto -> bb10;",
        10: "return;",
        12: f'(*_16) = move _11; _19 = &((*_1).{remaining}: core::sync::atomic::Atomic<usize>); _21 = MulWithOverflow(copy _2, const 2_usize); assert(!move (_21.1: bool), "attempt to compute `{{}} * {{}}`, which would overflow", copy _2, const 2_usize) -> [success: bb7];',
    })
    for pc, successor in ((4, 5), (5, 6), (6, 11), (11, 12)):
        code = claim[pc]
        if (re.findall(r"\bbb(\d+)\b", code) != [str(successor)] or
                re.search(r"\b_(?:0|2|19|20|21|23|24|25|26)\b", code)):
            raise ValueError("job installation changes the counter reset or success path")

    # All admission reads and retirement act on the exact slot argument.
    # The parked branch uses the mutex and condvar of the publishing pool.
    constructors = re.findall(r"(?m)^fn (pool::<impl at src/pool\.rs:[^\n]+>::new)\(\) -> WorkerSlot \{", mir)
    if len(constructors) != 1:
        raise ValueError("expected one worker slot constructor")
    verify(constructors[0], 2, {
        0: "_1 = Atomic::<u32>::new(const pool::IDLE_SPIN) -> [return: bb1];",
        1: "_0 = WorkerSlot { state: move _1 }; return;",
    })
    worker = verify("worker_once", None, {
        0: "_67 = const false; _66 = const false; _3 = const 0_u32; goto -> bb1;",
        1: "_5 = &((*_2).0: core::sync::atomic::Atomic<u32>); _6 = core::sync::atomic::Ordering::Acquire; _4 = Atomic::<u32>::load(move _5, move _6) -> [return: bb2];",
        2: "_7 = Eq(copy _4, const pool::WORK_PENDING); switchInt(move _7) -> [0: bb3, otherwise: bb21];",
        3: "_9 = copy _3; _8 = Lt(move _9, const pool::WORKER_SPIN_ITERS); switchInt(move _8) -> [0: bb5, otherwise: bb4];",
        4: "_10 = spin_loop() -> [return: bb6];",
        5: "_13 = &((*_2).0: core::sync::atomic::Atomic<u32>); _14 = core::sync::atomic::Ordering::AcqRel; _15 = core::sync::atomic::Ordering::Acquire; _12 = Atomic::<u32>::compare_exchange(move _13, const pool::IDLE_SPIN, const pool::IDLE_PARKED, move _14, move _15) -> [return: bb8];",
        6: '_11 = AddWithOverflow(copy _3, const 1_u32); assert(!move (_11.1: bool), "attempt to compute `{} + {}`, which would overflow", copy _3, const 1_u32) -> [success: bb7];',
        7: "_3 = move (_11.0: u32); goto -> bb1;",
        8: "_16 = discriminant(_12); switchInt(move _16) -> [0: bb11, 1: bb10, otherwise: bb9];",
        9: "unreachable;",
        10: "switchInt(copy ((_12 as Err).0: u32)) -> [2: bb21, otherwise: bb1];",
        11: f"_19 = &((*_1).{park_lock}: std::sync::Mutex<()>); _18 = std::sync::Mutex::<()>::lock(move _19) -> [return: bb12];",
        12: "_17 = Result::<std::sync::MutexGuard<'_, ()>, PoisonError<std::sync::MutexGuard<'_, ()>>>::unwrap_or_else::<CLOSURE>(move _18, const ZeroSized: CLOSURE) -> [return: bb13];",
        13: "_67 = const true; goto -> bb14;",
        14: "_22 = &((*_2).0: core::sync::atomic::Atomic<u32>); _23 = core::sync::atomic::Ordering::Acquire; _21 = Atomic::<u32>::load(move _22, move _23) -> [return: bb15];",
        15: "_20 = Eq(move _21, const pool::IDLE_PARKED); switchInt(move _20) -> [0: bb19, otherwise: bb16];",
        16: f"_26 = &((*_1).{park_cv}: std::sync::Condvar); _67 = const false; _27 = move _17; _25 = std::sync::Condvar::wait::<()>(move _26, move _27) -> [return: bb17];",
        17: "_24 = Result::<std::sync::MutexGuard<'_, ()>, PoisonError<std::sync::MutexGuard<'_, ()>>>::unwrap_or_else::<CLOSURE>(move _25, const ZeroSized: CLOSURE) -> [return: bb18];",
        18: "_67 = const true; _17 = move _24; goto -> bb14;",
        19: "drop(_17) -> [return: bb20];",
        20: "_67 = const false; goto -> bb21;",
        32: "_52 = &((*_2).0: core::sync::atomic::Atomic<u32>); _53 = core::sync::atomic::Ordering::Release; _51 = Atomic::<u32>::store(move _52, const pool::IDLE_SPIN, move _53) -> [return: bb33];",
    })
    if {pc for pc, code in worker.items() if re.search(r"\bbb33\b", code)} != {32}:
        raise ValueError("a normal worker path decrements without resetting its issued slot")
    for name, value in (("IDLE_SPIN", 0), ("IDLE_PARKED", 1), ("WORK_PENDING", 2)):
        if not re.search(rf"(?m)^const {name}: u32 = const {value}_u32;$", mir):
            raise ValueError(f"the modeled worker state code for {name} changed")
