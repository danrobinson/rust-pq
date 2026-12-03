"""Check normal operand flow in the cached worker's XMSS and direct FORS node arms."""


import re
import subprocess


def audit_proofs(path, code, names, external, run, lean):
    """Allow only Lean's foundational axioms and the declared Rust interfaces."""
    allowed = {"propext", "Classical.choice", "Quot.sound", "address.Adrs", "hash.Seed",
               "core.sync.atomic.Atomic", "core.sync.atomic.private.Align4", "core.sync.atomic.private.Align8",
               "std.sync.once_lock.OnceLock"} | set(external)
    path.write_text("\n\n".join(code) + "\n" + "\n".join("#print axioms " + name for name in names) + "\n")
    try:
        result = run(["lake", "env", "lean", path], lean, text=True, stdout=subprocess.PIPE)
    except subprocess.CalledProcessError as error:
        raise ValueError(f"Lean rejected {path.name}\n{error.stdout}") from error
    for name in names:
        reports = re.findall(rf"^'{re.escape(name)}' (?:does not depend on any axioms|depends on axioms: "
                             r"\[([^\]]*)\])$", result.stdout, re.MULTILINE)
        if len(reports) != 1:
            raise ValueError(f"missing axiom report for {name}")
        unexpected = {a.strip() for a in reports[0].split(",") if a.strip()} - allowed
        if unexpected:
            raise ValueError(f"{name} uses unexpected axioms: {sorted(unexpected)}")


FIELDS = {"Xmss": ("layer", "height", "slot"), "ForsNode": ("height", "node_idx", "slot"),
          "ForsSmall": ("tree", "idx", "small_end"),
          "ForsGroupLevel": ("first", "active", "height"),
          "ForsGroupSmall": ("first", "active", "small_end")}


def shake_group_calls(constructor, packed_enabled):
    # The caller replay checks these captured fields in this order.
    def field(i):
        return ("field", "closure", i)

    def index(array, pos):
        return ("alloc.vec.index", array, pos)

    first, stride, table = "first", field(9), field(10)
    params, digits = (field(6), field(7)) if packed_enabled else (field(7), field(6))
    sk, seed, address = field(3), field(4), field(8)
    a = ("field", params, 4)
    read_digits = ("alloc.vec.deref", digits)
    available = ("slhdsa.cache.shake_ops.simd.available",)
    advance_loop = (("Continue", 0),)
    exit_loop = (("Break", 0),)

    def range_loop(width, limit, body, *, joined=False):
        iterator = ("core.iter.traits.collect.into_iter", ("core.ops.range.Range", (width, 0), limit))
        step = ("core.iter.range.next", iterator)
        actions = (*body(("some", step)), advance_loop)
        branch = ("option", step, (exit_loop,), () if joined else actions)
        return (iterator, ("loop", (step, branch, *actions) if joined else (step, branch)))

    def position(lane, height=None):
        base = ("mul", ("add", first, lane), stride)
        return base if height is None else ("add", ("add", base, ("Usize", 1)), ("cast", "Usize", height))

    def store(target, value):
        update = ("std.sync.once_lock.set", target, value)
        return (update, ("core.result.expect", update, "message"))

    def packed_lane(batch, lane, height=None):
        target = index(table, position(lane, height))
        value = ("core.array.index", batch, lane)
        return (target, value, *store(target, value))

    def packed_level(height):
        batch = ("slhdsa.cache.shake_ops.simd.fors_group_level", params, read_digits,
                 first, "active", height, sk, seed, address)
        return (read_digits, batch,
                *range_loop("Usize", "active", lambda lane: packed_lane(batch, lane, height), joined=True))

    def scalar_auth(lane, digit, height):
        tree = ("cast", "U32", ("add", first, lane))
        sibling = ("BitXor", ("shr", digit, height), ("U32", 1))
        node = ("add", ("shl", tree, ("sub", a, height)), sibling)
        value = ("slhdsa.cache.shake_ops.fors_node_portable", sk, node, height, seed, address)
        target = index(table, position(lane, height))
        return (value, target, *store(target, value))

    def scalar_tree(lane):
        tree = ("add", first, lane)
        digit = index(digits, tree)
        if constructor == "ForsGroupLevel":
            return (digit, *scalar_auth(lane, digit, "height"))
        absolute = ("add", ("shl", ("cast", "U32", tree), a), digit)
        secret = ("slhdsa.cache.shake_ops.fors_sk_gen", sk, seed, address, absolute)
        target = index(table, position(lane))
        return (digit, secret, target, *store(target, secret),
                *range_loop("U32", "small_end", lambda h: scalar_auth(lane, digit, h), joined=True))

    scalar = range_loop("Usize", "active", scalar_tree)
    if not packed_enabled:
        return scalar
    if constructor == "ForsGroupLevel":
        packed = packed_level("height")
    else:
        secrets = ("slhdsa.cache.shake_ops.simd.fors_group_secrets", params, read_digits,
                   first, "active", sk, seed, address)
        packed = (read_digits, secrets,
                  *range_loop("Usize", "active", lambda lane: packed_lane(secrets, lane), joined=True),
                  *range_loop("U32", "small_end", packed_level, joined=True))
    return (available, ("if", available, (*packed, advance_loop), scalar))


def worker_arm(translated, declaration, constructor):
    arms = []

    def visit(value):
        if isinstance(value, list):
            for item in value:
                visit(item)
        if not isinstance(value, dict):
            return
        if "Switch" in value:
            switch = value["Switch"]
            data = switch["data"]
            for tag, branch_index in data["branches"]:
                branch = switch["branches"][branch_index]
                discriminant = tag["Untagged"][0].get("Discriminant")
                if not discriminant:
                    continue
                type_ref, index = discriminant
                variant = translated["type_decls"][type_ref["id"]]["kind"]["Enum"][index]
                if variant["name"] == constructor:
                    fields = tuple(field["name"] for field in variant["fields"])
                    if fields != FIELDS[constructor]:
                        raise ValueError(f"unexpected {constructor} job fields")
                    root, projection = data["scrutinee"]["Discriminant"]["kind"]["Projection"]
                    if projection != "Deref":
                        raise ValueError("unexpected job discriminant projection")
                    arms.append((branch, root["kind"]["Local"], index))
        for item in value.values():
            visit(item)

    visit(declaration["body"]["Structured"]["body"])
    if len(arms) != 1:
        raise ValueError(f"expected one cached {constructor} worker arm")
    return arms[0]


def collection_callback(translated, declaration):
    """Check the callbacks that drop sort weights and construct empty slots."""
    closure = declaration["signature"]["inputs"][0]["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"]
    path = translated["type_decls"][closure]["item_meta"]["name"]
    kind, number = path[-1]["Builtin"]
    if kind != "Closure" or number not in (1, 2, 3):
        return None
    ignore = {"StorageLive", "StorageDead", "PlaceMention", "Borrowck"}
    body = [s["kind"] for s in declaration["body"]["Structured"]["body"]["statements"]
            if not set(s["kind"]) <= ignore]
    if not body or body.pop() != "Return":
        raise ValueError("cached collection callback does not return normally")
    if number == 1:
        fields = []
        current = {"Local": 2}
        for statement in body:
            dest, expression = statement["Assign"]
            selector = expression["Use"][0]["Move"]["kind"]
            if "Projection" in selector:
                base, owner = selector["Projection"]
                if base["kind"] != current or owner["Field"][0] is not None:
                    raise ValueError("cached queue map changed tuple provenance")
                fields.append(owner["Field"][1])
            elif selector != current:
                raise ValueError("cached queue map changed returned temporary")
            current = dest["kind"]
        if fields != [0, 1] or current != {"Local": 0}:
            raise ValueError("cached queue map no longer returns the job field")
    else:
        assignment, entry = body
        local, argument = assignment["Assign"]
        base, field = argument["Use"][0]["Move"]["kind"]["Projection"]
        if local["kind"] != {"Local": 3} or base["kind"] != {"Local": 2} or field != {"Field": [None, 0]}:
            raise ValueError("cached table callback changed discarded range index")
        call = entry["Call"]
        fn = call["call"]["func"]["Regular"]["kind"]["Fun"]
        name = [p["Ident"][0] for p in translated["fun_decls"][fn]["item_meta"]["name"] if "Ident" in p]
        if name != ["std", "sync", "once_lock", "new"] or call["call"]["args"] or call["dest"]["kind"] != {"Local": 0}:
            raise ValueError("cached table callback no longer creates an empty OnceLock")
    return number


def check_ticket_claim(translated, declaration, family):
    """Check Relaxed fetch-add, queue indexing, and terminal retirement in the original IR."""
    ignore = {"StorageLive", "StorageDead", "PlaceMention", "Borrowck"}

    def effects(block):
        return [s["kind"] for s in block["statements"] if not set(s["kind"]) <= ignore]

    def name(item):
        return ".".join(p["Ident"][0] for p in item["item_meta"]["name"] if "Ident" in p)

    def place(value):
        kind = value["kind"]
        if "Local" in kind:
            return ("local", kind["Local"])
        base, field = kind["Projection"]
        if field == "Deref":
            return place(base)
        variant, index = field["Field"]
        return ("field", place(base), variant, index)

    def operand(value):
        if "Move" in value:
            return place(value["Move"])
        if "Copy" in value:
            return place(value["Copy"][0])
        return value["Const"]["Untagged"][0]

    def call(effect, function):
        entry = effect["Call"]
        fn = entry["call"]["func"]["Regular"]["kind"]["Fun"]
        if name(translated["fun_decls"][fn]) != function:
            raise ValueError(f"{family} cached ticket call changed from {function}")
        return place(entry["dest"]), [operand(x) for x in entry["call"]["args"]]

    def assignment(effect, mode):
        dest, expr = effect["Assign"]
        return place(dest), expr[mode]

    outer = effects(declaration["body"]["Structured"]["body"])
    loops = [s["Loop"] for s in outer if "Loop" in s]
    if len(loops) != 1:
        raise ValueError(f"{family} cached ticket loop changed")
    body = effects(loops[0])
    expected = ("Assign", "Assign", "Call", "Assign", "Call", "Assign", "Assign",
                "Call", "Switch", "Assign", "Switch", "Continue")
    if tuple(next(iter(s)) for s in body) != expected or body[-1] != {"Continue": 0}:
        raise ValueError(f"{family} cached ticket loop control flow changed")
    counter, counter_ref = assignment(body[0], "Ref")
    order, order_value = assignment(body[1], "Aggregate")
    order_type, order_variant, _ = order_value[0]["Adt"]
    definition = translated["type_decls"][order_type["id"]]
    if (name(definition) != "core.sync.atomic.Ordering"
            or definition["kind"]["Enum"][order_variant]["name"] != "Relaxed"
            or order_value[1]):
        raise ValueError(f"{family} cached ticket atomic ordering changed")
    ticket, fetched = call(body[2], "core.sync.atomic.fetch_add")
    queue, queue_ref = assignment(body[3], "Ref")
    deref, deref_args = call(body[4], "alloc.vec.deref")
    slice_local, slice_ref = assignment(body[5], "Ref")
    copied, copied_value = assignment(body[6], "Use")
    choice, get_args = call(body[7], "core.slice.get")
    closure = ("local", 1)
    if (place(counter_ref["place"]) != ("field", closure, None, 0)
            or fetched != [counter, {"Integer": {"Unsigned": ["Usize", "1"]}}, order]
            or place(queue_ref["place"]) != ("field", closure, None, 1)
            or deref_args != [queue] or place(slice_ref["place"]) != deref
            or operand(copied_value[0]) != ticket or get_args != [slice_local, copied]):
        raise ValueError(f"{family} cached ticket counter or queue index changed")
    option = body[8]["Switch"]
    branches = option["data"]
    if place(branches["scrutinee"]["Discriminant"]) != choice or len(branches["branches"]) != 1:
        raise ValueError(f"{family} cached ticket exhaustion test changed")
    tag, selected = branches["branches"][0]
    enum, variant = tag["Untagged"][0]["Discriminant"]
    definition = translated["type_decls"][enum["id"]]
    if (name(definition) != "core.option.Option" or definition["kind"]["Enum"][variant]["name"] != "Some"
            or effects(option["branches"][selected])
            or effects(option["branches"][branches["fallback"]]) != [{"Break": 0}]):
        raise ValueError(f"{family} cached ticket no longer retires exactly on an exhausted queue")
    job, payload = assignment(body[9], "Use")
    dispatch = body[10]["Switch"]["data"]
    if operand(payload[0]) != ("field", choice, variant, 0) or place(dispatch["scrutinee"]["Discriminant"]) != job:
        raise ValueError(f"{family} cached ticket dispatch no longer uses the claimed job")


def check_arm(translated, declaration, family, constructor="Xmss", *, packed_enabled=True, arguments=None):
    branch, job, variant = worker_arm(translated, declaration, constructor)
    values = {**({1: "closure"} if arguments is None else arguments), job: "job"}

    def place(p):
        kind = p["kind"]
        if "Local" in kind:
            return values[kind["Local"]]
        if "Global" in kind:
            return "message"
        base, selector = kind["Projection"]
        base = place(base)
        if selector == "Deref":
            return base
        owner, field = selector["Field"]
        if base == "job":
            if owner != variant:
                raise ValueError("wrong variant for cached XMSS projection")
            return FIELDS[constructor][field]
        if owner == 1 and isinstance(base, tuple) and base[0] == "core.iter.range.next" and field == 0:
            return ("some", base)
        if owner is not None:
            raise ValueError("unexpected enum projection")
        return ("field", base, field)

    def operand(op):
        if "Move" in op:
            return place(op["Move"])
        if "Copy" in op:
            return place(op["Copy"][0])
        typ, digits = op["Const"]["Untagged"][0]["Integer"]["Unsigned"]
        return (typ, int(digits))

    def evaluate(block, values_at_entry, looping=False):
        values.clear()
        values.update(values_at_entry)
        calls = []
        for statement in block["statements"]:
            kind = statement["kind"]
            if not isinstance(kind, dict):
                raise ValueError(f"unexpected cached XMSS statement {kind}")
            if set(kind) <= {"StorageLive", "StorageDead", "PlaceMention", "Borrowck"}:
                continue
            if "Loop" in kind:
                before = values.copy()
                calls.append(("loop", evaluate(kind["Loop"], before, looping=True)))
                if any(values.get(key) != val for key, val in before.items()):
                    raise ValueError("worker loop changes a captured value across its back edge")
                continue
            if "Switch" in kind:
                switch = kind["Switch"]
                data = switch["data"]
                if "Value" in data["scrutinee"]:
                    cases = {tag["Untagged"][0]["Bool"]: index for tag, index in data["branches"]}
                    if cases.keys() != {False} or data["fallback"] is None:
                        raise ValueError("unexpected cached worker Boolean dispatch")
                    before = values.copy()
                    subject = operand(data["scrutinee"]["Value"])
                    calls.append(("if", subject,
                        evaluate(switch["branches"][data["fallback"]], before, looping),
                        evaluate(switch["branches"][cases[False]], before, looping)))
                    values.clear()
                    values.update(before)
                    continue
                cases = {}
                for tag, index in data["branches"]:
                    ref, variant_id = tag["Untagged"][0]["Discriminant"]
                    enum = translated["type_decls"][ref["id"]]
                    if [part["Ident"][0] for part in enum["item_meta"]["name"]] != ["core", "option", "Option"]:
                        raise ValueError("unexpected cached worker switch")
                    cases[enum["kind"]["Enum"][variant_id]["name"]] = index
                if set(cases) != {"None", "Some"} or data["fallback"] not in (None, "None"):
                    raise ValueError("unexpected cached worker iteration branches")
                before = values.copy()
                subject = place(data["scrutinee"]["Discriminant"])
                calls.append(("option", subject, evaluate(switch["branches"][cases["None"]], before, looping),
                              evaluate(switch["branches"][cases["Some"]], before, looping)))
                continue
            if "Break" in kind or "Continue" in kind:
                calls.append(tuple(kind.items()))
                continue
            if "Assign" in kind:
                dest, expr = kind["Assign"]
                if "Use" in expr:
                    arg = expr["Use"][0]
                    result = operand(arg)
                    source = arg["Move"] if "Move" in arg else arg["Copy"][0] if "Copy" in arg else None
                    if (looping and isinstance(result, tuple) and result[0] == "core.iter.traits.collect.into_iter"
                            and source is not None and source["kind"].get("Local") in values_at_entry):
                        raise ValueError("worker loop copies its cursor")
                elif "Ref" in expr and expr["Ref"]["kind"] in ("Shared", "Mut", "TwoPhaseMut"):
                    result = place(expr["Ref"]["place"])
                elif "UnaryOp" in expr:
                    operator, arg = expr["UnaryOp"]
                    target_type = operator["Cast"]["Scalar"]["Integer"]["Unsigned"]
                    result = ("cast", target_type, operand(arg))
                elif "Aggregate" in expr:
                    adt, args = expr["Aggregate"]
                    type_ref, variant_id, active = adt["Adt"]
                    path = translated["type_decls"][type_ref["id"]]["item_meta"]["name"]
                    result = (".".join(x["Ident"][0] for x in path), *(operand(arg) for arg in args))
                else:
                    operator, left, right = expr["BinaryOp"]
                    if isinstance(operator, dict) and list(operator.values()) == ["Panic"]:
                        operator = next(iter(operator)).lower()
                    result = (operator, operand(left), operand(right))
            else:
                call = kind["Call"]
                dest = call["dest"]
                ident = call["call"]["func"]["Regular"]["kind"]["Fun"]
                path = translated["fun_decls"][ident]["item_meta"]["name"]
                name = ".".join(x["Ident"][0] for x in path if "Ident" in x)
                result = (name, *(operand(arg) for arg in call["call"]["args"]))
                calls.append(result)
            values[dest["kind"]["Local"]] = result
        return tuple(calls)

    calls = evaluate(branch, values.copy())

    # Field ordinals are checked against the closure tuple in the extracted caller.
    field = lambda i: ("field", "closure", i)
    index = "alloc.vec.index"
    layer = (index, field(2), "layer")
    address = ("field", layer, 0)
    leaf = ("field", layer, 1)
    sibling = ("BitXor", ("shr", leaf, "height"), ("U32", 1))
    name = "slhdsa.xmss.xmss_node" if family == "sha2" else "slhdsa.cache.shake_ops.xmss_node"
    node = (name, field(3), sibling, "height", field(4), address)
    target = (index, field(5), "slot")
    store = ("std.sync.once_lock.set", target, node)
    expected = [layer, node, target, store, ("core.result.expect", store, "message")]
    if constructor == "ForsNode":
        node = ("slhdsa.fors.fors_node", field(3), "node_idx", "height", field(4), field(6))
        target = (index, field(7), "slot")
        store = ("std.sync.once_lock.set", target, node)
        expected = [node, target, store, ("core.result.expect", store, "message")]
    if constructor == "ForsSmall":
        a = ("field", field(9), 4)
        start = ("mul", ("cast", "Usize", "tree"), field(8))
        absolute = ("add", ("shl", "tree", a), "idx")
        secret = ("slhdsa.fors.fors_sk_gen", field(3), field(4), field(6), absolute)
        target = (index, field(7), start)
        first_store = ("std.sync.once_lock.set", target, secret)
        iterator = ("core.iter.traits.collect.into_iter", ("core.ops.range.Range", ("U32", 0), "small_end"))
        advance = ("core.iter.range.next", iterator)
        h = ("some", advance)
        sibling = ("BitXor", ("shr", "idx", h), ("U32", 1))
        position = ("add", ("shl", "tree", ("sub", a, h)), sibling)
        node = ("slhdsa.fors.fors_node", field(3), position, h, field(4), field(6))
        target2 = (index, field(7), ("add", ("add", start, ("Usize", 1)), ("cast", "Usize", h)))
        store = ("std.sync.once_lock.set", target2, node)
        some = (node, target2, store, ("core.result.expect", store, "message"), (("Continue", 0),))
        loop = ("loop", (advance, ("option", advance, ((("Break", 0),),), some)))
        expected = [secret, target, first_store, ("core.result.expect", first_store, "message"), iterator, loop]
    if constructor in ("ForsGroupLevel", "ForsGroupSmall"):
        expected = shake_group_calls(constructor, packed_enabled)
    if calls != tuple(expected):
        raise ValueError(f"{family} cached {constructor} worker operands changed: {calls}")


def check_slot_mutation(translated, declaration, family):
    """A well-typed substitution of layer for destination must fail the check."""
    branch, _, _ = worker_arm(translated, declaration, "Xmss")
    indexes = []
    for statement in branch["statements"]:
        if "Call" not in statement["kind"]:
            continue
        call = statement["kind"]["Call"]["call"]
        ident = call["func"]["Regular"]["kind"]["Fun"]
        name = translated["fun_decls"][ident]["item_meta"]["name"]
        if [part["Ident"][0] for part in name if "Ident" in part] == ["alloc", "vec", "index"]:
            indexes.append(call)
    layer, slot = indexes
    original = slot["args"][1]
    # The earlier index temporary is dead here. Substitute the source layer
    # local itself, as copying that same usize keeps the mutated MIR well typed.
    layer_operand = layer["args"][1]["Move"]
    assignments = [s["kind"]["Assign"] for s in branch["statements"] if "Assign" in s["kind"]]
    source, = [expr["Use"][0] for dest, expr in assignments if dest["kind"] == layer_operand["kind"]]
    slot["args"][1] = source
    try:
        check_arm(translated, declaration, family)
    except ValueError as exc:
        if "cached Xmss worker operands changed" not in str(exc):
            raise
    else:
        raise ValueError("accepted XMSS layer in place of the job's slot")
    finally:
        slot["args"][1] = original
