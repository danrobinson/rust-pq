#!/usr/bin/env python3
"""Bind the theorems about the six SHA-2 `verify` functions to the Rust compiled for a
target, and record what the theorems rest on (verify/proof/<target>.txt).

For a target this script
  1. translates the six `sets::sha2_*::verify` functions afresh from rust/, for that
     target and its feature, and has Lean check the stored theorems against the fresh
     translation (x86-64) or compares the fresh translation with the stored one the
     theorems are about (AArch64);
  2. walks the fresh functions (scripts/verify-audit.lean) and lists every translated
     file, hand-written model, opaque constant and specification file they reach;
  3. compares, declaration by declaration, each definition taken from the whole-crate
     translation lean-hw/Slhdsa with a fresh translation for this target;
  4. with --bound FILE, requires every other translated file to be one that FILE says
     was compared with a fresh translation for this target (scripts/check-verify.sh
     collects FILE from the checks it runs). Those checks run at the same time as
     this one, so check-verify.sh passes --needs FILE2 instead, which records the
     requirement, and settles it at the end with --covered FILE2 --bound FILE;
  5. compares the list with verify/proof/<target>.txt, or rewrites it with --write.
"""
import argparse
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

core = runpy.run_path(str(Path(__file__).with_name("check-x86-core-proof.py")))
common = core["common"]
ROOT, LEAN, run, body = common["ROOT"], common["LEAN"], common["run"], common["body"]
SETS = common["SETS"]
RECORDS = ROOT / "verify/proof"
AXIOMS = "[propext, Classical.choice, Quot.sound]"
SPAN = re.compile(r"lines \d+:\d+-\d+:\d+")
DECLARATION = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+)?"
                         r"(?:def|abbrev|structure|inductive|class|instance|axiom)\s+(\S+)", re.MULTILINE)

# Feature of `slhdsa` that verify/Cargo.toml selects for the target, and what the
# whole-crate translation lean-hw/Slhdsa is to the target: the translation its
# theorems are about ("own"), or one made for another build from which only
# target-independent definitions may be taken ("shared").
TARGETS = {
    "x86_64-unknown-linux-gnu": ("platform-sha2", "shared"),
    "aarch64-unknown-linux-gnu": ("hw-sha2", "own"),
}
# What the x86-64 proofs put in place of the whole-crate definitions of the same
# name (lean-hw/X86platform/Hypertree.lean, `X86Platform.primitives`).
X86_SUBSTITUTED = ("sha256::compress", "sha512::compress", "sha256::sha256_from", "sha512::sha512_from")
ARM_WRAPPERS = ("slhdsa::sha256::hw::arm", "slhdsa::sha512::hw::arm")


def translate(scratch, target, feature, roots, opaque):
    out, llbc = scratch / "Slhdsa", scratch / "slhdsa.llbc"
    run([ROOT / ".tools/aeneas/charon/bin/charon", "cargo", "--preset=aeneas",
         *(arg for root in roots for arg in ("--start-from", root)),
         *(arg for name in opaque for arg in ("--opaque", name)),
         "--dest-file", llbc, "--", "--locked", "--features", feature, "--target", target],
        ROOT / "rust", stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    run([ROOT / ".tools/aeneas/bin/aeneas", "-backend", "lean", "-sequential", "-abort-on-error", "-no-progress-bar",
         "-split-files", "-dest", out, llbc], ROOT, stdout=subprocess.DEVNULL)
    return out


def table(path):
    """Lean name -> (Rust path, text) for each declaration of an Aeneas file, line numbers removed."""
    out = {}
    for chunk in re.split(r"\n(?=/-- \[)", SPAN.sub("lines <span>", body(path))):
        source = re.match(r"/-- \[([^\]]+)\]", chunk)
        name = DECLARATION.search(chunk.partition("-/")[2])
        if source and name:
            out[name.group(1)] = (source.group(1), chunk.strip())
    return out


def tables(directory):
    return {**table(directory / "Types.lean"), **table(directory / "Funs.lean")}


def root_of(rust_path):
    """A `--start-from` pattern that reaches the item; methods are reached through their module."""
    path = "crate::" + rust_path.removeprefix("slhdsa::")
    return path.partition("::{")[0]


def same_text(target, names, fresh, stored):
    for name in names:
        short = name.removeprefix("slhdsa.")
        while short not in stored and "." in short:
            # What Lean generates for a declaration (`T.casesOn`) stands or falls with it.
            short = short.rpartition(".")[0]
        if short not in stored:
            raise ValueError(f"{name} is not a declaration of lean-hw/Slhdsa")
        if fresh.get(short, (None, None))[1] != stored[short][1]:
            raise ValueError(f"{name}: lean-hw/Slhdsa is not its translation for {target}")


def lean(source, scratch):
    file = scratch / "Binding.lean"
    file.write_text(source)
    result = subprocess.run(["lake", "env", "lean", file], cwd=LEAN, stdout=subprocess.PIPE, text=True)
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout


def x86(target, feature, scratch):
    audit = scratch / "audit"
    run(["lake", "build", "X86platform.Public"], LEAN, stdout=subprocess.DEVNULL)
    core["check"](scratch, core["VERIFY_ENTRIES"], core["VERIFY_BINDINGS"], "X86platform.Public", "X86Verify",
                  target, audit)
    return audit.read_text(), tables(scratch / "Slhdsa")


def arm(target, feature, scratch):
    fresh = translate(scratch, target, feature, [f"crate::sets::{s}::verify" for s in SETS], ARM_WRAPPERS)
    # Every function Aeneas left out is a wrapper with a hand-written definition.
    models = "".join((LEAN / "Slhdsa" / f).read_text() for f in ("TypesExternal.lean", "FunsExternal.lean"))
    for template in fresh.glob("*External_Template.lean"):
        for name in re.findall(r"^axiom ([^\s:]+)", template.read_text(), re.MULTILINE):
            if not re.search(r"^def " + re.escape(name) + r"\b", models, re.MULTILINE):
                raise ValueError(f"no definition for {name} in lean-hw/Slhdsa/{{Types,Funs}}External.lean")
    theorems = [f"slhdsa.{s}.verify_spec" for s in SETS]
    names = lambda items: ", ".join("`" + item for item in items)
    out = lean("\n".join([
        "import Lean", "import Slhdsa.Proofs.Sets", core["AUDIT"].read_text(),
        "set_option pp.fieldNotation false", f"#check @{theorems[0]}",
        *(f"#print axioms {theorem}" for theorem in theorems),
        "run_cmd Lean.Elab.Command.liftCoreM <| VerifyAudit.report "
        f"#[{names(f'slhdsa.sets.{s}.verify' for s in SETS)}] #[{names(theorems)}]"]), scratch)
    for theorem in theorems:
        line = f"'{theorem}' depends on axioms: {AXIOMS}"
        if line not in out.splitlines():
            raise ValueError(f"unexpected axioms for {theorem}\n{out}")
        print(line)
    return "\n".join(l for l in out.splitlines() if "depends on axioms" not in l) + "\n", tables(fresh)


def covered(target, others, bound):
    compared = {tuple(line.split()) for line in Path(bound).read_text().splitlines()}
    missing = [f for f in others if (f.split(".")[0], target) not in compared]
    if missing:
        raise ValueError(f"{target}: no check compared these with a fresh translation: {missing}")
    print(f"{target}: all {len(others)} separately translated files were compared with fresh translations")


def check(target, bound, write, needs=None):
    feature, whole_crate = TARGETS[target]
    stored = tables(LEAN / "Slhdsa")
    with tempfile.TemporaryDirectory() as temp:
        scratch = Path(temp)
        audit, fresh = (x86 if target.startswith("x86_64") else arm)(target, feature, scratch)
        lines = audit.splitlines()
        start = next(i for i, line in enumerate(lines) if line.startswith("fresh "))
        statement, facts = lines[:start], [line.split() for line in lines[start + 1:]]
        statement = statement[next(i for i, line in enumerate(statement)
                                   if re.match(r"\S*verify_(?:fips|spec) : ", line)):]
        translated = {}
        for fact in facts:
            if fact[0] == "translated":
                translated.setdefault(fact[1], []).append(fact[2])
        # Definitions of the whole-crate translation, against a translation for this target.
        ours = sorted(translated.get("Slhdsa.Funs", []) + translated.get("Slhdsa.Types", []))
        if whole_crate == "shared" and ours:
            again = scratch / "shared"
            again.mkdir()
            roots = sorted({root_of(stored[n.removeprefix("slhdsa.")][0]) for n in ours
                            if n.removeprefix("slhdsa.") in stored})
            fresh = {**fresh, **tables(translate(again, target, feature, roots,
                                                 ["crate::" + n for n in X86_SUBSTITUTED]))}
        same_text(target, ours, fresh, stored)
        print(f"{target}: {len(ours)} declarations of lean-hw/Slhdsa are their translation for this target")
    # Every other translated file must have been compared by a check that ran for this target.
    files = sorted({fact[1] for fact in facts if fact[0] == "extracted"})
    others = [f for f in files if f.split(".")[0] != "Slhdsa"]
    if whole_crate == "own" and others:
        raise ValueError(f"{target}: unexpected translations {others}")
    if needs is not None:
        with open(needs, "a") as out:
            out.writelines(f"{f} {target}\n" for f in others)
    elif bound is None:
        if others:
            print(f"{target}: {len(others)} separately translated files not checked for coverage (no --bound)")
    else:
        covered(target, others, bound)
    record = [
        f"# What the theorems about `verify` rest on: {target}, `slhdsa` with feature `{feature}`.",
        "# Written by scripts/check-verify-binding.py --write. scripts/check-verify.sh fails when the",
        "# list no longer matches the proofs, so a change here is a change to review.",
        "#",
        "# The theorem for SLH-DSA-SHA2-128s (the other five differ in the set and the lengths):",
        *("#   " + line for line in statement),
        f"# Axioms of all six: {AXIOMS[1:-1]}.",
        "#",
        "# extracted      a file Aeneas wrote from the Rust; the check compares it with a fresh translation",
        "# shared         a definition of the whole-crate translation made for another build, used here",
        "#                because its Rust is the same; the check compares it with a translation for this target",
        "# model          a hand-written definition of what a processor instruction or an untranslated",
        "#                function does; the theorem assumes it",
        "# support        a hand-written definition the models or the links between translations use",
        "# opaque         a constant with no definition: whether the processor has a feature",
        "# specification  a file of the FIPS 205 specification the function is proved equal to",
    ]
    for kind in ("extracted", "shared", "model", "support", "opaque", "specification"):
        for fact in facts:
            if fact[0] == kind:
                record.append(" ".join(fact))
            elif kind == "shared" and whole_crate == "shared" and fact[0] == "translated" and fact[2] in set(ours):
                record.append(f"shared {fact[1]} {fact[2]}")
    text = "\n".join(record) + "\n"
    path = RECORDS / f"{target}.txt"
    if write:
        RECORDS.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        print(f"wrote {path.relative_to(ROOT)}")
    elif not path.exists() or path.read_text() != text:
        sys.stdout.write(text)
        raise ValueError(f"{path.relative_to(ROOT)} is out of date: what the theorems rest on has changed "
                         "(the current list is above; --write records it)")
    counts = {kind: sum(fact[0] == kind for fact in facts) for kind in ("extracted", "model", "opaque")}
    print(f"{target}: verify is bound to the source for all six SHA-2 sets "
          f"({counts['extracted']} translated files, {counts['model']} hand-written models, "
          f"{counts['opaque']} processor-feature constants; see {path.relative_to(ROOT)})", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--target", action="append", choices=list(TARGETS))
    parser.add_argument("--bound", metavar="FILE", help="lines `<package> <target>`: translations already compared")
    parser.add_argument("--needs", metavar="FILE",
                        help="write the separately translated files to FILE instead of looking for them in --bound")
    parser.add_argument("--covered", metavar="FILE", help="only check that --bound covers what --needs wrote to FILE")
    parser.add_argument("--write", action="store_true", help="rewrite verify/proof/<target>.txt")
    args = parser.parse_args()
    if args.covered:
        if not args.bound:
            parser.error("--covered needs --bound")
        needed = [line.split() for line in Path(args.covered).read_text().splitlines()]
        for target in TARGETS:
            covered(target, [f for f, wanted in needed if wanted == target], args.bound)
        sys.exit(0)
    if args.needs:
        Path(args.needs).write_text("")
    for target in args.target or TARGETS:
        check(target, args.bound, args.write, args.needs)
