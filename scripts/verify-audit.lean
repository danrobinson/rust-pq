/-! What a theorem about a translated Rust function rests on, read off the
theorem itself. `scripts/check-verify.sh` puts this text after the imports of a
generated file and calls `VerifyAudit.report`.

The walk starts at the translated function (`entry`) and follows every constant
a definition mentions, in its type and in its body. It does not enter proofs: a
proof cannot change what a definition computes. It stops at Lean, its libraries
and the Aeneas model of the Rust core library. Each constant it reaches in this
project falls in one of four groups, by the file that declares it:

  extracted   `*/Funs.lean` and `*/Types.lean`, written by Aeneas. The theorem is
              about the shipped Rust only if these are what Aeneas writes for the
              current source, so the check must re-translate every one.
  model       `*/FunsExternal.lean` and `*/TypesExternal.lean`, written by hand:
              what the theorem assumes about processor instructions and about
              code Aeneas does not translate. A definition that only renames a
              constant of this project is a link and is not listed.
  support     any other file: definitions the models are written with.
  opaque      constants with no body (which processor features are present).

A definition rebuilt from a translated one with a platform's functions put in
(`Armplatform/Replay.lean`) counts as the translated one. `translated` lines
name every translated definition reached, so that the check can compare the ones
shared between targets with a translation for the target at hand.

A second walk starts at the statement and reports the files it reaches that the
first did not: the specification the function is proved equal to. -/
namespace VerifyAudit
open Lean

def library (m : Name) : Bool :=
  [`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets,
   `ImportGraph, `LeanSearchClient, `Aeneas].any (·.isPrefixOf m)

/-- The module that declares `n`; `none` for a declaration of the file being checked. -/
def home (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!

def project (env : Environment) (n : Name) : Bool :=
  match home env n with
  | none => true
  | some m => !library m

partial def reach (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless project env n do continue
    let some info := env.find? n | continue
    let mut used := info.type.getUsedConstants
    match info with
    | .thmInfo _ => used := #[]
    | .defnInfo d => used := used ++ d.value.getUsedConstants
    | .opaqueInfo d => used := used ++ d.value.getUsedConstants
    | .inductInfo d => used := used ++ d.ctors.toArray
    | _ => pure ()
    for u in used do
      unless seen.contains u do todo := todo.push u
  return seen

/-- `f` or `fun x y => f x y` for a constant `f` of this project. -/
def link (env : Environment) (value : Expr) : Bool :=
  let rec body : Expr → Expr
    | .lam _ _ b _ => body b
    | e => e
  let b := body value
  match b.getAppFn with
  | .const f _ => project env f && b.getAppArgs.all (·.isBVar)
  | _ => false

inductive Kind | fresh | extracted | model | support
  deriving BEq

def kind (m : Option Name) : Kind :=
  match m with
  | none => .fresh
  | some m =>
    match m with
    | .str _ "Funs" | .str _ "Types" => .extracted
    | .str _ "FunsExternal" | .str _ "TypesExternal" => .model
    | _ => .support

def sorted (xs : Array String) : Array String := xs.qsort (· < ·)

/-- Declarations a reader would not look for by name: proofs, constructors,
recursors, projections and the pieces Lean generates for a definition. -/
def minor (env : Environment) (n : Name) (info : ConstantInfo) : Bool :=
  n.isInternalDetail || env.isProjectionFn n || isAuxRecursor env n || isNoConfusion env n ||
    match info with
    | .thmInfo _ | .ctorInfo _ | .recInfo _ => true
    | _ => false

/-- The translated definition that `n` was rebuilt from, if `n` is such a copy:
`Armplatform/Replay.lean` names the copy of `a.b` under `D` as `D.a.b`. -/
def origin (env : Environment) (n : Name) : Option Name :=
  match n.components with
  | _ :: rest@(_ :: _) =>
    let source := rest.foldl (· ++ ·) Name.anonymous
    if env.contains source && project env source && (home env source).isSome then some source else none
  | _ => none

def report (entries statements : Array Name) : CoreM Unit := do
  let env ← getEnv
  for n in entries ++ statements do
    unless env.contains n do throwError "no declaration {n}"
  let program := reach env entries
  let mut statement : Array Name := #[]
  for s in statements do
    statement := statement ++ (← getConstInfo s).type.getUsedConstants
  let whole := reach env statement
  let mut lines : Array String := #[]
  let mut fresh := 0
  for n in whole do
    unless project env n do continue
    let some info := env.find? n | continue
    if let .axiomInfo _ := info then throwError "axiom {n}"
    let m := home env n
    if let .opaqueInfo _ := info then lines := lines.push s!"opaque {n}"
    unless program.contains n do
      if let some m := m then lines := lines.push s!"specification {m}"
      continue
    match kind m with
    | .fresh => fresh := fresh + 1
    | .extracted =>
      lines := lines.push s!"extracted {m.get!}"
      unless minor env n info do lines := lines.push s!"translated {m.get!} {n}"
    | .support =>
      if minor env n info || info matches .opaqueInfo _ then continue
      let from? := origin env n
      match from?.map (fun source => kind (home env source)) with
      | some .extracted =>
        lines := lines.push s!"extracted {(home env from?.get!).get!}"
        lines := lines.push s!"translated {(home env from?.get!).get!} {from?.get!}"
      | some .model =>
        -- A copy of a link is a link to the platform's function.
        if let .defnInfo d := info then
          unless link env d.value do lines := lines.push s!"model {(home env from?.get!).get!} {n}"
      | _ => lines := lines.push s!"support {m.get!} {n}"
    | .model =>
      if minor env n info then continue
      match info with
      | .defnInfo d => unless link env d.value do lines := lines.push s!"model {m.get!} {n}"
      | .opaqueInfo _ => pure ()
      | _ => lines := lines.push s!"model {m.get!} {n}"
  IO.println s!"fresh {fresh}"
  let mut last := ""
  for line in sorted lines do
    unless line == last do IO.println line
    last := line

end VerifyAudit
