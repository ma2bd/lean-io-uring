import Uring
import Lean.Util.CollectAxioms
import Lean.CoreM

/-!
# The axiom audit

Checks two invariants over the compiled `Uring` environment:
1. Every declaration in `Uring.Spec.*` (all formal specifications and mechanized proofs T1–T4)
   depends on no axiom beyond `propext`, `Classical.choice`, and `Quot.sound`.
2. No declaration anywhere in `Uring.*` uses `sorryAx` or `Lean.ofReduceBool`.

Run after building with: `lake env lean Audit.lean`
-/

open Lean

/-- The axioms allowed in pure specifications and proofs (`Uring.Spec.*`). -/
def allowedProofAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Forbidden axioms anywhere in the development. -/
def forbiddenAnywhere : List Name := [``sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler]

def moduleOf (env : Environment) (c : Name) : Option Name :=
  match env.getModuleIdxFor? c with
  | some idx => some env.header.moduleNames[idx.toNat]!
  | none => none

#eval show CoreM Unit from do
  let env ← getEnv
  let mut checkedSpec := 0
  let mut checkedAll := 0
  let mut badSpec : Array (Name × Array Name) := #[]
  let mut badAny : Array (Name × Array Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if c.isInternal then continue
    let some m := moduleOf env c | continue
    if !(`Uring).isPrefixOf m then continue
    checkedAll := checkedAll + 1
    let axioms ← collectAxioms c
    let badA := axioms.filter fun a => forbiddenAnywhere.contains a
    if !badA.isEmpty then
      badAny := badAny.push (c, badA)
    if (`Uring.Spec).isPrefixOf m then
      checkedSpec := checkedSpec + 1
      let badS := axioms.filter fun a => !allowedProofAxioms.contains a
      if !badS.isEmpty then
        badSpec := badSpec.push (c, badS)
  if badSpec.isEmpty && badAny.isEmpty then
    IO.println s!"axiom audit: {checkedAll} Uring declarations (0 sorry/unsafe), {checkedSpec} Uring.Spec declarations (none beyond {allowedProofAxioms})"
  else
    for (c, ax) in badAny do
      IO.eprintln s!"axiom audit (forbidden): {c} depends on {ax}"
    for (c, ax) in badSpec do
      IO.eprintln s!"axiom audit (Uring.Spec): {c} depends on {ax}"
    throwError s!"axiom audit failed: {badAny.size} forbidden, {badSpec.size} spec violations"
