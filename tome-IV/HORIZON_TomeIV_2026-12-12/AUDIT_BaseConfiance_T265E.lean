/- Audit only (contre-audit du 11/12/2026). Not a lake root.
   Lists every non-Mathlib/non-Lean constant on which the *statement*
   (type, hypotheses included) of the final theorem depends, transitively
   through definition bodies. Proof bodies of theorems are not traversed:
   they cannot change the meaning of the statement.
   Run: lake env lean AUDIT_BaseConfiance_T265E.lean -/
import HorizonGoldbachExceptions
open Lean Elab Command

example (x b : ℝ) : Real.exp (-(x)^b) = Real.exp (-(x^b)) := rfl

elab "#trusted_base " n:ident : command => do
  let env ← getEnv
  let some ci := env.find? n.getId | throwError "introuvable"
  let mut todo : Array Name := ci.type.getUsedConstants
  let mut seen : NameSet := {}
  let mut out : Array String := #[]
  let mut fuel := 200000
  while todo.size > 0 && fuel > 0 do
    fuel := fuel - 1
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let mod := match env.getModuleIdxFor? c with
      | some idx => (env.header.moduleNames[idx.toNat]?).getD `unknown
      | none => `current
    let root := mod.getRoot.toString
    if root == "Mathlib" || root == "Init" || root == "Std" || root == "Lean" || root == "Batteries" || root == "Aesop" || root == "Qq" || root == "Plausible" || root == "ProofWidgets" || root == "LeanSearchClient" || root == "ImportGraph" then continue
    out := out.push s!"{c}   [{mod}]"
    match env.find? c with
    | some (.defnInfo d) => todo := todo ++ d.value.getUsedConstants ++ d.type.getUsedConstants
    | some (.thmInfo t) => todo := todo ++ t.type.getUsedConstants
    | some info => todo := todo ++ info.type.getUsedConstants
    | none => pure ()
  logInfo m!"{out.size} constantes hors Mathlib/Lean dans la base de confiance :\n{String.intercalate "\n" (out.qsort (· < ·)).toList}"

#trusted_base Horizon.GoldbachExceptions.dyadic_goldbach_of_published_inputs
