/- SPDX-License-Identifier: Apache-2.0
Definitions adapted from Goldbach.tech contributors,
CGandGameEngineLearner/goldbach-proofs, commit
2aff6265af6c0060b2ee34550e0ac418d99ac450,
lean/Conjectures/Goldbach/DyadicExceptionLittleOSqrt.lean.
The analytic assertion is a Prop, NOT an axiom or a theorem of this module.
-/
import Mathlib
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Prachar

def prefixError (q J x : ℕ) : ℝ :=
  (∑ j ∈ range J, ArithmeticFunction.vonMangoldt (x + q*(j+1))) -
    (q : ℝ)*J/(q.totient : ℝ)

def classStarts {q : ℕ} (a : (ZMod q)ˣ) (X : ℕ) :=
  (Finset.Icc X (2*X)).filter (fun x : ℕ => (x : ZMod q) = a)

def PracharReducedPrefix : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q X J : ℕ) [NeZero q], 1 ≤ J → 3*q*J ≤ X →
    (∑ a : (ZMod q)ˣ, ∑ x ∈ classStarts a X, (prefixError q J x)^2) ≤
      C*X*J*(1+Real.log X)^4

/-- Use the analytic hypothesis only as an explicit parameter. -/
theorem prachar_at_scale (h : PracharReducedPrefix) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q X J : ℕ) [NeZero q], 1 ≤ J → 3*q*J ≤ X →
      (∑ a : (ZMod q)ˣ, ∑ x ∈ classStarts a X, (prefixError q J x)^2) ≤
        C*X*J*(1+Real.log X)^4 := h

end Horizon.Prachar
