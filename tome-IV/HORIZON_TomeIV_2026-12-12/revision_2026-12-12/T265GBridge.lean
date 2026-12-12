/- SPDX-License-Identifier: Apache-2.0
T265-G: candidate only. DO NOT add to current lakefile. Requires a common Lean/Mathlib build of both projects.
Upstream: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
Proof of GRH by Levent Alpöge with Claude; shorter edition by Luke Sernau and colleagues with Claude.
-/
import Main
import HorizonGoldbachExceptions

namespace Horizon.GRHBridge
open Horizon.UniformSpectrum Horizon.PracharBridge Horizon.PublishedStructure
open Horizon.GoldbachExceptions

theorem primitiveGRH_from_upstream : PrimitiveGRH := by
  intro Q inst χ s hprim h0 h1 hz
  exact LFunction_eq_zero_re_of_isPrimitive Q χ hprim s h0 h1 hz

/-- Same variance, now stated with no GRH implication. This is still an external input. -/
def PracharVariance : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q X h : ℕ) [NeZero q], 2 ≤ X → q ≤ X →
    q ≤ h → h ≤ X → integralVariance q X h ≤ C*X*h*(Real.log ((q:ℝ)*X))^2

theorem prachar_restricted_iff_variance : PracharIntegralRestricted ↔ PracharVariance := by
  constructor
  · intro hp
    exact hp primitiveGRH_from_upstream
  · intro hp _
    exact hp

theorem dyadic_goldbach_from_upstream_grh
    (hp : PracharVariance) (hb : BSGTwoSet) (hs : SandersProperGAP) :
    ∀ β : ℝ, 0 < β → β < 1/5 →
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        ((exceptions X).card:ℝ) ≤ C*Real.sqrt (X:ℝ)*Real.exp (-(Real.log (X:ℝ))^β) :=
  dyadic_goldbach_of_published_inputs primitiveGRH_from_upstream
    (prachar_restricted_iff_variance.mpr hp) hb hs

#print axioms primitiveGRH_from_upstream
#print axioms prachar_restricted_iff_variance
#print axioms dyadic_goldbach_from_upstream_grh
end Horizon.GRHBridge
