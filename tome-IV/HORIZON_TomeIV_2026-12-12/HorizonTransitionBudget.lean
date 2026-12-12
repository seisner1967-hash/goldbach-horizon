/- SPDX-License-Identifier: Apache-2.0
T264-C2c: localization of the transition budget. Candidate proofs.
The uniform pointwise Leibniz estimates for the transition factors remain
an explicit mathematical obligation; see NOTE_T264C2c.md. -/
import HorizonMixedDecay
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Complex MeasureTheory Set
open scoped ContDiff BigOperators Classical
noncomputable section
namespace Horizon.TransitionBudget
open Horizon.SmoothWindow Horizon.MixedDecay

def band (a b delta : ℝ) : Set ℝ := Icc (a-delta) a ∪ Icc b (b+delta)

/-- On the open plateau all positive derivatives of the window vanish. -/
theorem window_deriv_plateau (a b delta u : ℝ) (hd : 0 < delta)
    (ha : a < u) (hb : u < b) (k : ℕ) (hk : k ≠ 0) :
    iteratedDeriv k (window a b delta) u = 0 := by
  have he : Set.EqOn (window a b delta) (fun _ : ℝ => (1 : ℝ)) (Ioo a b) := by
    intro x hx
    exact window_plateau a b delta x hd hx.1.le hx.2.le
  have hh := (he.iteratedDeriv_of_isOpen isOpen_Ioo k) (show u ∈ Ioo a b from ⟨ha,hb⟩)
  simpa [hk, iteratedDeriv_const] using hh

/-- The multiplier and all its derivatives vanish off its closed support. -/
theorem multiplier_deriv_outside (a b delta u : ℝ) (hd : 0 < delta)
    (hu : u < a-delta ∨ b+delta < u) (k : ℕ) :
    iteratedDeriv k (windowMultiplier a b delta) u = 0 := by
  rcases hu with hu|hu
  · have he : Set.EqOn (windowMultiplier a b delta) (fun _ : ℝ => (0 : ℂ)) (Iio (a-delta)) := by
      intro x hx
      simp [windowMultiplier, window_zero a b delta x hd (Or.inl (mem_Iio.mp hx).le)]
    have hh := (he.iteratedDeriv_of_isOpen isOpen_Iio k) (show u ∈ Iio (a-delta) from hu)
    cases k <;> simpa [iteratedDeriv_const] using hh
  · have he : Set.EqOn (windowMultiplier a b delta) (fun _ : ℝ => (0 : ℂ)) (Ioi (b+delta)) := by
      intro x hx
      simp [windowMultiplier, window_zero a b delta x hd (Or.inr (mem_Ioi.mp hx).le)]
    have hh := (he.iteratedDeriv_of_isOpen isOpen_Ioi k) (show u ∈ Ioi (b+delta) from hu)
    cases k <;> simpa [iteratedDeriv_const] using hh

/-- Exact integral of a constant on an interval, expressed via its indicator. -/
theorem interval_indicator_integral (l u C : ℝ) (h : l ≤ u) :
    (∫ x : ℝ, (Icc l u).indicator (fun _ => C) x) = (u-l)*C := by
  rw [integral_indicator_const C measurableSet_Icc]
  simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr h), smul_eq_mul]

theorem interval_indicator_integrable (l u C : ℝ) :
    Integrable ((Icc l u).indicator (fun _ : ℝ => C)) := by
  apply (integrable_indicator_iff measurableSet_Icc).2
  exact integrableOn_const (C := C) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

/-- A bulk bound plus a narrow-band bound. The length factor delta is exact.
The hypothesis is deliberately pointwise; this lemma does not assume a
uniform derivative estimate that has not yet been established in Lean. -/
theorem band_integral_le (f : ℝ → ℂ) (hf : Integrable f)
    (a b delta P Q : ℝ) (hab : a ≤ b) (hd : 0 ≤ delta) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : ∀ u : ℝ, ‖f u‖ ≤ (Icc a b).indicator (fun _ => P) u +
      (Icc (a-delta) a).indicator (fun _ => Q) u +
      (Icc b (b+delta)).indicator (fun _ => Q) u) :
    (∫ u : ℝ, ‖f u‖) ≤ (b-a)*P + 2*delta*Q := by
  have hi1 := interval_indicator_integrable a b P
  have hi2 := interval_indicator_integrable (a-delta) a Q
  have hi3 := interval_indicator_integrable b (b+delta) Q
  calc
    _ ≤ ∫ u : ℝ, (Icc a b).indicator (fun _ => P) u +
        (Icc (a-delta) a).indicator (fun _ => Q) u +
        (Icc b (b+delta)).indicator (fun _ => Q) u :=
      integral_mono hf.norm ((hi1.add hi2).add hi3) h
    _ = _ := by
      have hi12 : Integrable (fun u => (Icc a b).indicator (fun _ => P) u +
          (Icc (a-delta) a).indicator (fun _ => Q) u) := hi1.add hi2
      rw [integral_add hi12 hi3, integral_add hi1 hi2,
        interval_indicator_integral a b P hab,
        interval_indicator_integral (a-delta) a Q (by linarith),
        interval_indicator_integral b (b+delta) Q (by linarith)]
      ring

/-- The analytic gain in the band integration: a pointwise delta^{-k}
band budget becomes delta^{1-k}, with no assumption on primes. -/
theorem derivative_band_l1 (g : ℝ → ℂ) (hg : HasCompactSupport g)
    (hs : ContDiff ℝ ∞ g) (k : ℕ) (a b delta P Q : ℝ)
    (hab : a ≤ b) (hd : 0 < delta) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : ∀ u : ℝ, ‖iteratedDeriv k g u‖ ≤ (Icc a b).indicator (fun _ => P) u +
      (Icc (a-delta) a).indicator (fun _ => Q/delta^k) u +
      (Icc b (b+delta)).indicator (fun _ => Q/delta^k) u) :
    (∫ u : ℝ, ‖iteratedDeriv k g u‖) ≤ (b-a)*P + 2*delta*(Q/delta^k) :=
  band_integral_le _ (compact_derivatives_integrable g hg hs k) a b delta P _ hab hd.le hP
    (by positivity) h

/-- Abstract arithmetic of the two budget bounds for delta <= 1. -/
theorem budget_scale (delta U M1 M3 : ℝ) (hd : 0 < delta) (hd1 : delta ≤ 1)
    (hU : 0 ≤ U) (h1 : M1 ≤ U) (h3 : delta^2*M3 ≤ U) :
    1 ≤ delta⁻¹ ∧ M1 ≤ U ∧ M3 ≤ U*(delta⁻¹)^2 := by
  refine ⟨?_,h1,?_⟩
  · rw [← one_div]
    exact (le_div_iff₀ hd).2 (by simpa using hd1)
  · rw [inv_pow, ← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos hd 2)).2 (by simpa only [mul_comm] using h3)

end Horizon.TransitionBudget
