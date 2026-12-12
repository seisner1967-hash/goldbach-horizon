/- SPDX-License-Identifier: Apache-2.0
T264-C2b: direct smooth interval and a cubic Fourier envelope.
Candidate; no additional axioms. -/
import HorizonProgressionSmooth
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

open Complex MeasureTheory Set
open scoped FourierTransform ContDiff BigOperators Classical
noncomputable section
namespace Horizon.SmoothWindow
open Horizon.SmoothTransfer Horizon.ProgressionSmooth Horizon.Frequency

def window (a b delta u : ℝ) : ℝ :=
  Real.smoothTransition ((u-a+delta)/delta) *
    Real.smoothTransition ((b+delta-u)/delta)

theorem window_bounds (a b delta u : ℝ) : 0 ≤ window a b delta u ∧ window a b delta u ≤ 1 := by
  unfold window
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul 1)⟩

theorem window_plateau (a b delta u : ℝ) (hd : 0 < delta) (ha : a ≤ u) (hb : u ≤ b) :
    window a b delta u = 1 := by
  unfold window
  have h1 : 1 ≤ (u-a+delta)/delta := (le_div_iff₀ hd).2 (by linarith)
  have h2 : 1 ≤ (b+delta-u)/delta := (le_div_iff₀ hd).2 (by linarith)
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, one_mul]

theorem window_zero (a b delta u : ℝ) (hd : 0 < delta)
    (h : u ≤ a-delta ∨ b+delta ≤ u) : window a b delta u = 0 := by
  unfold window
  rcases h with h|h
  · have h1 : (u-a+delta)/delta ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]
  · have h2 : (b+delta-u)/delta ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]

theorem window_smooth (a b delta : ℝ) : ContDiff ℝ ∞ (window a b delta) := by
  unfold window
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

def windowMultiplier (a b delta : ℝ) (u : ℝ) : ℂ :=
  ((Real.exp u * window a b delta u : ℝ) : ℂ)

theorem windowMultiplier_smooth (a b delta : ℝ) : ContDiff ℝ ∞ (windowMultiplier a b delta) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.mul (window_smooth a b delta))

theorem windowMultiplier_compact (a b delta : ℝ) (hd : 0 < delta) :
    HasCompactSupport (windowMultiplier a b delta) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := a-delta) (b := b+delta))
  intro u hu
  by_contra hn
  simp only [mem_Icc, not_and_or, not_le] at hn
  have hz := window_zero a b delta u hd (hn.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))
  exact hu (by simp [windowMultiplier, hz])

theorem window_cancel (c : ℂ) (a b delta u : ℝ) :
    c * (Real.exp (-u) : ℂ) * windowMultiplier a b delta u =
      c * (window a b delta u : ℂ) := by
  unfold windowMultiplier
  simp only [Complex.ofReal_mul]
  calc
    _ = c * ((Real.exp (-u) : ℂ) * (Real.exp u : ℂ)) * (window a b delta u : ℂ) := by ring
    _ = _ := by rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]; simp

/-- Smooth compact multipliers have integrable derivatives of every order. -/
theorem compact_derivatives_integrable (g : ℝ → ℂ) (hs : HasCompactSupport g)
    (hd : ContDiff ℝ ∞ g) (k : ℕ) : Integrable (iteratedDeriv k g) := by
  have H : ∀ j : ℕ, ∃ G : SchwartzMap ℝ ℂ, (G : ℝ → ℂ) = iteratedDeriv j g := by
    intro j
    induction j with
    | zero => exact ⟨hs.toSchwartzMap hd, by rw [iteratedDeriv_zero]; rfl⟩
    | succ j ih =>
      obtain ⟨G,hG⟩ := ih
      refine ⟨SchwartzMap.derivCLM ℝ ℂ G, ?_⟩
      funext u
      rw [SchwartzMap.derivCLM_apply, hG, iteratedDeriv_succ]
  obtain ⟨G,hG⟩ := H k
  rw [← hG]
  exact G.integrable

/-- Cubic envelope for the inverse transform, derived from the third derivative.
The derivative integrability and its budget remain explicit at this interface. -/
theorem inverse_cubic_decay (g : ℝ → ℂ) (hs : HasCompactSupport g)
    (hd : ContDiff ℝ ∞ g) (hi : ∀ k ≤ 3, Integrable (iteratedDeriv k g)) :
    ∃ psi : SchwartzMap ℝ ℂ, (∀ u : ℝ, (𝓕 psi) u = g u) ∧
      ∀ t : ℝ, (1+|t|^3) * ‖psi t‖ ≤
        (∫ u : ℝ, ‖g u‖) + ((2*Real.pi)^3)⁻¹ * ∫ u : ℝ, ‖iteratedDeriv 3 g u‖ := by
  let G := hs.toSchwartzMap hd
  refine ⟨𝓕⁻ G, ?_, ?_⟩
  · intro u
    simp only [G, FourierTransform.fourier_fourierInv_eq, HasCompactSupport.toSchwartzMap_toFun]
  · intro t
    have h := Real.one_add_pow_mul_norm_fourier_le (n := 3)
      (hd.of_le (by simp)) hi (-t)
    have he : (𝓕⁻ G) t = (𝓕 g) (-t) := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg] <;> rfl
    rw [he]
    simpa only [abs_neg] using h

/-- (1+x)^3 ≤ 4(1+x^3) for x ≥ 0. -/
theorem cubic_comparison (x : ℝ) (hx : 0 ≤ x) : (1+x)^3 ≤ 4*(1+x^3) := by
  nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+1 by linarith)]

def decayKernel (t : ℝ) : ℝ := (1+|t|)^(- (2 : ℝ))

theorem decayKernel_integrable : Integrable decayKernel := by
  unfold decayKernel
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num))

/-- A polynomial envelope of degree one times cubic Fourier decay has an
integrable fixed majorant. No frequency cutoff or logarithmic loss here. -/
theorem linear_times_cubic (psi : ℝ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ t : ℝ, (1+|t|^3)*‖psi t‖ ≤ M) (t : ℝ) :
    (1+|t|)*‖psi t‖ ≤ 4*M*decayKernel t := by
  have hx : 0 < 1+|t| := by positivity
  rw [decayKernel, Real.rpow_neg hx.le, Real.rpow_two]
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hx 2)).2
  have h1 := mul_le_mul_of_nonneg_right (cubic_comparison |t| (abs_nonneg t)) (norm_nonneg (psi t))
  have h2 := mul_le_mul_of_nonneg_left (h t) (show (0 : ℝ) ≤ 4 by norm_num)
  rw [show (1+|t|)*‖psi t‖ * (1+|t|)^2 = (1+|t|)^3 * ‖psi t‖ by ring]
  linarith

/-- General transfer with a linear Fourier envelope and a cubic inverse-transform
budget. This consumes only finite derivative norms, not a uniform sup of the twist. -/
theorem linear_envelope_transfer (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖))
    (psi : SchwartzMap ℝ ℂ) (X alpha A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (ht : ∀ t : ℝ, ‖twistSeries a (alpha-t/X)‖ ≤ A*(1+|t|))
    (hp : ∀ t : ℝ, (1+|t|^3)*‖psi t‖ ≤ M) :
    ‖∑' n : ℕ, a n * phase ((n : ℝ)*alpha) * (𝓕 psi) ((n : ℝ)/X)‖ ≤
      4*A*M * ∫ t : ℝ, decayKernel t := by
  have hd : ∀ t : ℝ, A*(1+|t|)*‖psi t‖ ≤ 4*A*M*decayKernel t := by
    intro t
    calc
      _ = A*((1+|t|)*‖psi t‖) := by ring
      _ ≤ A*(4*M*decayKernel t) := mul_le_mul_of_nonneg_left (linear_times_cubic psi M hM hp t) hA
      _ = _ := by ring
  have hi : Integrable (fun t : ℝ => A*(1+|t|)*‖psi t‖) := by
    apply (decayKernel_integrable.const_mul (4*A*M)).mono'
    · exact ((continuous_const.mul (continuous_const.add continuous_abs)).mul psi.continuous.norm).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ A*(1+|t|)*‖psi t‖)]
        exact hd t
  calc
    _ ≤ ∫ t : ℝ, A*(1+|t|)*‖psi t‖ := multiplier_envelope_bound a ha psi X alpha _ hi ht
    _ ≤ ∫ t : ℝ, 4*A*M*decayKernel t := integral_mono hi (decayKernel_integrable.const_mul _) hd
    _ = _ := integral_const_mul _ _

end Horizon.SmoothWindow
