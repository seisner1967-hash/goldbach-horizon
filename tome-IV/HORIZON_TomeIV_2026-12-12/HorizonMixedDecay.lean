/- SPDX-License-Identifier: Apache-2.0
T264-C2c: mixed first/cubic decay with a free dilation parameter.
Candidate proofs; no new axioms. -/
import HorizonCharacterEnvelope
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open Complex MeasureTheory Set ArithmeticFunction
open scoped FourierTransform ContDiff BigOperators Classical
noncomputable section
namespace Horizon.MixedDecay
open Horizon.SmoothWindow Horizon.SmoothTransfer Horizon.ProgressionSmooth
open Horizon.Frequency Horizon.CharacterEnvelope Horizon.UniformSpectrum

/-- Keep the derivative budget at an arbitrary integral order. -/
def derivBudget (g : ℝ → ℂ) (k : ℕ) : ℝ :=
  (∫ u : ℝ, ‖g u‖) + ((2 * Real.pi)^k)⁻¹ * ∫ u : ℝ, ‖iteratedDeriv k g u‖

theorem inverse_decay_all (g : ℝ → ℂ) (hs : HasCompactSupport g)
    (hd : ContDiff ℝ ∞ g) :
    ∃ psi : SchwartzMap ℝ ℂ, (∀ u : ℝ, (𝓕 psi) u = g u) ∧
      ∀ (k : ℕ) (t : ℝ), (1 + |t|^k) * ‖psi t‖ ≤ derivBudget g k := by
  let G := hs.toSchwartzMap hd
  refine ⟨𝓕⁻ G, ?_, ?_⟩
  · intro u
    simp only [G, FourierTransform.fourier_fourierInv_eq, HasCompactSupport.toSchwartzMap_toFun]
  · intro k t
    have h := Real.one_add_pow_mul_norm_fourier_le (n := k)
      (hd.of_le (by simp)) (fun j _ => compact_derivatives_integrable g hs hd j) (-t)
    have he : (𝓕⁻ G) t = (𝓕 g) (-t) := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg] <;> rfl
    rw [he]
    simpa only [abs_neg, derivBudget] using h

/-- An elementary two-scale majorant; all parameters remain real and finite. -/
theorem mixed_scalar (x v U R : ℝ) (hx : 0 ≤ x) (hv : 0 ≤ v)
    (hU : 0 ≤ U) (hR : 1 ≤ R) (h1 : (1 + x) * v ≤ U)
    (h3 : (1 + x^3) * v ≤ U * R^2) :
    (1 + x/R)^2 * ((1+x)*v) ≤ 16*U := by
  have hr : 0 < R := by linarith
  have hz : 0 ≤ (1+x)*v := by positivity
  by_cases h : x ≤ R
  · have hh : x/R ≤ 1 := (div_le_iff₀ hr).2 (by simpa using h)
    have hp : (1+x/R)^2 ≤ 4 := by
      have hn : 0 ≤ x/R := by positivity
      nlinarith [mul_nonneg (show 0 ≤ 1-x/R by linarith) (show 0 ≤ 3+x/R by linarith)]
    calc
      _ ≤ 4*((1+x)*v) := mul_le_mul_of_nonneg_right hp hz
      _ ≤ 4*U := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ _ := by linarith
  · have hbig : R ≤ x := le_of_lt (lt_of_not_ge h)
    have hsum : R+x ≤ 2*(1+x) := by linarith
    have hsq : (R+x)^2 ≤ (2*(1+x))^2 := by
      nlinarith [mul_nonneg (show 0 ≤ 2*(1+x)-(R+x) by linarith)
        (show 0 ≤ 2*(1+x)+(R+x) by linarith)]
    have hc := mul_le_mul_of_nonneg_right (cubic_comparison x hx) hv
    have hb : (1+x)^3*v ≤ 4*(U*R^2) := by linarith only [hc,h3]
    have hb' : (R+x)^2*((1+x)*v) ≤ 16*U*R^2 := by
      calc
        _ ≤ (2*(1+x))^2*((1+x)*v) := mul_le_mul_of_nonneg_right hsq hz
        _ = 4*((1+x)^3*v) := by ring
        _ ≤ _ := by linarith only [hb]
    refine le_of_mul_le_mul_right ?_ (pow_pos hr 2)
    calc
      ((1+x/R)^2*((1+x)*v))*R^2 = (R+x)^2*((1+x)*v) := by field_simp [hr.ne'] <;> ring
      _ ≤ _ := hb'

theorem mixed_pointwise (psi : ℝ → ℂ) (U R : ℝ) (hU : 0 ≤ U) (hR : 1 ≤ R)
    (h1 : ∀ t, (1+|t|)*‖psi t‖ ≤ U)
    (h3 : ∀ t, (1+|t|^3)*‖psi t‖ ≤ U*R^2) (t : ℝ) :
    (1+|t|)*‖psi t‖ ≤ 16*U*decayKernel (t/R) := by
  have hr : 0 < R := by linarith
  have hx : 0 < 1+|t|/R := by positivity
  rw [decayKernel, abs_div, abs_of_pos hr, Real.rpow_neg hx.le, Real.rpow_two, ← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hx 2)).2
  rw [mul_comm ((1+|t|)*‖psi t‖)]
  exact mixed_scalar |t| ‖psi t‖ U R (abs_nonneg _) (norm_nonneg _) hU hR (h1 t) (h3 t)

theorem scaled_decay_integrable (R : ℝ) (hR : 0 < R) :
    Integrable (fun t : ℝ => decayKernel (t/R)) :=
  decayKernel_integrable.comp_div hR.ne'

theorem scaled_decay_integral (R : ℝ) (hR : 0 < R) :
    (∫ t : ℝ, decayKernel (t/R)) = R * ∫ t : ℝ, decayKernel t := by
  simpa only [abs_of_pos hR, smul_eq_mul] using
    (MeasureTheory.Measure.integral_comp_div decayKernel R)

/-- Transfer using the same fixed kernel as C2b, now dilated at scale R. -/
theorem mixed_envelope_transfer (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖))
    (psi : SchwartzMap ℝ ℂ) (X alpha A U R : ℝ) (hA : 0 ≤ A) (hU : 0 ≤ U) (hR : 1 ≤ R)
    (ht : ∀ t : ℝ, ‖twistSeries a (alpha-t/X)‖ ≤ A*(1+|t|))
    (h1 : ∀ t : ℝ, (1+|t|)*‖psi t‖ ≤ U)
    (h3 : ∀ t : ℝ, (1+|t|^3)*‖psi t‖ ≤ U*R^2) :
    ‖∑' n : ℕ, a n * phase ((n : ℝ)*alpha) * (𝓕 psi) ((n : ℝ)/X)‖ ≤
      16*A*U*R * ∫ t : ℝ, decayKernel t := by
  have hr : 0 < R := by linarith
  have hiK := (scaled_decay_integrable R hr).const_mul (16*A*U)
  have hd : ∀ t : ℝ, A*(1+|t|)*‖psi t‖ ≤ 16*A*U*decayKernel (t/R) := by
    intro t
    calc
      _ = A*((1+|t|)*‖psi t‖) := by ring
      _ ≤ A*(16*U*decayKernel (t/R)) := mul_le_mul_of_nonneg_left (mixed_pointwise psi U R hU hR h1 h3 t) hA
      _ = _ := by ring
  have hi : Integrable (fun t : ℝ => A*(1+|t|)*‖psi t‖) := by
    apply hiK.mono'
    · exact ((continuous_const.mul (continuous_const.add continuous_abs)).mul psi.continuous.norm).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ A*(1+|t|)*‖psi t‖)]
        exact hd t
  calc
    _ ≤ ∫ t : ℝ, A*(1+|t|)*‖psi t‖ := multiplier_envelope_bound a ha psi X alpha _ hi ht
    _ ≤ ∫ t : ℝ, 16*A*U*decayKernel (t/R) := integral_mono hi hiK hd
    _ = _ := by rw [integral_const_mul, scaled_decay_integral R hr]; ring

/-- C2b with the improved joint derivative budget, not a new hypothesis on primes. -/
theorem smooth_character_window_mixed (hGRH : PrimitiveGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q), chi ≠ 1 →
      ∀ (Y a b delta U R : ℝ), 1 ≤ Y → 0 < delta → 0 ≤ U → 1 ≤ R →
      derivBudget (windowMultiplier a b delta) 1 ≤ U →
      derivBudget (windowMultiplier a b delta) 3 ≤ U*R^2 →
      ‖∑' n : ℕ, chi (n : ZMod q)*(vonMangoldt n : ℂ)*
        (window a b delta ((n : ℝ)/Y) : ℂ)‖ ≤
      16*(GoldbachDensity.badMass q Y+C*Real.sqrt Y*(Real.log ((q : ℝ)*(2+Y))+2))*U*R *
        ∫ t : ℝ, decayKernel t := by
  obtain ⟨C,hC,h⟩ := nonprincipal_linear_bound hGRH
  refine ⟨C,hC,?_⟩
  intro q _ chi hchi Y a b delta U R hY hd hU hR h1 h3
  let g := windowMultiplier a b delta
  let A := GoldbachDensity.badMass q Y+C*Real.sqrt Y*(Real.log ((q : ℝ)*(2+Y))+2)
  have hbad : 0 ≤ GoldbachDensity.badMass q Y := tsum_nonneg fun n => by
    split_ifs <;> positivity [vonMangoldt_nonneg (n := n)]
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le (n := q)
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ (q : ℝ)*(2+Y) by nlinarith)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨psi,hpsi,hdecay⟩ := inverse_decay_all g (windowMultiplier_compact a b delta hd) (windowMultiplier_smooth a b delta)
  have ht (t : ℝ) : ‖twistSeries (charDamp chi Y) (0-t/Y)‖ ≤ A*(1+|t|) := by
    simpa only [zero_sub, neg_div, A] using h q chi hchi Y t hY
  have H := mixed_envelope_transfer (charDamp chi Y) (charDamp_summable chi Y hY) psi Y 0 A U R hA hU hR ht
    (fun t => by simpa only [pow_one] using (hdecay 1 t).trans h1)
    (fun t => (hdecay 3 t).trans h3)
  have hzero : phase 0 = 1 := by simp [phase]
  simp only [mul_zero,hzero,mul_one,hpsi] at H
  have he : (∑' n : ℕ, charDamp chi Y n * g ((n : ℝ)/Y)) =
    ∑' n : ℕ, chi (n : ZMod q)*(vonMangoldt n : ℂ)*(window a b delta ((n : ℝ)/Y) : ℂ) := by
    apply tsum_congr
    intro n
    unfold charDamp GoldbachDensityCircle.mangoldtWeight
    simp only [Complex.ofReal_mul, neg_div]
    rw [← mul_assoc, window_cancel]
  rw [he] at H
  exact H

end Horizon.MixedDecay
