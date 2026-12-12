/- SPDX-License-Identifier: Apache-2.0
HORIZON T264-B bis. Fourier multiplier transfer for absolutely summable sequences.
Candidate, not compiled in the author environment. Uses Mathlib's Schwartz inversion
and integral_tsum_of_summable_integral_norm, not an additional analytic hypothesis. -/
import HorizonDirichletBlocks
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.NumberTheory.LSeries.WienerIkehara

open Complex MeasureTheory Filter Set SchwartzMap
open scoped FourierTransform ContDiff BigOperators Classical
noncomputable section
namespace Horizon.SmoothTransfer
open Horizon.Frequency

def twistSeries (a : ℕ → ℂ) (alpha : ℝ) : ℂ :=
  ∑' n : ℕ, a n * phase ((n : ℝ)*alpha)

theorem phase_continuous : Continuous phase := by
  unfold phase
  fun_prop

/-- A compact smooth multiplier has an inverse Fourier transform in Schwartz space. -/
theorem compact_multiplier (g : ℝ → ℂ) (hs : HasCompactSupport g)
    (hd : ContDiff ℝ ∞ g) : ∃ psi : 𝓢(ℝ, ℂ), ∀ u : ℝ, (𝓕 psi) u = g u := by
  refine ⟨𝓕⁻ (hs.toSchwartzMap hd), fun u => ?_⟩
  simp only [FourierTransform.fourier_fourierInv_eq, HasCompactSupport.toSchwartzMap_toFun]

theorem fourier_phase_integral (psi : 𝓢(ℝ, ℂ)) (u : ℝ) :
    (𝓕 psi) u = ∫ t : ℝ, phase (-(t*u))*psi t := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [smul_eq_mul, phase]
  congr 1
  congr 1
  push_cast
  ring

/-- The sign is minus because psi is the inverse Fourier transform of the multiplier. -/
theorem multiplier_identity (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖))
    (psi : 𝓢(ℝ, ℂ)) (X alpha : ℝ) :
    (∑' n : ℕ, a n*phase ((n : ℝ)*alpha)*(𝓕 psi) ((n : ℝ)/X)) =
      ∫ t : ℝ, twistSeries a (alpha-t/X)*psi t := by
  let F := fun (n : ℕ) (t : ℝ) => a n*phase ((n : ℝ)*(alpha-t/X))*psi t
  have hnorm : ∀ n t, ‖F n t‖ = ‖a n‖*‖psi t‖ := by
    intro n t
    simp [F, norm_mul, phase_norm]
  have hint : ∀ n, Integrable (F n) := by
    intro n
    apply (psi.integrable.norm.const_mul ‖a n‖).mono'
    · exact ((continuous_const.mul (phase_continuous.comp (by fun_prop))).mul psi.continuous).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t => (hnorm n t).le
  have hsum : Summable (fun n => ∫ t : ℝ, ‖F n t‖) := by
    simp_rw [hnorm, integral_const_mul]
    exact ha.mul_right _
  calc
    _ = ∑' n : ℕ, ∫ t : ℝ, F n t := by
      apply tsum_congr
      intro n
      rw [fourier_phase_integral, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with t
      dsimp only [F]
      rw [show (n : ℝ)*(alpha-t/X) = (n : ℝ)*alpha + -(t*((n : ℝ)/X)) by ring, phase_add]
      ring
    _ = ∫ t : ℝ, ∑' n : ℕ, F n t := integral_tsum_of_summable_integral_norm hint hsum
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with t
      simp only [twistSeries, F, tsum_mul_right]

theorem multiplier_bound (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖))
    (psi : 𝓢(ℝ, ℂ)) (X alpha C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ beta : ℝ, ‖twistSeries a beta‖ ≤ C) :
    ‖∑' n : ℕ, a n*phase ((n : ℝ)*alpha)*(𝓕 psi) ((n : ℝ)/X)‖ ≤
      C*(∫ t : ℝ, ‖psi t‖) := by
  rw [multiplier_identity a ha psi X alpha, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (psi.integrable.norm.const_mul C)
  exact Filter.Eventually.of_forall fun t => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

/-- General transfer from an exponentially damped sequence to a smooth compact multiplier.
Absolute summability is a separate explicit hypothesis, discharged for Lambda-F_D by
its elementary logarithmic growth and the fixed-D boundedness of F_D. -/
theorem compact_transfer (g : ℝ → ℂ) (hs : HasCompactSupport g) (hd : ContDiff ℝ ∞ g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : ℕ → ℂ) (X C : ℝ), 0 ≤ C →
      Summable (fun n => ‖a n‖) → (∀ beta : ℝ, ‖twistSeries a beta‖ ≤ C) →
      ∀ alpha : ℝ, ‖∑' n : ℕ, a n*phase ((n : ℝ)*alpha)*g ((n : ℝ)/X)‖ ≤ C*K := by
  obtain ⟨psi,hpsi⟩ := compact_multiplier g hs hd
  refine ⟨∫ t : ℝ, ‖psi t‖, integral_nonneg (fun t => norm_nonneg _), ?_⟩
  intro a X C hC ha hb alpha
  simpa only [hpsi] using multiplier_bound a ha psi X alpha C hC hb

end Horizon.SmoothTransfer
