/- SPDX-License-Identifier: Apache-2.0
T264-B ter: local analytic kernels and centered representatives.
Candidate, not compiled in author environment. -/
import HorizonFareyBins
import HorizonDampedModel
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Finset Complex
open scoped BigOperators Classical
noncomputable section
namespace Horizon.ArcKernel
open Horizon.Frequency Horizon.Farey

theorem exp_remainder_three_quarters (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp (-z)-1+z‖ ≤ (3/4 : ℝ)*‖z‖^2 := by
  have h := Complex.exp_bound (x := -z) (n := 2) (by simpa using hz) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial, norm_neg] at h
  convert h using 1 <;> ring_nf

theorem exp_den_lower (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖z‖/4 ≤ ‖1-Complex.exp (-z)‖ := by
  have h := norm_add_le (1-Complex.exp (-z)) (Complex.exp (-z)-1+z)
  rw [show 1-Complex.exp (-z)+(Complex.exp (-z)-1+z)=z by ring] at h
  have hr := exp_remainder_three_quarters z hz
  have hs : ‖z‖^2 ≤ ‖z‖ := by nlinarith [norm_nonneg z, mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz)]
  linarith

theorem resonant_inverse_error (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1) :
    ‖(1-Complex.exp (-z))⁻¹-z⁻¹‖ ≤ 3 := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hl := exp_den_lower z hz
  have hd : 0 < ‖1-Complex.exp (-z)‖ := by linarith
  have hd0 : 1-Complex.exp (-z) ≠ 0 := norm_pos_iff.mp hd
  rw [show (1-Complex.exp (-z))⁻¹-z⁻¹ =
      (Complex.exp (-z)-1+z)/((1-Complex.exp (-z))*z) by field_simp <;> ring,
      norm_div, norm_mul]
  apply (div_le_iff₀ (mul_pos hd hzn)).mpr
  have h := mul_le_mul_of_nonneg_right hl hzn.le
  nlinarith [exp_remainder_three_quarters z hz]

/-- Half-open centered representative; the endpoint -1/2 is included. -/
def centered (t : ℝ) : ℝ := t-((⌊t+1/2⌋ : ℤ) : ℝ)

theorem centered_bounds (t : ℝ) : -(1/2 : ℝ) ≤ centered t ∧ centered t < 1/2 := by
  have h1 := Int.floor_le (t+1/2)
  have h2 := Int.lt_floor_add_one (t+1/2)
  unfold centered
  constructor <;> linarith

theorem phase_centered (t : ℝ) : phase (centered t) = phase t := by
  unfold centered
  rw [sub_eq_add_neg, phase_add, ← Int.cast_neg, phase_int, mul_one]

theorem phase_chord_lower (t : ℝ) (ht : |t| ≤ 1/2) : 4*|t| ≤ ‖1-phase t‖ := by
  have harg : |Real.pi*t| ≤ Real.pi/2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]
  have hj := Real.mul_abs_le_abs_sin harg
  rw [abs_mul, abs_of_pos Real.pi_pos, show 2/Real.pi*(Real.pi*|t|)=2*|t| by
    field_simp [Real.pi_ne_zero]] at hj
  rw [norm_sub_rev, phase, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2*Real.pi*t/2=Real.pi*t by ring, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  linarith

theorem damped_inverse_le (r t : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (ht0 : t ≠ 0) (ht : |t| ≤ 1/2) :
    ‖(1-(r : ℂ)*phase t)⁻¹‖ ≤ (|t|⁻¹)/2 := by
  have hpos : 0 < |t| := abs_pos.mpr ht0
  have hl := phase_chord_lower t ht
  have hc := damped_chord_le r (phase t) hr hr1 (phase_norm t)
  have hd : 0 < ‖1-(r : ℂ)*phase t‖ := by linarith
  simp only [norm_inv, inv_eq_one_div, div_div, norm_div, norm_one]
  apply (div_le_div_iff₀ hd (by positivity)).mpr
  linarith

end Horizon.ArcKernel
