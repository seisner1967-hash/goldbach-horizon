/- SPDX-License-Identifier: Apache-2.0
T264-B ter: continuous/discrete arc profile bridge. Candidate. -/
import HorizonArcModelBound
import HorizonCompactWeight

open Finset Complex
open scoped BigOperators Classical
noncomputable section
namespace Horizon.ProfileBridge
open Horizon.ArcKernel Horizon.ArcGeometry Horizon.ArcModel Horizon.Frequency
open Horizon.Ramanujan Horizon.LogArcs GoldbachDensity

def arcZ (X b : ℝ) : ℂ := ((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*I

theorem arcZ_small (X b : ℝ) (hX : 256 ≤ X) (hb : |b| ≤ 1/8) : ‖arcZ X b‖ ≤ 1 := by
  have hx : 0 < X := by linarith
  have hi : X⁻¹ ≤ 1/256 := by
    rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hX
  have hn : ‖arcZ X b‖ ≤ X⁻¹+2*Real.pi*|b| := by
    unfold arcZ
    apply (norm_sub_le _ _).trans_eq
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,abs_of_pos Real.pi_pos]
  nlinarith only [hn,hi,mul_le_mul_of_nonneg_left hb (show 0≤2*Real.pi by positivity),Real.pi_lt_d2]

theorem arcZ_exponential (X b : ℝ) :
    (Real.exp (-X⁻¹):ℂ)*phase b = Complex.exp (-arcZ X b) := by
  rw [Complex.ofReal_exp,phase,← Complex.exp_add]
  congr 1
  unfold arcZ
  push_cast
  ring

theorem reduced_mem_fullPairs {D : ℕ} {s : ℕ × ℕ} (hs : reducedPair s) :
    s ∈ fullPairs D ↔ s.1 ≤ D := by
  rw [mem_fullPairs]
  constructor
  · exact fun h => (mem_Icc.mp h.1).2
  · intro hd
    exact ⟨mem_Icc.mpr ⟨hs.1,hd⟩,mem_filter.mpr ⟨mem_range.mpr hs.2.1,hs.2.2.symm⟩⟩

theorem profile_weight (X b : ℝ) (q : ℕ) :
    majorProfile X q b = moebiusWeight q*(arcZ X b)⁻¹ := by
  unfold majorProfile moebiusWeight arcZ
  push_cast
  ring

/-- A finite, explicit bound for the damped rational model, on any arc with
negative reduced center. The logarithmic Mangoldt arc estimate is still to be
connected to this coordinate convention in the next module. -/
theorem model_profile_arc_compare (D : ℕ) (s : ℕ × ℕ) (X b : ℝ)
    (hD : 1 ≤ D) (hs : reducedPair s) (hX : 256 ≤ X)
    (hb : |b| ≤ 1/(2*(D:ℝ)*(s.1:ℝ))) (hb8 : |b| ≤ 1/8) :
    ‖(∑' n : ℕ, fullModel D n*(Real.exp (-X⁻¹):ℂ)^n*phase ((n:ℝ)*(b-frac s))) -
      majorProfile X s.1 b‖ ≤ offBudget D s.1+3+
      (Real.exp 6*(1+Real.log (s.1:ℝ)))*(X/(D:ℝ)) := by
  have hx : 0<X := by linarith
  have hz : arcZ X b ≠ 0 := phase_den_ne hx b
  have hr : Real.exp (-X⁻¹)<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hx))
  have h := model_arc_compare D s b (Real.exp (-X⁻¹)) (arcZ X b) hD hs hb
    (Real.exp_pos _).le hr hz (arcZ_small X b hX hb8) (arcZ_exponential X b)
  have hn : 0 ≤ (Real.exp 6*(1+Real.log (s.1:ℝ)))*(X/(D:ℝ)) := by
    have hlog := Real.log_nonneg (show (1:ℝ) ≤ s.1 by exact_mod_cast hs.1)
    positivity
  by_cases hm : s ∈ fullPairs D
  · rw [if_pos hm,← profile_weight] at h
    linarith
  · rw [if_neg hm,sub_zero] at h
    have hd : D < s.1 := lt_of_not_ge (fun hsD => hm ((reduced_mem_fullPairs hs).mpr hsD))
    have hp := minor_profile_log hx hs.1 hD (b := b) (Or.inl hd)
    exact (norm_sub_le _ _).trans (add_le_add h hp)

end Horizon.ProfileBridge
