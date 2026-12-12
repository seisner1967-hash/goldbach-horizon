/- SPDX-License-Identifier: Apache-2.0
T264-B quater. Candidate: uniform spectrum from the pinned upstream arc theorem
and the certified Horizon profile and Schwartz bridges. No new axiom. -/
import HorizonProfileBridge
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open Complex Finset
open scoped BigOperators Classical ContDiff
noncomputable section
namespace Horizon.UniformSpectrum
open Horizon.Frequency Horizon.Prachar Horizon.Ramanujan Horizon.DampedModel
open Horizon.SmoothTransfer Horizon.ArcGeometry Horizon.ArcModel Horizon.ProfileBridge
open Horizon.LogArcs Horizon.CompactWeight GoldbachDensity GoldbachDensityCircle

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- Exactly the primitive-character antecedent of the logarithmic arc theorem. -/
def PrimitiveGRH : Prop := ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
  χ.IsPrimitive → 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2

def damp (X : ℝ) (n : ℕ) : ℂ := (Real.exp (-((n : ℝ)/X)) : ℂ)
def dampedResidual (D : ℕ) (X : ℝ) (n : ℕ) : ℂ := Horizon.Frequency.residual D n * damp X n

def spectralBudget (C X : ℝ) (D : ℕ) : ℝ :=
  C * (X^(3/4 : ℝ)*(1+Real.log X)) + 2*(D : ℝ)*Real.sqrt X +
  (D : ℝ)^2*(1+Real.log ((D : ℝ)^2)) + 3 + Real.exp 6*(1+Real.log X)*(X/(D : ℝ))

theorem damp_pow (X : ℝ) (n : ℕ) : damp X n = (Real.exp (-X⁻¹) : ℂ)^n := by
  unfold damp
  rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
  congr 2
  rw [div_eq_mul_inv]
  ring

theorem mangoldt_damp (X : ℝ) (n : ℕ) : mangoldtC n * damp X n = mangoldtWeight X n := by
  simp only [mangoldtC, damp, mangoldtWeight, neg_div, Complex.ofReal_mul]

theorem fourier_phase (n : ℕ) (t : ℝ) :
    fourier (n : ℤ) (t : AddCircle (1 : ℝ)) = phase ((n : ℝ)*t) := by
  rw [fourier_coe_apply, phase]
  congr 1
  push_cast
  ring

theorem series_on_circle (a : ℕ → ℂ) (t : ℝ) :
    positiveFrequencySeries a (t : AddCircle (1 : ℝ)) = twistSeries a t := by
  unfold positiveFrequencySeries twistSeries
  apply tsum_congr
  intro n
  rw [fourier_phase]

theorem twist_eq_of_circle (a : ℕ → ℂ) {t u : ℝ}
    (h : (t : AddCircle (1 : ℝ)) = (u : AddCircle (1 : ℝ))) :
    twistSeries a t = twistSeries a u := by
  rw [← series_on_circle, ← series_on_circle, h]

theorem model_damp_abs_summable (D : ℕ) (X : ℝ) (hX : 0 < X) :
    Summable (fun n => ‖fullModel D n * damp X n‖) := by
  have hr : |Real.exp (-X⁻¹)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (inv_pos.mpr hX))
  have h := (fullModel_damped_hasSum D (Real.exp (-X⁻¹)) 0 hr).summable.norm
  have hzero : phase 0 = 1 := by simp [phase]
  simpa only [mul_zero, hzero, mul_one, ← damp_pow] using h

theorem residual_damp_abs_summable (D : ℕ) (X : ℝ) (hX : 1 ≤ X) :
    Summable (fun n => ‖dampedResidual D X n‖) := by
  have hM := mangoldtWeight_summable hX
  have hF := model_damp_abs_summable D X (by linarith)
  apply (hM.add hF).of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  unfold dampedResidual Horizon.Frequency.residual
  rw [sub_mul, mangoldt_damp]
  exact norm_sub_le _ _

theorem twist_residual_split (D : ℕ) (X alpha : ℝ) (hX : 1 ≤ X) :
    twistSeries (dampedResidual D X) alpha =
      twistSeries (mangoldtWeight X) alpha -
      twistSeries (fun n => fullModel D n * damp X n) alpha := by
  have hM : Summable (fun n => mangoldtWeight X n * phase ((n : ℝ)*alpha)) :=
    summable_norm_iff.mp (by simpa only [norm_mul, phase_norm, mul_one] using mangoldtWeight_summable hX)
  have hF : Summable (fun n => fullModel D n * damp X n * phase ((n : ℝ)*alpha)) :=
    summable_norm_iff.mp (by simpa only [norm_mul, phase_norm, mul_one] using model_damp_abs_summable D X (by linarith))
  unfold twistSeries
  rw [← hM.tsum_sub hF]
  apply tsum_congr
  intro n
  unfold dampedResidual Horizon.Frequency.residual
  rw [sub_mul, mangoldt_damp, sub_mul]

/-- Use upstream's circle approximation at -alpha. The model has negative
center; the Mangoldt theorem permits numerator q-a even when a=0,q=1. -/
theorem select_negative_arc (X alpha : ℝ) (hX : 256 ≤ X) :
    ∃ s : ℕ × ℕ, ∃ b : ℝ, reducedPair s ∧ (s.1 : ℝ) ≤ Real.sqrt X ∧
      |b| ≤ 1/(Real.sqrt X*(s.1 : ℝ)) ∧
      (alpha : AddCircle (1 : ℝ)) = ((b-frac s : ℝ) : AddCircle (1 : ℝ)) := by
  have hx : 0 ≤ X := by linarith
  have hsqrt : (16 : ℝ) ≤ Real.sqrt X := by
    have h := Real.sqrt_le_sqrt hX
    norm_num at h
    exact h
  let M : ℕ := ⌊Real.sqrt X⌋₊
  have hM : 0 < M := (show 0 < 1 by decide).trans_le (Nat.le_floor (by linarith : (1 : ℝ) ≤ Real.sqrt X))
  obtain ⟨s, hs, beta, he, hb⟩ := exists_rational_arc_approximation ((-alpha : ℝ) : AddCircle (1 : ℝ)) M hM
  obtain ⟨hq,hqM,ha,hcop⟩ := mem_majorArcIndices.mp hs
  have hqR : (0 : ℝ) < s.1 := by exact_mod_cast hq
  have hm : (M : ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg X)
  have hm' : Real.sqrt X < (M : ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨s,-beta,⟨hq,ha,hcop⟩, (Nat.cast_le.mpr hqM).trans hm,?_,?_⟩
  · rw [abs_neg]
    exact hb.trans (one_div_le_one_div_of_le (mul_pos (by linarith) hqR)
      (mul_le_mul_of_nonneg_right hm'.le hqR.le))
  · have hh := congrArg Neg.neg he
    rw [← AddCircle.coe_neg, neg_neg, ← AddCircle.coe_neg] at hh
    rw [show -(beta+arcCenter s) = -beta-frac s by unfold arcCenter frac; ring] at hh
    exact hh

/-- The numerator q-a need not be canonical for rational_arc_log_error. -/
theorem complementary_arc (s : ℕ × ℕ) (hs : reducedPair s) (b : ℝ) :
    (s.1-s.2).Coprime s.1 ∧
    ((b+arcCenter (s.1,s.1-s.2) : ℝ) : AddCircle (1 : ℝ)) =
      ((b-frac s : ℝ) : AddCircle (1 : ℝ)) := by
  refine ⟨(Nat.coprime_self_sub_left hs.2.1.le).mpr hs.2.2,?_⟩
  have hq : (s.1 : ℝ) ≠ 0 := by exact_mod_cast hs.1.ne'
  have he : b+arcCenter (s.1,s.1-s.2) = (b-frac s)+1 := by
    unfold arcCenter frac
    dsimp only
    rw [Nat.cast_sub hs.2.1.le]
    field_simp <;> ring
  rw [he, AddCircle.coe_add_period]

theorem spectralBudget_nonneg (C X : ℝ) (D : ℕ) (hC : 0 ≤ C) (hX : 256 ≤ X) (hD : 1 ≤ D) :
    0 ≤ spectralBudget C X D := by
  have hlog := Real.log_nonneg (show 1 ≤ X by linarith)
  have hlogD := Real.log_nonneg (show (1 : ℝ) ≤ (D : ℝ)^2 by
    have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
    nlinarith)
  unfold spectralBudget
  positivity

/-- Uniform damped spectrum, with only primitive GRH and finite scale conditions. -/
theorem uniform_damped_bound (hGRH : PrimitiveGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (X alpha : ℝ), 256 ≤ X → 1 ≤ D →
      4*(D : ℝ) ≤ Real.sqrt X →
      ‖twistSeries (dampedResidual D X) alpha‖ ≤ spectralBudget C X D := by
  obtain ⟨C,hC,H⟩ := rational_arc_log_error hGRH
  refine ⟨C,hC,?_⟩
  intro D X alpha hX hD hsize
  obtain ⟨s,b,hs,hqX,hb,hcircle⟩ := select_negative_arc X alpha hX
  have hq : (0 : ℝ) < s.1 := by exact_mod_cast hs.1
  have hq1 : (1 : ℝ) ≤ s.1 := by exact_mod_cast hs.1
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hx : 0 < X := by linarith
  have hsqrt : (16 : ℝ) ≤ Real.sqrt X := by
    have h := Real.sqrt_le_sqrt hX
    norm_num at h
    exact h
  have hsp : 0 < Real.sqrt X := by linarith
  have hb1 : |b| ≤ 1/(2*(D : ℝ)*(s.1 : ℝ)) := hb.trans
    (one_div_le_one_div_of_le (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_right hsize hq.le, mul_nonneg hd.le hq.le]))
  have hb8 : |b| ≤ 1/8 := hb.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith only [mul_le_mul_of_nonneg_left hq1 hsp.le,hsqrt]))
  have hbUp : |b| ≤ (2/Real.sqrt X)/(s.1 : ℝ) := by
    apply hb.trans
    rw [div_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨hc,he⟩ := complementary_arc s hs b
  have hm := H X (s.1,s.1-s.2) b hX hs.1 hc hqX hbUp
  have hm' : ‖twistSeries (mangoldtWeight X) alpha - majorProfile X s.1 b‖ ≤ C*(X^(3/4 : ℝ)*(1+Real.log X)) := by
    rw [← series_on_circle, hcircle, ← he]
    exact hm
  have hf := model_profile_arc_compare D s X b hD hs hX hb1 hb8
  have hf' : ‖twistSeries (fun n => fullModel D n*damp X n) alpha - majorProfile X s.1 b‖ ≤
      offBudget D s.1+3+(Real.exp 6*(1+Real.log (s.1 : ℝ)))*(X/(D : ℝ)) := by
    rw [twist_eq_of_circle _ hcircle]
    simpa only [twistSeries, damp_pow] using hf
  have hqlog := Real.log_le_log hq (hqX.trans (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith : 1 ≤ X))))
  have hterm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hqlog) (Real.exp_pos 6).le) (show 0 ≤ X/(D : ℝ) by positivity)
  have hoff := mul_le_mul_of_nonneg_left hqX (show 0 ≤ 2*(D : ℝ) by positivity)
  rw [twist_residual_split D X alpha (by linarith)]
  calc
    _ = ‖(twistSeries (mangoldtWeight X) alpha-majorProfile X s.1 b) -
        (twistSeries (fun n => fullModel D n*damp X n) alpha-majorProfile X s.1 b)‖ := by
      congr 1 <;> ring
    _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add hm' hf'
    _ ≤ spectralBudget C X D := by unfold offBudget spectralBudget at *; linarith

theorem uniform_compact_bound (hGRH : PrimitiveGRH) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ (D : ℕ) (X alpha : ℝ), 256 ≤ X → 1 ≤ D →
      4*(D : ℝ) ≤ Real.sqrt X →
      ‖∑' n : ℕ, Horizon.Frequency.residual D n*(W ((n : ℝ)/X) : ℂ)*phase ((n : ℝ)*alpha)‖ ≤
        spectralBudget C X D*K := by
  obtain ⟨C,hC,H⟩ := uniform_damped_bound hGRH
  obtain ⟨K,hK,HK⟩ := compact_weight_transfer
  refine ⟨C,K,hC,hK,?_⟩
  intro D X alpha hX hD hsize
  exact HK (Horizon.Frequency.residual D) X (spectralBudget C X D)
    (spectralBudget_nonneg C X D hC.le hX hD)
    (residual_damp_abs_summable D X (by linarith))
    (fun beta => H D X beta hX hD hsize) alpha

end Horizon.UniformSpectrum
