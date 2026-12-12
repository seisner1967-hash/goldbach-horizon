/- SPDX-License-Identifier: Apache-2.0
T264-B ter: finite geometric sum and arc comparison. Candidate. -/
import HorizonArcGeometry
import HorizonLogArcs

open Finset Complex
open scoped BigOperators Classical
noncomputable section
namespace Horizon.ArcModel
open Horizon.ArcKernel Horizon.ArcGeometry Horizon.Frequency Horizon.Farey
open Horizon.Ramanujan Horizon.DampedModel

theorem weight_norm_le_one (d : ℕ) (hd : 0 < d) : ‖moebiusWeight d‖ ≤ 1 := by
  have hphi : (1:ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hmu := moebius_sq_le_one_real d
  have hmu' : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    rw [← sq_abs] at hmu
    nlinarith [abs_nonneg (ArithmeticFunction.moebius d : ℝ)]
  rw [moebiusWeight,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (by linarith : (0:ℝ)<d.totient)]
  exact (div_le_one (by linarith : (0:ℝ)<d.totient)).mpr (hmu'.trans hphi)

def geomTerm (r alpha : ℝ) (p : ℕ × ℕ) : ℂ :=
  moebiusWeight p.1*(1-(r:ℂ)*phase (alpha+frac p))⁻¹

def offBudget (D q : ℕ) : ℝ :=
  2*(D:ℝ)*(q:ℝ)+(D:ℝ)^2*(1+Real.log ((D:ℝ)^2))

theorem off_model_bound (D : ℕ) (s : ℕ × ℕ) (b r : ℝ)
    (hD : 1 ≤ D) (hs : reducedPair s) (hb : |b| ≤ 1/(2*(D:ℝ)*(s.1:ℝ)))
    (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖∑ p ∈ (fullPairs D).erase s, geomTerm r (b-frac s) p‖ ≤ offBudget D s.1 := by
  have h := off_reciprocal_le D s b hD hs hb
  calc
    _ ≤ ∑ p ∈ (fullPairs D).erase s, ‖geomTerm r (b-frac s) p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ (fullPairs D).erase s, (|centered (b-frac s+frac p)|⁻¹)/2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hne,hmem⟩ := mem_erase.mp hp
      obtain ⟨hp',hpD⟩ := fullPair_reduced hmem
      let t := centered (b-frac s+frac p)
      have hDr : (0:ℝ)<D := by exact_mod_cast hD
      have hsr : (0:ℝ)<s.1 := by exact_mod_cast hs.1
      have hpr : (0:ℝ)<p.1 := by exact_mod_cast hp'.1
      have hpDr : (p.1:ℝ)≤D := by exact_mod_cast hpD
      let k : ℤ := ⌊b-frac s+frac p+1/2⌋
      have hg := shifted_fraction_gap hp' hs hne k
      have hg' : 1/((D:ℝ)*(s.1:ℝ)) ≤ |frac p-frac s-(k:ℝ)| :=
        (one_div_le_one_div_of_le (mul_pos hpr hsr) (mul_le_mul_of_nonneg_right hpDr hsr.le)).trans hg
      have hb' : |b| ≤ (1/((D:ℝ)*(s.1:ℝ)))/2 := by convert hb using 1 <;> ring
      have hgap := gap_stable _ b _ (by positivity) hg' hb'
      have ht : t ≠ 0 := by
        intro he
        have he' : frac p-frac s-(k:ℝ)+b=t := by dsimp [t,centered,k]; ring
        rw [he',he,abs_zero] at hgap
        have hh : 0 < (1/((D:ℝ)*(s.1:ℝ)))/2 := by positivity
        linarith
      have hc := centered_bounds (b-frac s+frac p)
      have ht' : |t| ≤ 1/2 := abs_le.mpr ⟨hc.1,hc.2.le⟩
      have hk := damped_inverse_le r t hr hr1 ht ht'
      unfold geomTerm
      rw [norm_mul, ← phase_centered (b-frac s+frac p)]
      calc
        _ ≤ 1*‖(1-(r:ℂ)*phase t)⁻¹‖ := mul_le_mul_of_nonneg_right (weight_norm_le_one p.1 hp'.1) (norm_nonneg _)
        _ ≤ _ := by simpa only [one_mul] using hk
    _ = (∑ p ∈ (fullPairs D).erase s, |centered (b-frac s+frac p)|⁻¹)/2 := by rw [sum_div]
    _ ≤ _ := by unfold offBudget; linarith

/-- Isolating the single discrete resonant term. No hidden analytic hypothesis:
`hz` and `he` are explicit elementary conditions on the local exponential. -/
theorem model_arc_compare (D : ℕ) (s : ℕ × ℕ) (b r : ℝ) (z : ℂ)
    (hD : 1 ≤ D) (hs : reducedPair s) (hb : |b| ≤ 1/(2*(D:ℝ)*(s.1:ℝ)))
    (hr : 0 ≤ r) (hr1 : r < 1) (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1)
    (he : (r:ℂ)*phase b = Complex.exp (-z)) :
    ‖(∑' n : ℕ, fullModel D n*(r:ℂ)^n*phase ((n:ℝ)*(b-frac s))) -
      (if s ∈ fullPairs D then moebiusWeight s.1*z⁻¹ else 0)‖ ≤ offBudget D s.1+3 := by
  have hr' : |r| < 1 := by rwa [abs_of_nonneg hr]
  rw [fullModel_damped_tsum D r (b-frac s) hr']
  change ‖(∑ p ∈ fullPairs D, geomTerm r (b-frac s) p) -
      (if s ∈ fullPairs D then moebiusWeight s.1*z⁻¹ else 0)‖ ≤ _
  have hoff := off_model_bound D s b r hD hs hb hr hr1.le
  by_cases hmem : s ∈ fullPairs D
  · rw [if_pos hmem, ← Finset.add_sum_erase _ _ hmem]
    have hsval : geomTerm r (b-frac s) s = moebiusWeight s.1*(1-Complex.exp (-z))⁻¹ := by
      unfold geomTerm
      rw [show b-frac s+frac s=b by ring,he]
    rw [hsval, show moebiusWeight s.1*(1-Complex.exp (-z))⁻¹ +
      (∑ p ∈ (fullPairs D).erase s, geomTerm r (b-frac s) p) - moebiusWeight s.1*z⁻¹ =
      (∑ p ∈ (fullPairs D).erase s, geomTerm r (b-frac s) p) +
        moebiusWeight s.1*((1-Complex.exp (-z))⁻¹-z⁻¹) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    have hh : ‖moebiusWeight s.1‖*‖(1-Complex.exp (-z))⁻¹-z⁻¹‖ ≤ 3 := by
      calc
        _ ≤ 1*‖(1-Complex.exp (-z))⁻¹-z⁻¹‖ := mul_le_mul_of_nonneg_right (weight_norm_le_one s.1 hs.1) (norm_nonneg _)
        _ ≤ _ := by simpa only [one_mul] using resonant_inverse_error z hz0 hz
    linarith
  · rw [if_neg hmem,sub_zero, ← Finset.erase_eq_of_notMem hmem]
    linarith

end Horizon.ArcModel
