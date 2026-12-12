/- SPDX-License-Identifier: Apache-2.0
HORIZON T264-B bis. Generic finite spacing estimate, no sorting.
Candidate, not compiled in the author environment. -/
import HorizonQuarterArithmetic
import HorizonLogArcs

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Farey

def distBin (Q : ℕ) (t : ℝ) : ℕ := ⌊(Q : ℝ)*t⌋₊

theorem distBin_injOn {ι : Type*} (S : Finset ι) (Q : ℕ) (rho : ι → ℝ)
    (hQ : 0 < Q) (hpos : ∀ i ∈ S, 0 ≤ rho i)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ (Q : ℝ)*|rho i-rho j|) :
    Set.InjOn (fun i => distBin Q (rho i)) (S : Set ι) := by
  intro i hi j hj he
  change distBin Q (rho i) = distBin Q (rho j) at he
  change i ∈ S at hi
  change j ∈ S at hj
  by_contra hne
  have hi0 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg Q) (hpos i hi))
  have hj0 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg Q) (hpos j hj))
  have hi1 := Nat.lt_floor_add_one ((Q : ℝ)*rho i)
  have hj1 := Nat.lt_floor_add_one ((Q : ℝ)*rho j)
  change (distBin Q (rho i) : ℝ) ≤ (Q : ℝ)*rho i at hi0
  change (distBin Q (rho j) : ℝ) ≤ (Q : ℝ)*rho j at hj0
  change (Q : ℝ)*rho i < (distBin Q (rho i) : ℝ)+1 at hi1
  change (Q : ℝ)*rho j < (distBin Q (rho j) : ℝ)+1 at hj1
  rw [he] at hi0 hi1
  have hlt : |(Q : ℝ)*rho i-(Q : ℝ)*rho j| < 1 := abs_lt.mpr (by constructor <;> linarith)
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg Q)] at hlt
  exact (not_lt_of_ge (hsep i hi j hj hne)) hlt

theorem reciprocal_bin_le (Q : ℕ) (t U : ℝ) (ht : 0 < t) (hU : t⁻¹ ≤ U) :
    t⁻¹ ≤ if distBin Q t = 0 then U else (Q : ℝ)/(distBin Q t : ℝ) := by
  split_ifs with hz
  · exact hU
  · have hj : (0 : ℝ) < distBin Q t := by exact_mod_cast Nat.pos_of_ne_zero hz
    have h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg Q) ht.le)
    change (distBin Q t : ℝ) ≤ (Q : ℝ)*t at h
    rw [inv_eq_one_div, div_le_div_iff₀ ht hj, one_mul]
    simpa [mul_comm] using h

theorem harmonic_bin_sum (M Q : ℕ) (U : ℝ) :
    (∑ j ∈ range (M+1), if j=0 then U else (Q : ℝ)/(j : ℝ)) =
      U+(Q : ℝ)*(∑ j ∈ Icc 1 M, 1/(j : ℝ)) := by
  have hset : range (M+1) = insert 0 (Icc 1 M) := by
    ext j
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [hset, sum_insert (by simp : 0 ∉ Icc 1 M)]
  simp only [if_pos rfl, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj0 : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
  simp [hj0, div_eq_mul_inv]

/-- One side of the circle, with no rank or sorting operation. -/
theorem oneSide_reciprocal_le {ι : Type*} (S : Finset ι) (Q M : ℕ)
    (rho : ι → ℝ) (U : ℝ) (hQ : 0 < Q) (hM : 1 ≤ M) (hU : 0 ≤ U)
    (hpos : ∀ i ∈ S, 0 < rho i) (hmin : ∀ i ∈ S, (rho i)⁻¹ ≤ U)
    (hmax : ∀ i ∈ S, (Q : ℝ)*rho i < (M : ℝ)+1)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ (Q : ℝ)*|rho i-rho j|) :
    (∑ i ∈ S, (rho i)⁻¹) ≤ U+(Q : ℝ)*(1+Real.log (M : ℝ)) := by
  let e := fun i => distBin Q (rho i)
  have hi : Set.InjOn e (S : Set ι) :=
    distBin_injOn S Q rho hQ (fun i hi => (hpos i hi).le) hsep
  have hs : S.image e ⊆ range (M+1) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    apply mem_range.mpr
    change ⌊(Q : ℝ)*rho i⌋₊ < M+1
    apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg Q) (hpos i hi).le)).mpr
    simpa only [Nat.cast_add, Nat.cast_one] using hmax i hi
  have hb := Finset.sum_le_sum_of_injOn (f := fun i => (rho i)⁻¹)
    (g := fun j : ℕ => if j=0 then U else (Q : ℝ)/(j : ℝ)) e hi hs
    (fun i hi => reciprocal_bin_le Q (rho i) U (hpos i hi) (hmin i hi))
    (fun j _ _ => by split_ifs <;> positivity)
  rw [harmonic_bin_sum M Q U] at hb
  have hh : (∑ j ∈ Icc 1 M, 1/(j : ℝ)) ≤ 1+Real.log (M : ℝ) := by
    have h := harmonic_le_one_add_log M
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa only [one_div] using h
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg Q)))

/-- Two sides of the circle, including the point at distance 1/2 on either side. -/
theorem twoSides_reciprocal_le {ι : Type*} (S : Finset ι) (side : ι → Bool)
    (Q M : ℕ) (rho : ι → ℝ) (U : ℝ) (hQ : 0 < Q) (hM : 1 ≤ M) (hU : 0 ≤ U)
    (hpos : ∀ i ∈ S, 0 < rho i) (hmin : ∀ i ∈ S, (rho i)⁻¹ ≤ U)
    (hmax : ∀ i ∈ S, (Q : ℝ)*rho i < (M : ℝ)+1)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → side i = side j →
      1 ≤ (Q : ℝ)*|rho i-rho j|) :
    (∑ i ∈ S, (rho i)⁻¹) ≤ 2*(U+(Q : ℝ)*(1+Real.log (M : ℝ))) := by
  let P := S.filter (fun i => side i = true)
  let N := S.filter (fun i => side i = false)
  have hsubP : P ⊆ S := filter_subset _ _
  have hsubN : N ⊆ S := filter_subset _ _
  have hp := oneSide_reciprocal_le P Q M rho U hQ hM hU
    (fun i hi => hpos i (hsubP hi)) (fun i hi => hmin i (hsubP hi))
    (fun i hi => hmax i (hsubP hi)) (fun i hi j hj hne =>
      hsep i (hsubP hi) j (hsubP hj) hne ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  have hn := oneSide_reciprocal_le N Q M rho U hQ hM hU
    (fun i hi => hpos i (hsubN hi)) (fun i hi => hmin i (hsubN hi))
    (fun i hi => hmax i (hsubN hi)) (fun i hi j hj hne =>
      hsep i (hsubN hi) j (hsubN hj) hne ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  have he : (∑ i ∈ P, (rho i)⁻¹)+(∑ i ∈ N, (rho i)⁻¹) = ∑ i ∈ S, (rho i)⁻¹ := by
    dsimp [P,N]
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    cases h : side i <;> simp [h]
  linarith

/-- Rational separation from a nonzero integral cross-product. -/
theorem cross_gap (a b : ℤ) (d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (hne : a*(e : ℤ) ≠ b*(d : ℤ)) :
    1/((d : ℝ)*(e : ℝ)) ≤ |(a : ℝ)/(d : ℝ)-(b : ℝ)/(e : ℝ)| := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hZ : (1 : ℤ) ≤ |a*(e : ℤ)-b*(d : ℤ)| := by
    by_cases h : 0 ≤ a*(e : ℤ)-b*(d : ℤ)
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos (le_of_not_ge h)]; omega
  have hR : (1 : ℝ) ≤ |(a : ℝ)*(e : ℝ)-(b : ℝ)*(d : ℝ)| := by exact_mod_cast hZ
  rw [show (a : ℝ)/(d : ℝ)-(b : ℝ)/(e : ℝ) =
    ((a : ℝ)*(e : ℝ)-(b : ℝ)*(d : ℝ))/((d : ℝ)*(e : ℝ)) by
      field_simp <;> ring]
  rw [abs_div, abs_of_pos (mul_pos hdR heR)]
  exact div_le_div_of_nonneg_right hR (mul_pos hdR heR).le

theorem gap_stable (t b s : ℝ) (hs : 0 ≤ s) (ht : s ≤ |t|) (hb : |b| ≤ s/2) :
    s/2 ≤ |t+b| := by
  have h := abs_add_le (t+b) (-b)
  rw [show t+b+(-b)=t by ring, abs_neg] at h
  linarith

/-- Damping cannot shrink the chord by more than a factor two.
This avoids a complex norm-square expansion in the kernel estimate. -/
theorem damped_chord_le (r : ℝ) (z : ℂ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hz : ‖z‖=1) : ‖1-z‖ ≤ 2*‖1-(r : ℂ)*z‖ := by
  have hrz : ‖(r : ℂ)*z‖=r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, hz, mul_one]
  have hrev := norm_sub_norm_le (1 : ℂ) ((r : ℂ)*z)
  rw [norm_one, hrz] at hrev
  have hdiff : ‖(r : ℂ)*z-z‖=1-r := by
    rw [show (r : ℂ)*z-z=((r-1 : ℝ) : ℂ)*z by push_cast; ring]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hr1), hz, mul_one]
    ring
  have h := norm_add_le (1-(r : ℂ)*z) ((r : ℂ)*z-z)
  rw [show 1-(r : ℂ)*z+((r : ℂ)*z-z)=1-z by ring, hdiff] at h
  linarith

end Horizon.Farey
