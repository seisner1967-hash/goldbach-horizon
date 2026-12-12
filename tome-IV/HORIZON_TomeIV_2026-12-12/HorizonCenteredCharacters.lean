/- SPDX-License-Identifier: Apache-2.0
T264-C2b: weighted finite orthogonality and monotone Abel.
Candidate. No analytic hypothesis in these finite lemmas. -/
import HorizonProgressionSmooth
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

open Finset Complex
open scoped BigOperators Classical
noncomputable section
namespace Horizon.CenteredCharacters
open Horizon.ProgressionSmooth Horizon.Frequency

def finiteTwist {q : ℕ} (S : Finset ℕ) (w : ℕ → ℝ) (chi : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ S, chi (n : ZMod q)*(w n : ℂ)

def reducedWeight (S : Finset ℕ) (q : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ n ∈ S.filter (fun n => n.Coprime q), w n

theorem finiteTwist_one (q : ℕ) [NeZero q] (S : Finset ℕ) (w : ℕ → ℝ) :
    finiteTwist S w (1 : DirichletCharacter ℂ q) = (reducedWeight S q w : ℂ) := by
  unfold finiteTwist reducedWeight
  rw [Complex.ofReal_sum, Finset.sum_filter]
  apply sum_congr rfl
  intro n hn
  by_cases h : n.Coprime q
  · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).2 h), one_mul, if_pos h]
  · rw [MulChar.map_nonunit (1 : DirichletCharacter ℂ q) (fun hu => h ((ZMod.isUnit_iff_coprime n q).1 hu)), zero_mul, if_neg h]

theorem weighted_class_expansion (q b : ℕ) [NeZero q] (hb : b.Coprime q)
    (S : Finset ℕ) (w : ℕ → ℝ) :
    (q.totient : ℂ)*(weightedClass S q (b % q) w : ℂ) =
      ∑ chi : DirichletCharacter ℂ q, chi ((b : ZMod q)⁻¹)*finiteTwist S w chi := by
  have hu := (ZMod.isUnit_iff_coprime b q).2 hb
  unfold weightedClass finiteTwist
  rw [Complex.ofReal_sum, Finset.sum_filter, Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [← Finset.sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
  by_cases h : n % q = b % q
  · have he : (b : ZMod q) = (n : ZMod q) := by simpa only [ZMod.natCast_eq_natCast_iff'] using h.symm
    rw [if_pos h, if_pos he]
  · have he : (b : ZMod q) ≠ (n : ZMod q) := fun h' => h (by simpa only [ZMod.natCast_eq_natCast_iff'] using h'.symm)
    rw [if_neg h, if_neg he, mul_zero, zero_mul]

/-- Center at the exact reduced mean, so no principal-character estimate is needed. -/
theorem centered_weighted_class_le (q b : ℕ) [NeZero q] (hb : b.Coprime q)
    (S : Finset ℕ) (w : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ chi : DirichletCharacter ℂ q, chi ≠ 1 → ‖finiteTwist S w chi‖ ≤ B) :
    |weightedClass S q (b % q) w - reducedWeight S q w/(q.totient : ℝ)| ≤ B := by
  let V := reducedWeight S q w
  let A := weightedClass S q (b % q) w
  let t := (b : ZMod q)⁻¹
  have hu := (ZMod.isUnit_iff_coprime b q).2 hb
  have ht : IsUnit t := isUnit_of_dvd_one ⟨(b : ZMod q), (ZMod.inv_mul_of_unit _ hu).symm⟩
  have hphi : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  let M (chi : DirichletCharacter ℂ q) : ℂ := if chi = 1 then (V : ℂ) else 0
  have hmain : (∑ chi : DirichletCharacter ℂ q, chi t*M chi) = (V : ℂ) := by
    simp [M, mul_ite, MulChar.one_apply ht]
  have hex : (q.totient : ℂ)*(A : ℂ) - (V : ℂ) =
      ∑ chi : DirichletCharacter ℂ q, chi t*(finiteTwist S w chi-M chi) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, hmain]
    change (q.totient : ℂ)*(weightedClass S q (b % q) w : ℂ) - (V : ℂ) = _
    rw [weighted_class_expansion q b hb S w]
  have hs : ‖(q.totient : ℂ)*(A : ℂ) - (V : ℂ)‖ ≤ (q.totient : ℝ)*B := by
    rw [hex]
    calc
      _ ≤ ∑ _chi : DirichletCharacter ℂ q, B := by
        apply norm_sum_le_of_le
        intro chi hchi
        rw [norm_mul]
        apply (mul_le_of_le_one_left (norm_nonneg _) (chi.norm_le_one t)).trans
        by_cases hc : chi = 1
        · subst chi
          rw [finiteTwist_one]
          simpa [M,V] using hB
        · simpa [M,hc] using h chi hc
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, hcard]
  have he : (q.totient : ℂ)*(A : ℂ) - (V : ℂ) = ((q.totient : ℝ)*A-V : ℝ) := by push_cast; ring
  rw [he, Complex.norm_real, Real.norm_eq_abs] at hs
  have hfactor : (q.totient : ℝ)*A-V = (q.totient : ℝ)*(A-V/(q.totient : ℝ)) := by field_simp
  rw [hfactor, abs_mul, abs_of_pos hphi] at hs
  exact le_of_mul_le_mul_left hs hphi

/-- Exact total variation for a sequence of weights. -/
theorem adjacent_diff_sum (w : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range n, (w j-w (j+1))) = w 0-w n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

/-- Abel with a nonnegative decreasing multiplier. The constant is w(0),
not n times a pointwise Lipschitz estimate. -/
theorem abel_monotone_le (z : ℕ → ℂ) (w : ℕ → ℝ) (n : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (hw : 0 ≤ w n) (hd : ∀ j < n, w (j+1) ≤ w j)
    (hp : ∀ j ≤ n, ‖partialSum z j‖ ≤ B) :
    ‖∑ j ∈ range n, z j*(w j : ℂ)‖ ≤ B*w 0 := by
  rw [abel_finite z (fun j => (w j : ℂ)) n]
  have he : ‖partialSum z n*(w n : ℂ)‖ ≤ B*w n := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right (hp n le_rfl) hw
  have hv : ‖∑ j ∈ range n, partialSum z (j+1)*((w j : ℂ)-(w (j+1) : ℂ))‖ ≤
      B*(w 0-w n) := by
    calc
      _ ≤ ∑ j ∈ range n, ‖partialSum z (j+1)*((w j : ℂ)-(w (j+1) : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ range n, B*(w j-w (j+1)) := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        have hpos := sub_nonneg.mpr (hd j hj')
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
        exact mul_le_mul_of_nonneg_right (hp (j+1) (by omega)) hpos
      _ = _ := by rw [← mul_sum, adjacent_diff_sum]
  exact (norm_add_le _ _).trans ((add_le_add he hv).trans_eq (by ring))

end Horizon.CenteredCharacters
