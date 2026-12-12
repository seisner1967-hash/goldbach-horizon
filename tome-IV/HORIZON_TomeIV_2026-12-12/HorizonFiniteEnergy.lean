/- SPDX-License-Identifier: Apache-2.0
T264-D1. Finite Fourier energy, candidate (not compiled here).
Uses the audited positive-phase convention of Horizon.Fourier. -/
import HorizonCompleteMain
import HorizonWeightLocal

open Finset Complex
open scoped BigOperators Classical ComplexConjugate
noncomputable section
namespace Horizon.FiniteEnergy
open Horizon.Fourier

def spectrum (P : ℕ) (A : Finset ℕ) (f : ℕ → ℂ) (v : ℕ) : ℂ :=
  ∑ i ∈ A, f i * wave P i v

def pairCoeff (A B : Finset ℕ) (f g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ A, ∑ j ∈ B, if i+j=n then f i*g j else 0

def pairCount (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ S, if i+j=n then 1 else 0

/-- Ordinary (not cyclic) additive energy, when all sums lie below P. -/
def additiveEnergy (P : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ n ∈ range P, (pairCount S n : ℝ)^2

theorem wave_add_index (P i j v : ℕ) (hP : 0 < P) :
    wave P (i+j) v = wave P i v * wave P j v := by
  letI : NeZero P := ⟨hP.ne'⟩
  simp only [wave_std, Nat.cast_add, add_mul, AddChar.map_add_eq_mul]

theorem pair_spectrum (P : ℕ) (A B : Finset ℕ) (f g : ℕ → ℂ)
    (hP : 0 < P) (hspan : ∀ i ∈ A, ∀ j ∈ B, i+j < P) (v : ℕ) :
    spectrum P (range P) (pairCoeff A B f g) v =
      spectrum P A f v * spectrum P B g v := by
  unfold spectrum pairCoeff
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_eq_single_of_mem (i+j) (mem_range.mpr (hspan i hi j hj))]
  · rw [if_pos rfl, wave_add_index P i j v hP]
    ring
  · intro n hn hne
    rw [if_neg hne.symm, zero_mul]

/-- Unnormalized pairing, with no wrap-around. -/
theorem spectrum_pairing (P : ℕ) (hP : 0 < P) (A S : Finset ℕ)
    (hA : A ⊆ range P) (hS : S ⊆ range P) (f : ℕ → ℂ) :
    (∑ v ∈ range P, spectrum P A f v *
      conj (spectrum P S (fun _ => 1) v)) =
      (P : ℂ) * ∑ n ∈ A.filter (fun n => n ∈ S), f n := by
  have he (v : ℕ) : spectrum P A f v * conj (spectrum P S (fun _ => 1) v) =
      ∑ i ∈ A, ∑ j ∈ S, f i * (wave P i v * conj (wave P j v)) := by
    unfold spectrum
    simp only [one_mul, map_sum, sum_mul_sum]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    ring
  simp only [he]
  rw [sum_comm, mul_sum, sum_filter]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  calc
    (∑ j ∈ S, ∑ v ∈ range P, f i * (wave P i v * conj (wave P j v))) =
        ∑ j ∈ S, f i * (if i=j then (P : ℂ) else 0) := by
      apply sum_congr rfl
      intro j hj
      rw [← mul_sum, wave_orthogonal hP (mem_range.mp (hA hi)) (mem_range.mp (hS hj))]
    _ = (if i ∈ S then (P : ℂ) * f i else 0) := by
      by_cases hmem : i ∈ S
      · rw [if_pos hmem, sum_eq_single_of_mem i hmem]
        · simp <;> ring
        · intro j hj hne
          rw [if_neg hne.symm, mul_zero]
      · rw [if_neg hmem]
        apply sum_eq_zero
        intro j hj
        have hne : i ≠ j := fun he => hmem (he.symm ▸ hj)
        rw [if_neg hne, mul_zero]

theorem pairCount_cast (S : Finset ℕ) (n : ℕ) :
    pairCoeff S S (fun _ => 1) (fun _ => 1) n = (pairCount S n : ℂ) := by
  unfold pairCoeff pairCount
  push_cast
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  split_ifs <;> simp

theorem fourth_moment (P : ℕ) (S : Finset ℕ) (hP : 0 < P)
    (hspan : ∀ i ∈ S, ∀ j ∈ S, i+j < P) :
    (∑ v ∈ range P, ‖spectrum P S (fun _ => 1) v‖^4) =
      (P : ℝ) * additiveEnergy P S := by
  have hp := finite_parseval hP (range P) Subset.rfl
    (pairCoeff S S (fun _ => 1) (fun _ => 1))
  change (∑ v ∈ range P, ‖spectrum P (range P)
    (pairCoeff S S (fun _ => 1) (fun _ => 1)) v‖^2) = _ at hp
  simp_rw [pair_spectrum P S S _ _ hP hspan, norm_mul, pairCount_cast,
    Complex.norm_natCast] at hp
  unfold additiveEnergy
  calc
    _ = ∑ v ∈ range P, (‖spectrum P S (fun _ => 1) v‖ *
          ‖spectrum P S (fun _ => 1) v‖)^2 := by
      apply sum_congr rfl
      intro v hv
      ring
    _ = _ := hp

/-- Two Cauchy--Schwarz inequalities, avoiding fractional Lp powers. -/
theorem double_cauchy (A : Finset ℕ) (p q : ℕ → ℝ)
    (hp : ∀ i ∈ A, 0 ≤ p i) (hq : ∀ i ∈ A, 0 ≤ q i) :
    (∑ i ∈ A, p i*q i)^4 ≤
      (∑ i ∈ A, p i)^2 * (∑ i ∈ A, (p i)^2) * (∑ i ∈ A, (q i)^4) := by
  have h1 := sum_mul_sq_le_sq_mul_sq A (fun i => Real.sqrt (p i))
    (fun i => Real.sqrt (p i)*q i)
  have he1 : (∑ i ∈ A, Real.sqrt (p i)*(Real.sqrt (p i)*q i)) =
      ∑ i ∈ A, p i*q i := by
    apply sum_congr rfl
    intro i hi
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hp i hi)]
  have he2 : (∑ i ∈ A, (Real.sqrt (p i))^2) = ∑ i ∈ A, p i :=
    sum_congr rfl (fun i hi => Real.sq_sqrt (hp i hi))
  have he3 : (∑ i ∈ A, (Real.sqrt (p i)*q i)^2) = ∑ i ∈ A, p i*(q i)^2 := by
    apply sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hp i hi)]
  rw [he1, he2, he3] at h1
  have h2 := sum_mul_sq_le_sq_mul_sq A p (fun i => (q i)^2)
  have he4 : (∑ i ∈ A, ((q i)^2)^2) = ∑ i ∈ A, (q i)^4 := by
    apply sum_congr rfl
    intro i hi
    ring
  rw [he4] at h2
  have h3 := pow_le_pow_left₀ (sq_nonneg (∑ i ∈ A, p i*q i)) h1 2
  calc
    _ = ((∑ i ∈ A, p i*q i)^2)^2 := by ring
    _ ≤ ((∑ i ∈ A, p i)*(∑ i ∈ A, p i*(q i)^2))^2 := h3
    _ = (∑ i ∈ A, p i)^2*(∑ i ∈ A, p i*(q i)^2)^2 := by ring
    _ ≤ (∑ i ∈ A, p i)^2*((∑ i ∈ A, (p i)^2)*(∑ i ∈ A, (q i)^4)) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

end Horizon.FiniteEnergy
