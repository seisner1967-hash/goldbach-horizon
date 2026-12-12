/- SPDX-License-Identifier: Apache-2.0
T263-F1: finite summation by parts and quadratic assembly.
Candidate: not compiled in the authoring environment. -/
import HorizonDivisorGrowth
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Frequency

/-- Unnormalised squared L2 energy on a finite set of starts. -/
def energy {ι : Type*} (S : Finset ι) (u : ι → ℂ) : ℝ :=
  ∑ x ∈ S, ‖u x‖^2

def partialSum (z : ℕ → ℂ) (n : ℕ) : ℂ := ∑ j ∈ range n, z j

/-- Abel's identity with the endpoint weight at n, valid also at n = 0. -/
theorem abel_finite (z w : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ range n, z j*w j) = partialSum z n*w n +
      ∑ j ∈ range n, partialSum z (j+1)*(w j-w (j+1)) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    simp only [sum_range_succ]
    rw [ih, show partialSum z (n+1) = partialSum z n + z n by simp [partialSum, sum_range_succ]]
    ring

theorem energy_nonneg {ι : Type*} (S : Finset ι) (u : ι → ℂ) :
    0 ≤ energy S u := by
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem energy_add_le {ι : Type*} (S : Finset ι) (u v : ι → ℂ) :
    energy S (fun x => u x+v x) ≤ 2*energy S u+2*energy S v := by
  unfold energy
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u x) (v x)) 2
  exact h.trans (by nlinarith [sq_nonneg (‖u x‖-‖v x‖)])

theorem energy_mul_const_le {ι : Type*} (S : Finset ι) (u : ι → ℂ)
    (c : ℂ) (b : ℝ) (hb : ‖c‖ ≤ b) :
    energy S (fun x => u x*c) ≤ b^2*energy S u := by
  unfold energy
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro x _
  rw [norm_mul, mul_pow, mul_comm (b^2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _)

/-- Elementary L2 aggregation, valid for arbitrary finite index sets. -/
theorem energy_sum_le {ι κ : Type*} (S : Finset ι) (B : Finset κ)
    (u : κ → ι → ℂ) :
    energy S (fun x => ∑ b ∈ B, u b x) ≤
      (B.card : ℝ)*∑ b ∈ B, energy S (u b) := by
  unfold energy
  calc
    _ ≤ ∑ x ∈ S, (B.card : ℝ)*∑ b ∈ B, ‖u b x‖^2 := by
      apply sum_le_sum
      intro x _
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le B (fun b => u b x)) 2
      apply h.trans
      simpa using (sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) (fun b => ‖u b x‖))
    _ = _ := by rw [← Finset.mul_sum, sum_comm]

/-- A bounded number of blocks with uniform energy U. -/
theorem energy_sum_uniform {ι κ : Type*} (S : Finset ι) (B : Finset κ)
    (u : κ → ι → ℂ) (U : ℝ)
    (hU : ∀ b ∈ B, energy S (u b) ≤ U) :
    energy S (fun x => ∑ b ∈ B, u b x) ≤ (B.card : ℝ)^2*U := by
  calc
    _ ≤ (B.card : ℝ)*∑ b ∈ B, energy S (u b) := energy_sum_le S B u
    _ ≤ (B.card : ℝ)*∑ _b ∈ B, U :=
      mul_le_mul_of_nonneg_left (sum_le_sum hU) (by positivity)
    _ = _ := by simp [pow_two, mul_assoc]

/-- Finite Abel bound, with no square root or real power conversions.
The endpoint term and the successive differences are treated separately. -/
theorem abel_energy_le {ι : Type*} (S : Finset ι) (z : ι → ℕ → ℂ)
    (w : ℕ → ℂ) (n : ℕ) (U δ : ℝ) (hU : 0 ≤ U)
    (hend : ‖w n‖ ≤ 1)
    (hdiff : ∀ j < n, ‖w j-w (j+1)‖ ≤ δ)
    (hp : ∀ j ≤ n, energy S (fun x => partialSum (z x) j) ≤ U) :
    energy S (fun x => ∑ j ∈ range n, z x j*w j) ≤
      2*(1+(n : ℝ)^2*δ^2)*U := by
  let E : ι → ℂ := fun x => partialSum (z x) n*w n
  let V : ℕ → ι → ℂ := fun j x => partialSum (z x) (j+1)*(w j-w (j+1))
  have he : energy S E ≤ U := by
    have h := energy_mul_const_le S (fun x => partialSum (z x) n) (w n) 1 hend
    exact (show energy S E ≤ energy S (fun x => partialSum (z x) n) by simpa [E] using h).trans (hp n le_rfl)
  have hv (j : ℕ) (hj : j ∈ range n) : energy S (V j) ≤ δ^2*U := by
    have hj' := mem_range.mp hj
    exact (energy_mul_const_le S (fun x => partialSum (z x) (j+1)) _ δ (hdiff j hj')).trans
      (mul_le_mul_of_nonneg_left (hp (j+1) (by omega)) (sq_nonneg _))
  have hsum : energy S (fun x => ∑ j ∈ range n, V j x) ≤ (n : ℝ)^2*(δ^2*U) := by
    simpa only [card_range] using energy_sum_uniform S (range n) V (δ^2*U) hv
  have hid : (fun x => ∑ j ∈ range n, z x j*w j) =
      fun x => E x + ∑ j ∈ range n, V j x := by
    funext x
    exact abel_finite (z x) w n
  rw [hid]
  calc
    _ ≤ 2*energy S E+2*energy S (fun x => ∑ j ∈ range n, V j x) := energy_add_le S _ _
    _ ≤ 2*U+2*((n : ℝ)^2*(δ^2*U)) :=
      add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
        (mul_le_mul_of_nonneg_left hsum (by norm_num))
    _ = _ := by ring

/-- Absorb the block length in the small phase increment. -/
theorem abel_short_block {ι : Type*} (S : Finset ι) (z : ι → ℕ → ℂ)
    (w : ℕ → ℂ) (n R : ℕ) (U c : ℝ) (hU : 0 ≤ U) (hc : 0 ≤ c)
    (hR : 0 < R) (hn : n ≤ R) (hend : ‖w n‖ ≤ 1)
    (hdiff : ∀ j < n, ‖w j-w (j+1)‖ ≤ c/(R : ℝ))
    (hp : ∀ j ≤ n, energy S (fun x => partialSum (z x) j) ≤ U) :
    energy S (fun x => ∑ j ∈ range n, z x j*w j) ≤ 2*(1+c^2)*U := by
  have hRp : 0 < (R : ℝ) := by exact_mod_cast hR
  have hnR : (n : ℝ) ≤ R := by exact_mod_cast hn
  have hmul : (n : ℝ)*(c/(R : ℝ)) ≤ c := by
    calc
      _ ≤ (R : ℝ)*(c/(R : ℝ)) := mul_le_mul_of_nonneg_right hnR (div_nonneg hc hRp.le)
      _ = c := by field_simp
  have hsq := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) (div_nonneg hc hRp.le)) hmul 2
  rw [mul_pow] at hsq
  exact (abel_energy_le S z w n U (c/(R : ℝ)) hU hend hdiff hp).trans
    (mul_le_mul_of_nonneg_right (show 2*(1+(n : ℝ)^2*(c/(R : ℝ))^2) ≤ 2*(1+c^2) by linarith) hU)

end Horizon.Frequency
