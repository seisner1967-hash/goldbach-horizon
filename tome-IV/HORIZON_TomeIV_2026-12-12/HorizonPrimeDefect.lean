/- SPDX-License-Identifier: Apache-2.0
T263-E bis: elementary prime-power defect. Candidate; not compiled here. -/
import HorizonDyadicCover

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Ramanujan

/-- A finite rectangle covering all proper prime powers up to Y. -/
def powerRectangle (Y : ℕ) : Finset ℕ :=
  ((Icc 1 (Nat.sqrt Y)) ×ˢ (Icc 1 (Nat.log 2 Y))).image
    (fun z : ℕ × ℕ => z.1 ^ z.2)

theorem primeDefect_support (Y n : ℕ) (hn : n ≤ Y) (h : primeDefect n ≠ 0) :
    n ∈ powerRectangle Y := by
  have hnp : ¬ n.Prime := by
    intro hp
    apply h
    simp [primeDefect, mangoldtC, Horizon.TwoChannels.theta, hp,
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hpow : IsPrimePow n := by
    by_contra hno
    apply h
    simp [primeDefect, mangoldtC, Horizon.TwoChannels.theta, hnp,
      ArithmeticFunction.vonMangoldt_apply, hno]
  obtain ⟨p,k,hp,hk,hpk⟩ := (isPrimePow_nat_iff n).mp hpow
  have hk2 : 2 ≤ k := by
    by_contra hh
    have he : k = 1 := by omega
    subst k
    simp only [pow_one] at hpk
    exact hnp (hpk ▸ hp)
  have hpkY : p^k ≤ Y := by rw [hpk]; exact hn
  have hp2 : 2 ≤ p := hp.two_le
  have hps : p ≤ Nat.sqrt Y := by
    apply Nat.le_sqrt'.2
    exact (Nat.pow_le_pow_right hp.pos hk2).trans hpkY
  have hkl : k ≤ Nat.log 2 Y :=
    Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ))
      ((Nat.pow_le_pow_left hp2 k).trans hpkY)
  unfold powerRectangle
  apply mem_image.mpr
  refine ⟨(p,k), ?_, hpk⟩
  simp only [mem_product, mem_Icc]
  exact ⟨⟨by omega,hps⟩,⟨by omega,hkl⟩⟩

theorem powerRectangle_card (Y : ℕ) :
    (powerRectangle Y).card ≤ Nat.sqrt Y * Nat.log 2 Y := by
  unfold powerRectangle
  calc
    _ ≤ ((Icc 1 (Nat.sqrt Y)) ×ˢ (Icc 1 (Nat.log 2 Y))).card := card_image_le
    _ = _ := by simp [Nat.card_Icc]

theorem primeDefect_norm_le (Y n : ℕ) (hY : 1 ≤ Y) (hn : n ≤ Y) :
    ‖primeDefect n‖ ≤ Real.log (Y : ℝ) := by
  have hlog : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY)
  by_cases hp : n.Prime
  · simpa [primeDefect, mangoldtC, Horizon.TwoChannels.theta, hp,
      ArithmeticFunction.vonMangoldt_apply_prime hp] using hlog
  · by_cases hn0 : n = 0
    · subst n
      simpa [primeDefect, mangoldtC, Horizon.TwoChannels.theta] using hlog
    · have hnn : 0 < n := Nat.pos_of_ne_zero hn0
      have hvm : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      rw [primeDefect, Horizon.TwoChannels.theta, if_neg hp, Complex.ofReal_zero,
        sub_zero, mangoldtC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hvm]
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hnn) (by exact_mod_cast hn))

/-- Exact integer counting bound for the energy appearing in T263-E. -/
theorem defectEnergy_integer_le (X : ℕ) (hX : 1 ≤ X) :
    defectEnergy X ≤ (Nat.sqrt (3*X) : ℝ) * (Nat.log 2 (3*X) : ℝ) *
      Real.log ((3*X : ℕ) : ℝ)^2 := by
  let Y := 3*X
  let S := (range (Y+1)).filter (fun n => primeDefect n ≠ 0)
  have hY : 1 ≤ Y := by dsimp [Y]; omega
  have hs : S ⊆ powerRectangle Y := by
    intro n hn
    have hh := mem_filter.mp hn
    exact primeDefect_support Y n (by have := mem_range.mp hh.1; omega) hh.2
  have he : defectEnergy X = ∑ n ∈ S, ‖primeDefect n‖^2 := by
    unfold defectEnergy
    dsimp only [S,Y]
    rw [sum_filter]
    apply sum_congr rfl
    intro n hn
    by_cases h : primeDefect n = 0 <;> simp [h]
  rw [he]
  calc
    _ ≤ ∑ _n ∈ S, Real.log (Y : ℝ)^2 := by
      apply sum_le_sum
      intro n hn
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      exact primeDefect_norm_le Y n hY (by have := mem_range.mp (mem_filter.mp hn).1; omega)
    _ = (S.card : ℝ)*Real.log (Y : ℝ)^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.sqrt Y : ℝ)*(Nat.log 2 Y : ℝ))*Real.log (Y : ℝ)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (card_le_card hs).trans (powerRectangle_card Y)
    _ = _ := rfl

/-- Real-valued bound, with a fully explicit base-two logarithm. -/
theorem defectEnergy_real_le (X : ℕ) (hX : 1 ≤ X) :
    defectEnergy X ≤ Real.sqrt ((3*X : ℕ) : ℝ) *
      Real.logb 2 ((3*X : ℕ) : ℝ) * Real.log ((3*X : ℕ) : ℝ)^2 := by
  let Y := 3*X
  have hs : (Nat.sqrt Y : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    have hsq : (Nat.sqrt Y : ℝ)^2 ≤ (Y : ℝ) := by exact_mod_cast Nat.sqrt_le' Y
    have hnn : 0 ≤ Real.sqrt (Y : ℝ) := Real.sqrt_nonneg _
    have he := Real.sq_sqrt (show 0 ≤ (Y : ℝ) by positivity)
    nlinarith
  have hl : (Nat.log 2 Y : ℝ) ≤ Real.logb 2 (Y : ℝ) := by
    simpa using Real.natLog_le_logb Y 2
  apply (defectEnergy_integer_le X hX).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul hs hl (by positivity) (Real.sqrt_nonneg _)

end Horizon.Ramanujan
