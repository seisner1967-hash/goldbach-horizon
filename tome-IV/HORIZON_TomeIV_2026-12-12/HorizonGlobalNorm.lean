/- SPDX-License-Identifier: Apache-2.0
T264-A. Finite global norm bounds. Candidate: not compiled by author. -/
import HorizonFrozenSupport
import HorizonFullModelNorm
import Mathlib.NumberTheory.Chebyshev

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Global
open Horizon.Ramanujan Horizon.Frequency

/-- Explicit Chebyshev constant. -/
def chebConst : ℝ := Real.log 4 + 4

theorem chebConst_nonneg : 0 ≤ chebConst := by
  unfold chebConst
  positivity

theorem mangoldtC_norm (n : ℕ) : ‖mangoldtC n‖ = ArithmeticFunction.vonMangoldt n := by
  rw [mangoldtC, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

theorem mangoldtC_norm_le (M n : ℕ) (hM : 1 ≤ M) (hn : n ≤ M) :
    ‖mangoldtC n‖ ≤ Real.log (M : ℝ) := by
  rw [mangoldtC_norm]
  by_cases hz : n = 0
  · subst n
    simpa using Real.log_nonneg (show (1 : ℝ) ≤ M by exact_mod_cast hM)
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast hn))

theorem mangoldt_energy_le (M : ℕ) (hM : 1 ≤ M) :
    energy (range M) mangoldtC ≤ chebConst*(M : ℝ)*Real.log (M : ℝ) := by
  have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  unfold energy
  calc
    _ ≤ ∑ n ∈ range M, ArithmeticFunction.vonMangoldt n * Real.log (M : ℝ) := by
      apply sum_le_sum
      intro n hn
      have h := mangoldtC_norm_le M n hM (mem_range.mp hn).le
      rw [mangoldtC_norm] at h ⊢
      simpa only [pow_two] using mul_le_mul_of_nonneg_left h
        (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    _ = (∑ n ∈ range M, ArithmeticFunction.vonMangoldt n)*Real.log (M : ℝ) := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Chebyshev.sum_range_vonMangoldt_le M) hlog

def globalBudget (D M : ℕ) : ℝ :=
  2*chebConst*(M : ℝ)*Real.log (M : ℝ) +
    2*((M : ℝ)+(D : ℝ)^4)*(Real.exp 6*(1+Real.log (D : ℝ)))

theorem residual_energy_le (D M : ℕ) (hD : 1 ≤ D) (hM : 1 ≤ M) :
    energy (range M) (residual D) ≤ globalBudget D M := by
  have h := energy_add_le (range M) mangoldtC (fun n => -fullModel D n)
  have hneg : energy (range M) (fun n => -fullModel D n) = energy (range M) (fullModel D) := by
    simp [energy]
  rw [hneg] at h
  have he : (fun n => mangoldtC n + -fullModel D n) = residual D := by
    funext n
    simp [Horizon.Frequency.residual, sub_eq_add_neg]
  rw [he] at h
  have hm := mangoldt_energy_le M hM
  have hf : energy (range M) (fullModel D) ≤
      ((M : ℝ)+(D : ℝ)^4)*(Real.exp 6*(1+Real.log (D : ℝ))) := by
    simpa [energy] using fullModel_energy_le D 0 M hD
  unfold globalBudget
  linarith

theorem smoothed_residual_energy_le (D M : ℕ) (w : ℕ → ℂ)
    (hD : 1 ≤ D) (hM : 1 ≤ M) (hw : ∀ n ∈ range M, ‖w n‖ ≤ 1) :
    energy (range M) (smoothedResidual D w) ≤ globalBudget D M := by
  apply le_trans _ (residual_energy_le D M hD hM)
  unfold energy
  apply sum_le_sum
  intro n hn
  rw [smoothedResidual,norm_mul,mul_pow]
  have h := pow_le_pow_left₀ (norm_nonneg _) (hw n hn) 2
  simpa using mul_le_mul_of_nonneg_left h (sq_nonneg ‖residual D n‖)

/-- Reflection on a finite subset cannot increase the ambient quadratic norm.
The hypothesis r ≤ n prevents artificial multiplicity from truncated subtraction. -/
theorem reflected_residual_budget (D M n : ℕ) (K : Finset ℕ) (w : ℕ → ℂ)
    (hD : 1 ≤ D) (hM : 1 ≤ M) (hn : n < M)
    (hK : ∀ r ∈ K, r ≤ n) (hw : ∀ j ∈ range M, ‖w j‖ ≤ 1) :
    (∑ r ∈ K, ‖smoothedResidual D w (n-r)‖^2) ≤ globalBudget D M := by
  let e : ℕ → ℕ := fun r => n-r
  have hi : Set.InjOn e ↑K := by
    intro a ha b hb hab
    change n-a = n-b at hab
    have ha' := hK a ha
    have hb' := hK b hb
    omega
  have hs : K.image e ⊆ range M := by
    intro j hj
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr ((Nat.sub_le n r).trans_lt hn)
  have hh := Finset.sum_le_sum_of_injOn
    (f := fun r : ℕ => ‖smoothedResidual D w (n-r)‖^2)
    (g := fun j : ℕ => ‖smoothedResidual D w j‖^2) e hi hs
    (by intro r hr; exact le_rfl) (fun j _ _ => sq_nonneg _)
  exact hh.trans (smoothed_residual_energy_le D M w hD hM hw)

end Horizon.Global
