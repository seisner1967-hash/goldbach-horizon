/- SPDX-License-Identifier: Apache-2.0
T263-F3: generic finite perturbation bound for freezing channel supports.
Candidate, not compiled here. -/
import HorizonLocalReflection
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Frequency
open Horizon.Fourier

/-- Pointwise finite correlation Cauchy–Schwarz. -/
theorem corr_norm_sq_le (K : Finset ℕ) (f h : ℕ → ℂ) (n : ℕ) :
    ‖corr K f h n‖^2 ≤ (∑ r ∈ K, ‖f (n-r)‖^2)*(∑ r ∈ K, ‖h r‖^2) := by
  unfold corr
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le K (fun r => f (n-r)*h r)) 2
  simp only [norm_mul] at hh
  exact hh.trans (sum_mul_sq_le_sq_mul_sq K (fun r => ‖f (n-r)‖) (fun r => ‖h r‖))

/-- Changing a weight on at most M positions of magnitude at most one costs
at most M times the available quadratic budget of the reflected f. -/
theorem corr_freeze_sq_le (K : Finset ℕ) (f h₁ h₂ : ℕ → ℂ) (n M : ℕ) (E : ℝ)
    (hE : 0 ≤ E) (he : (∑ r ∈ K, ‖f (n-r)‖^2) ≤ E)
    (hcard : ((K.filter (fun r => h₁ r ≠ h₂ r)).card) ≤ M)
    (hdiff : ∀ r ∈ K, ‖h₁ r-h₂ r‖ ≤ 1) :
    ‖corr K f h₁ n-corr K f h₂ n‖^2 ≤ E*(M : ℝ) := by
  let B := K.filter (fun r => h₁ r ≠ h₂ r)
  have hweight : (∑ r ∈ K, ‖h₁ r-h₂ r‖^2) ≤ (M : ℝ) := by
    have hid : (∑ r ∈ K, ‖h₁ r-h₂ r‖^2) = ∑ r ∈ B, ‖h₁ r-h₂ r‖^2 := by
      dsimp only [B]
      rw [sum_filter]
      apply sum_congr rfl
      intro r hr
      by_cases hne : h₁ r ≠ h₂ r
      · rw [if_pos hne]
      · rw [if_neg hne]
        have he : h₁ r = h₂ r := by
          by_contra h
          exact hne h
        simp [he]
    rw [hid]
    calc
      _ ≤ ∑ _r ∈ B, (1 : ℝ) := by
        apply sum_le_sum
        intro r hr
        have hh := pow_le_pow_left₀ (norm_nonneg _) (hdiff r (mem_filter.mp hr).1) 2
        simpa using hh
      _ = (B.card : ℝ) := by simp
      _ ≤ (M : ℝ) := by exact_mod_cast hcard
  have hid : corr K f h₁ n-corr K f h₂ n = corr K f (fun r => h₁ r-h₂ r) n := by
    unfold corr
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro r hr
    ring
  rw [hid]
  exact (corr_norm_sq_le K f (fun r => h₁ r-h₂ r) n).trans
    (mul_le_mul he hweight (sum_nonneg fun _ _ => sq_nonneg _) hE)

/-- A perturbation of at most half a positive threshold leaves half of the
threshold in the frozen correlation. -/
theorem frozen_threshold (u v : ℂ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hu : lam ≤ ‖u‖) (hd : ‖u-v‖^2 ≤ (lam/2)^2) : lam/2 ≤ ‖v‖ := by
  have hh : ‖u-v‖ ≤ lam/2 := by
    by_contra! hh
    have hp : 0 < (‖u-v‖-lam/2)*(‖u-v‖+lam/2) :=
      mul_pos (sub_pos.mpr hh) (by linarith)
    nlinarith
  have ht : ‖u‖ ≤ ‖u-v‖+‖v‖ := by
    simpa only [sub_add_cancel] using norm_add_le (u-v) v
  linarith

end Horizon.Frequency
