/- SPDX-License-Identifier: Apache-2.0
T264-B ter: fixed real bump and its exponential multiplier. Candidate. -/
import HorizonSchwartzTransfer
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Set Complex
open scoped ContDiff BigOperators Classical
noncomputable section
namespace Horizon.CompactWeight
open Horizon.SmoothTransfer Horizon.Frequency

def bump : ContDiffBump (5/6 : ℝ) := ⟨1/2,13/24,by norm_num,by norm_num⟩
def W (u : ℝ) : ℝ := bump u

theorem W_bounds (u : ℝ) : 0 ≤ W u ∧ W u ≤ 1 := ⟨bump.nonneg,bump.le_one⟩

theorem W_plateau (u : ℝ) (hl : 1/3 ≤ u) (hu : u ≤ 4/3) : W u = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq]
  change |u-5/6| ≤ 1/2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem W_zero (u : ℝ) (hu : u ≤ 7/24 ∨ 33/24 ≤ u) : W u = 0 := by
  apply bump.zero_of_le_dist
  rw [Real.dist_eq]
  change 13/24 ≤ |u-5/6|
  rcases hu with h|h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

def g (u : ℝ) : ℂ := ((Real.exp u*W u : ℝ):ℂ)

theorem g_smooth : ContDiff ℝ ∞ g := by
  have hw : ContDiff ℝ ∞ W := bump.contDiff
  exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.mul hw)

theorem g_compact : HasCompactSupport g := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (7/24:ℝ)) (b := (33/24:ℝ)))
  intro u hu
  by_contra hn
  have hz : W u = 0 := W_zero u (by
    simp only [mem_Icc,not_and_or,not_le] at hn
    exact hn.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))
  exact hu (by simp [g,hz])

theorem damp_cancel (a : ℂ) (u : ℝ) :
    (a*(Real.exp (-u):ℂ))*g u = a*(W u:ℂ) := by
  unfold g
  simp only [Complex.ofReal_mul]
  calc
    _ = a*((Real.exp (-u):ℂ)*(Real.exp u:ℂ))*(W u:ℂ) := by ring
    _ = _ := by rw [← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero]; simp

/-- Transfer with a constant depending only on the fixed bump. -/
theorem compact_weight_transfer : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (a : ℕ → ℂ) (X C : ℝ), 0 ≤ C →
      Summable (fun n => ‖a n*(Real.exp (-((n:ℝ)/X)):ℂ)‖) →
      (∀ beta : ℝ, ‖twistSeries (fun n => a n*(Real.exp (-((n:ℝ)/X)):ℂ)) beta‖ ≤ C) →
      ∀ alpha : ℝ, ‖∑' n : ℕ, a n*(W ((n:ℝ)/X):ℂ)*phase ((n:ℝ)*alpha)‖ ≤ C*K := by
  obtain ⟨K,hK,H⟩ := compact_transfer g g_compact g_smooth
  refine ⟨K,hK,?_⟩
  intro a X C hC ha hb alpha
  have h := H (fun n => a n*(Real.exp (-((n:ℝ)/X)):ℂ)) X C hC ha hb alpha
  have he : (∑' n : ℕ, (a n*(Real.exp (-((n:ℝ)/X)):ℂ))*phase ((n:ℝ)*alpha)*g ((n:ℝ)/X)) =
      ∑' n : ℕ, a n*(W ((n:ℝ)/X):ℂ)*phase ((n:ℝ)*alpha) := by
    apply tsum_congr
    intro n
    rw [show (a n*(Real.exp (-((n:ℝ)/X)):ℂ))*phase ((n:ℝ)*alpha)*g ((n:ℝ)/X) =
      ((a n*(Real.exp (-((n:ℝ)/X)):ℂ))*g ((n:ℝ)/X))*phase ((n:ℝ)*alpha) by ring,damp_cancel]
  rw [he] at h
  exact h

end Horizon.CompactWeight
