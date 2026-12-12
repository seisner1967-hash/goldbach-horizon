/- SPDX-License-Identifier: Apache-2.0
Fixed compact weight: elementary hypotheses of the certified reflection theorem. -/
import HorizonUniformSpectrum
import HorizonLocalReflection
open scoped ContDiff NNReal
noncomputable section
namespace Horizon.CompactWeight

theorem W_smooth : ContDiff ℝ ∞ W := bump.contDiff

theorem W_compact : HasCompactSupport W := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (7/24 : ℝ)) (b := (33/24 : ℝ)))
  intro u hu
  by_contra hn
  have hz : W u = 0 := W_zero u (by
    simp only [Set.mem_Icc,not_and_or,not_le] at hn
    exact hn.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))
  exact hu hz

theorem W_lipschitz : ∃ K : ℝ≥0, LipschitzWith K W :=
  ContDiff.lipschitzWith_of_hasCompactSupport W_compact W_smooth (by simp)

def scaledWeight (X n : ℕ) : ℂ := (W ((n : ℝ)/(X : ℝ)) : ℂ)

theorem scaledWeight_norm_le (X n : ℕ) : ‖scaledWeight X n‖ ≤ 1 := by
  rw [scaledWeight,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (W_bounds _).1]
  exact (W_bounds _).2

theorem scaledWeight_zero (X n : ℕ) (hx : 0 < X) (hn : 4*n < X) : scaledWeight X n = 0 := by
  have hX : (0 : ℝ) < X := by exact_mod_cast hx
  have hN : 4*(n : ℝ) < X := by exact_mod_cast hn
  have h : (n : ℝ)/(X : ℝ) ≤ 7/24 := (div_le_iff₀ hX).mpr (by linarith)
  simp [scaledWeight, W_zero _ (Or.inl h)]

/-- One Lipschitz constant suffices for every scaled weight, including the
 endpoint and all intermediate indices of the local Abel argument. -/
theorem scaledWeight_step : ∃ K : ℝ≥0, ∀ (X n q : ℕ), 0 < X →
    ‖scaledWeight X n-scaledWeight X (n+q)‖ ≤ (K : ℝ)*(q : ℝ)/(X : ℝ) := by
  obtain ⟨K,hK⟩ := W_lipschitz
  refine ⟨K,?_⟩
  intro X n q hx
  have hX : (0 : ℝ) < X := by exact_mod_cast hx
  have h := hK.dist_le_mul ((n : ℝ)/(X : ℝ)) (((n+q : ℕ) : ℝ)/(X : ℝ))
  rw [Real.dist_eq, Real.dist_eq] at h
  have he : (n : ℝ)/(X : ℝ)-((n+q : ℕ) : ℝ)/(X : ℝ) = -((q : ℝ)/(X : ℝ)) := by
    push_cast
    ring
  rw [he,abs_neg,abs_of_nonneg (show (0 : ℝ) ≤ (q : ℝ)/(X : ℝ) by positivity)] at h
  rw [scaledWeight,scaledWeight,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact h.trans_eq (by ring)

end Horizon.CompactWeight
