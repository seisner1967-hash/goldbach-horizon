/- SPDX-License-Identifier: Apache-2.0
T264-D1, corollaire d'audit (contre-audit du 11/12/2026).
Suppression de l'hypothèse d'ordre `r ≤ n` de `compact_frozen_energy` :
le résidu compact est nul en 0 (W s'annule sur u ≤ 7/24), donc le terme
tronqué `f (n-r)` pour r > n est nul. -/
import HorizonEnergyAssembly

open Finset Complex
open scoped BigOperators Classical ComplexConjugate
noncomputable section
namespace Horizon.EnergyAssembly.Audit
open Horizon.FiniteEnergy Horizon.Fourier Horizon.Frequency Horizon.EnergyAssembly
open Horizon.CompactWeight Horizon.UniformSpectrum Horizon.Global

theorem pairCoeff_corr_of_zero (M : ℕ) (B : Finset ℕ) (f g : ℕ → ℂ) (n : ℕ)
    (hn : n < M) (hf0 : f 0 = 0) :
    pairCoeff (range M) B f g n = corr B f g n := by
  unfold pairCoeff corr
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  by_cases hrn : r ≤ n
  · rw [sum_eq_single_of_mem (n-r) (mem_range.mpr (by omega))]
    · rw [if_pos (by omega : n-r+r=n)]
    · intro i _ hne
      rw [if_neg (by omega : ¬ i+r=n)]
  · have h0 : n - r = 0 := by omega
    rw [h0, hf0, zero_mul]
    apply sum_eq_zero
    intro i _
    rw [if_neg (by omega : ¬ i+r=n)]

theorem compact_residual_zero (D X : ℕ) :
    smoothedResidual D (scaledWeight X) 0 = 0 := by
  have hw : W (((0 : ℕ) : ℝ)/(X : ℝ)) = 0 :=
    W_zero _ (Or.inl (by norm_num))
  simp only [smoothedResidual, scaledWeight, hw, Complex.ofReal_zero, mul_zero]

/-- `compact_frozen_energy` sans l'hypothèse d'ordre entre B et S. -/
theorem compact_frozen_energy_unordered (hGRH : PrimitiveGRH) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ (X D : ℕ) (B S : Finset ℕ)
      (g : ℕ → ℂ) (lam : ℝ), 256 ≤ X → 1 ≤ D →
      4*(D : ℝ) ≤ Real.sqrt X → B ⊆ range (2*X+1) → S ⊆ range (2*X+1) →
      0 ≤ lam →
      lam*(S.card : ℝ) ≤ ‖∑ n ∈ S, corr B (smoothedResidual D (scaledWeight X)) g n‖ →
      lam^4*(S.card : ℝ)^4 ≤ globalBudget D (2*X+1)*
        (∑ r ∈ B, ‖g r‖^2)^2*(spectralBudget C X D*K)^2*
        additiveEnergy (4*X+1) S := by
  obtain ⟨C,K,hC,hK,H⟩ := compact_finite_spectrum hGRH
  refine ⟨C,K,hC,hK,?_⟩
  intro X D B S g lam hX hD hsize hB hS hlam hlarge
  let P := 4*X+1
  let M := 2*X+1
  let f := smoothedResidual D (scaledWeight X)
  have hMP : M ≤ P := by dsimp [M,P]; omega
  have hab (i : ℕ) (hi : i ∈ range M) (j : ℕ) (hj : j ∈ B) : i+j < P := by
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp (hB hj)
    dsimp [M,P] at *
    omega
  have hss (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) : i+j < P := by
    have hi' := mem_range.mp (hS hi)
    have hj' := mem_range.mp (hS hj)
    dsimp [P]
    omega
  have hU : 0 ≤ spectralBudget C X D*K :=
    mul_nonneg (spectralBudget_nonneg C X D hC.le (by exact_mod_cast hX) hD) hK
  have hlarge' : lam*(S.card : ℝ) ≤ ‖∑ n ∈ S, pairCoeff (range M) B f g n‖ := by
    have he : (∑ n ∈ S, pairCoeff (range M) B f g n) = ∑ n ∈ S, corr B f g n := by
      apply sum_congr rfl
      intro n hn
      exact pairCoeff_corr_of_zero M B f g n (mem_range.mp (hS hn))
        (compact_residual_zero D X)
    rw [he]
    exact hlarge
  have hh := convolution_energy P (range M) B S f g (by dsimp [P]; omega)
    (range_mono hMP) (hB.trans (range_mono hMP)) (hS.trans (range_mono hMP))
    hab hss _ lam hU hlam (fun v hv => H X D P v hX hD hsize) hlarge'
  have hf : (∑ i ∈ range M, ‖f i‖^2) ≤ globalBudget D M :=
    smoothed_residual_energy_le D M (scaledWeight X) hD (by dsimp [M]; omega)
      (fun n hn => scaledWeight_norm_le X n)
  have hE : 0 ≤ additiveEnergy P S := by unfold additiveEnergy; positivity
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf (sq_nonneg _)) (sq_nonneg _)) hE)

end Horizon.EnergyAssembly.Audit
