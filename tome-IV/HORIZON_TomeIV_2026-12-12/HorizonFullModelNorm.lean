/- SPDX-License-Identifier: Apache-2.0
Finite norm of the full rational model, using the certified quarter sieve.
Candidate; not kernel-checked in this environment. -/
import HorizonPrefixAssembly
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Ramanujan
open Horizon.Fourier

def fullPairs (D : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 D ×ˢ range D).filter (fun p => p.2 < p.1 ∧ p.1.Coprime p.2)

theorem mem_fullPairs (D : ℕ) (p : ℕ × ℕ) :
    p ∈ fullPairs D ↔ p.1 ∈ Icc 1 D ∧ p.2 ∈ reducedNumerators p.1 := by
  simp only [fullPairs, reducedNumerators, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨hb,_⟩,ha,hc⟩; exact ⟨hb,ha,hc⟩
  · rintro ⟨hb,ha,hc⟩
    exact ⟨⟨hb,ha.trans_le (mem_Icc.mp hb).2⟩,ha,hc⟩

theorem fullModel_expansion (D x : ℕ) :
    fullModel D x = ∑ p ∈ fullPairs D, moebiusWeight p.1 * wave p.1 p.2 x := by
  unfold fullModel
  rw [Finset.sum_finset_product (fullPairs D) (Icc 1 D) reducedNumerators (mem_fullPairs D)]
  apply sum_congr rfl
  intro d hd
  simp only [ramanujan, Finset.mul_sum]

theorem fullModel_energy_le (D s N : ℕ) (hD : 1 ≤ D) :
    (∑ x ∈ range N, ‖fullModel D (s+x)‖^2) ≤
      ((N : ℝ)+(D : ℝ)^4)*(Real.exp 6*(1+Real.log (D : ℝ))) := by
  simp_rw [fullModel_expansion]
  have hA : ∀ p ∈ fullPairs D,
      0 < p.1 ∧ p.1 ≤ D ∧ p.2 < p.1 ∧ p.2.Coprime p.1 := by
    intro p hp
    obtain ⟨hd,ha⟩ := (mem_fullPairs D p).mp hp
    have hD := mem_Icc.mp hd
    have hnum := mem_filter.mp ha
    exact ⟨hD.1,hD.2,mem_range.mp hnum.1,hnum.2.symm⟩
  apply (quarter_rational_sieve (fullPairs D) D s N (fun p => moebiusWeight p.1) hA).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_finset_product (fullPairs D) (Icc 1 D) reducedNumerators (mem_fullPairs D)]
  have he : (∑ d ∈ Icc 1 D, ∑ _a ∈ reducedNumerators d, ‖moebiusWeight d‖^2) =
      ∑ d ∈ Icc 1 D, (d.totient : ℝ)*‖moebiusWeight d‖^2 := by
    apply sum_congr rfl
    intro d hd
    rw [sum_const, reducedNumerators_card, nsmul_eq_mul]
  rw [he]
  exact full_model_coeff_sum_le D hD

end Horizon.Ramanujan
