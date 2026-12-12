/- SPDX-License-Identifier: Apache-2.0
T263-E bis: four-window prefix estimate; candidate, not compiled here. -/
import HorizonPrimeDefect
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Ramanujan
open Horizon.Prachar

/-- Four-window version of the certified assembly, with exact defect budget. -/
theorem fullPrefix_energy_four_windows (h : PracharReducedPrefix) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m D J X : ℕ) [NeZero m], 1 ≤ D → 1 ≤ J →
      3*m*J ≤ X/8 → ∀ (S : Finset ℕ),
      (∀ x ∈ S, X/8 ≤ x ∧ x ≤ 2*X) →
      (∑ x ∈ S, ‖fullPrefix m D J x‖^2) ≤
      4*((∑ Y ∈ fourScales X, C*(Y : ℝ)*(J : ℝ)*(1+Real.log (Y : ℝ))^4) +
        (J : ℝ)^2*defectEnergy X) + 12*(J : ℝ)^2*(X : ℝ)*delta m D +
      2*((2*(X : ℝ)+1)+(D : ℝ)^4)*((J : ℝ)*(Real.exp 6*(1+Real.log (D : ℝ)))) := by
  obtain ⟨C,hC,hvar⟩ := reduced_energy_four_windows h
  refine ⟨C,hC,?_⟩
  intro m D J X _ hD hJ hstep S hS
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmJ : m ≤ m*J := by simpa using Nat.mul_le_mul_left m hJ
  have hstep' : 3*(m*J) ≤ X/8 := by simpa [Nat.mul_assoc] using hstep
  have hx8 : 0 < X/8 := by omega
  have hmX : m ≤ X := by omega
  exact fullPrefix_energy_of_reduced m D J X hm hmX hD S
    (fun x hx => ⟨hx8.trans_le (hS x hx).1,(hS x hx).2⟩) (by omega) _
    (hvar m X J hJ hstep S hS)

/-- Replace the exact energy by the elementary prime-power bound. -/
theorem fullPrefix_energy_four_windows_explicit (h : PracharReducedPrefix) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m D J X : ℕ) [NeZero m], 1 ≤ D → 1 ≤ J →
      3*m*J ≤ X/8 → ∀ (S : Finset ℕ),
      (∀ x ∈ S, X/8 ≤ x ∧ x ≤ 2*X) →
      (∑ x ∈ S, ‖fullPrefix m D J x‖^2) ≤
      4*((∑ Y ∈ fourScales X, C*(Y : ℝ)*(J : ℝ)*(1+Real.log (Y : ℝ))^4) +
        (J : ℝ)^2*(Real.sqrt ((3*X : ℕ) : ℝ)*Real.logb 2 ((3*X : ℕ) : ℝ)*
          Real.log ((3*X : ℕ) : ℝ)^2)) +
      12*(J : ℝ)^2*(X : ℝ)*delta m D +
      2*((2*(X : ℝ)+1)+(D : ℝ)^4)*((J : ℝ)*(Real.exp 6*(1+Real.log (D : ℝ)))) := by
  obtain ⟨C,hC,hvar⟩ := fullPrefix_energy_four_windows h
  refine ⟨C,hC,?_⟩
  intro m D J X _ hD hJ hstep S hS
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmJ : m ≤ m*J := by simpa using Nat.mul_le_mul_left m hJ
  have hstep' : 3*(m*J) ≤ X/8 := by simpa [Nat.mul_assoc] using hstep
  have hX : 1 ≤ X := by omega
  have hb := mul_le_mul_of_nonneg_left (defectEnergy_real_le X hX) (sq_nonneg (J : ℝ))
  exact (hvar m D J X hD hJ hstep S hS).trans (by linarith)

end Horizon.Ramanujan
