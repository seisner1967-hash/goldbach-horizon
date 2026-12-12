/- SPDX-License-Identifier: Apache-2.0
T263-F2: transfer of uniform prefix energy to start-dependent smooth weights.
Candidate, not compiled in the authoring environment. -/
import HorizonFrequencyPrachar
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Frequency
open Horizon.Prachar

theorem energy_mul_pointwise_le {ι : Type*} (S : Finset ι) (u w : ι → ℂ)
    (c : ℝ) (hc : ∀ x ∈ S, ‖w x‖ ≤ c) :
    energy S (fun x => u x*w x) ≤ c^2*energy S u := by
  unfold energy
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro x hx
  rw [norm_mul,mul_pow,mul_comm (c^2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hc x hx) 2) (sq_nonneg _)

/-- Abel with weights depending on the start x. -/
theorem abel_pointwise_energy_le {ι : Type*} (S : Finset ι) (z w : ι → ℕ → ℂ)
    (n : ℕ) (U δ : ℝ) (hU : 0 ≤ U)
    (hend : ∀ x ∈ S, ‖w x n‖ ≤ 1)
    (hdiff : ∀ x ∈ S, ∀ j < n, ‖w x j-w x (j+1)‖ ≤ δ)
    (hp : ∀ j ≤ n, energy S (fun x => partialSum (z x) j) ≤ U) :
    energy S (fun x => ∑ j ∈ range n,z x j*w x j) ≤ 2*(1+(n : ℝ)^2*δ^2)*U := by
  let E : ι → ℂ := fun x => partialSum (z x) n*w x n
  let V : ℕ → ι → ℂ := fun j x => partialSum (z x) (j+1)*(w x j-w x (j+1))
  have he : energy S E ≤ U := by
    have h := energy_mul_pointwise_le S (fun x => partialSum (z x) n) (fun x => w x n) 1 hend
    exact (show energy S E ≤ energy S (fun x => partialSum (z x) n) by simpa [E] using h).trans (hp n le_rfl)
  have hv (j : ℕ) (hj : j ∈ range n) : energy S (V j) ≤ δ^2*U := by
    have hj' := mem_range.mp hj
    exact (energy_mul_pointwise_le S (fun x => partialSum (z x) (j+1)) _ δ
      (fun x hx => hdiff x hx j hj')).trans
      (mul_le_mul_of_nonneg_left (hp (j+1) (by omega)) (sq_nonneg _))
  have hsum : energy S (fun x => ∑ j ∈ range n,V j x) ≤ (n : ℝ)^2*(δ^2*U) := by
    simpa only [card_range] using energy_sum_uniform S (range n) V (δ^2*U) hv
  have hid : (fun x => ∑ j ∈ range n,z x j*w x j) = fun x => E x+∑ j ∈ range n,V j x := by
    funext x
    exact abel_finite (z x) (w x) n
  rw [hid]
  calc
    _ ≤ 2*energy S E+2*energy S (fun x => ∑ j ∈ range n,V j x) := energy_add_le S _ _
    _ ≤ 2*U+2*((n : ℝ)^2*(δ^2*U)) := add_le_add
      (mul_le_mul_of_nonneg_left he (by norm_num)) (mul_le_mul_of_nonneg_left hsum (by norm_num))
    _ = _ := by ring

/-- Smooth local weights preserve the finite frequency bound. The norm and
variation hypotheses are elementary conditions on the selected cutoff. -/
theorem weighted_frequency_energy_four_windows (h : PracharReducedPrefix) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q T R D ε : ℕ) (δ α c : ℝ) (S : Finset ℕ) (w : ℕ → ℕ → ℂ),
      0 < q → 0 < R → R*R ≤ T → ε ≤ 1 → 100*(q*T) ≤ X → 1 ≤ D →
      0 ≤ δ → (∀ m : ℕ, 0 < m → m ≤ q*R → Horizon.Ramanujan.delta m D ≤ δ) →
      (∀ x ∈ S, X/5 ≤ x ∧ x ≤ 2*X) → 0 ≤ c →
      (∀ x ∈ S, ‖w x T‖ ≤ 1) →
      (∀ x ∈ S, ∀ j < T, ‖w x j-w x (j+1)‖ ≤ c/(T : ℝ)) →
      (R : ℝ)^2*energy S (fun x => ∑ t ∈ range T,
        (residual D (x+q*(t+ε))*phase ((t : ℝ)*α))*w x t) ≤
      2*(1+c^2)*(4*(T : ℝ)^2*(2*(1+(2*Real.pi)^2)*prefixBudget C (middleScale X) D R δ)) := by
  obtain ⟨C,hC,hvar⟩ := frequency_energy_four_windows h
  refine ⟨C,hC,?_⟩
  intro X q T R D ε δ α c S w hq hR hRR hε hsmall hD hδ htail hS hc hend hdiff
  let A := 4*(T : ℝ)^2*(2*(1+(2*Real.pi)^2)*prefixBudget C (middleScale X) D R δ)
  let U := A/(R : ℝ)^2
  have hRp : 0 < (R : ℝ) := by exact_mod_cast hR
  have hT : 0 < T := (Nat.mul_pos hR hR).trans_le hRR
  have hTp : 0 < (T : ℝ) := by exact_mod_cast hT
  have hA : 0 ≤ A := by
    dsimp [A]
    have hu := prefixBudget_nonneg C δ (middleScale X) D R hC.le hδ hD
    positivity
  have hU : 0 ≤ U := div_nonneg hA (sq_nonneg _)
  let z : ℕ → ℕ → ℂ := fun x t => residual D (x+q*(t+ε))*phase ((t : ℝ)*α)
  have hp : ∀ j ≤ T, energy S (fun x => partialSum (z x) j) ≤ U := by
    intro j hj
    apply (le_div_iff₀ (show 0 < (R : ℝ)^2 by positivity)).mpr
    rw [mul_comm]
    exact hvar X q T R D j ε δ α S hq hR hRR hj hε hsmall hD hδ htail hS
  have h := abel_pointwise_energy_le S z w T U (c/(T : ℝ)) hU hend hdiff hp
  have he : 2*(1+(T : ℝ)^2*(c/(T : ℝ))^2)*U = 2*(1+c^2)*U := by
    field_simp <;> ring
  rw [he] at h
  calc
    _ ≤ (R : ℝ)^2*(2*(1+c^2)*U) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by dsimp [U,A]; field_simp <;> ring

end Horizon.Frequency
