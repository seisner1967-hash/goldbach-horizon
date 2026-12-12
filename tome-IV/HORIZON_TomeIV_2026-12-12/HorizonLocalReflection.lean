/- SPDX-License-Identifier: Apache-2.0
T263-F3. Finite spectral-to-local reflection. Candidate, not compiled here. -/
import HorizonSmoothEnergy

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Frequency
open Horizon.Fourier Horizon.Ramanujan Horizon.Prachar

/-- Phase conventions agree, including totalized denominator zero. -/
theorem phase_wave (d i v : ℕ) :
    phase ((i : ℝ)*((v : ℝ)/d)) = wave d i v := by
  rw [wave_exp]
  unfold phase
  congr 1
  push_cast <;> ring

/-- A fixed smoothed residual; sign is Λ-F_D. -/
def smoothedResidual (D : ℕ) (w : ℕ → ℂ) (n : ℕ) : ℂ := residual D n * w n

def reflectionStarts (X a : ℕ) : Finset ℕ :=
  (range (a+1)).filter (fun x => X/5 ≤ x)

def reflectionBudget (C δ c : ℝ) (X D R H : ℕ) : ℝ :=
  2*(1+c^2)*(4*((2*H : ℕ) : ℝ)^2*
    (2*(1+(2*Real.pi)^2)*prefixBudget C (middleScale X) D R δ))

theorem reflectionBudget_nonneg (C δ c : ℝ) (X D R H : ℕ)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hD : 1 ≤ D) :
    0 ≤ reflectionBudget C δ c X D R H := by
  have hp := prefixBudget_nonneg C δ (middleScale X) D R hC hδ hD
  unfold reflectionBudget
  positivity

/-- The discarded starts contribute exactly zero. No subtraction of naturals. -/
theorem reflection_start_zero (X q H x : ℕ) (f : ℕ → ℂ)
    (hsmall : 100*(q*(2*H)) ≤ X)
    (hcut : ∀ n : ℕ, 4*n < X → f n = 0)
    (hx : x < X/5) (v : ℕ) :
    (∑ i ∈ range (2*H), f (x+q*i)*wave (4*H) i v) = 0 := by
  apply sum_eq_zero
  intro i hi
  have hqi : q*i ≤ q*(2*H) := Nat.mul_le_mul_left q (mem_range.mp hi).le
  rw [hcut (x+q*i) (by omega), zero_mul]

/-- Restriction of the full spectral sum, with the certified phase convention. -/
theorem reflection_energy_restrict (X a q H v : ℕ) (D : ℕ) (w : ℕ → ℂ)
    (hsmall : 100*(q*(2*H)) ≤ X)
    (hcut : ∀ n : ℕ, 4*n < X → w n = 0) :
    (∑ x ∈ range (a+1), ‖∑ i ∈ range (2*H),
      smoothedResidual D w (x+q*i)*wave (4*H) i v‖^2) =
    energy (reflectionStarts X a) (fun x => ∑ i ∈ range (2*H),
      (residual D (x+q*i)*phase ((i : ℝ)*((v : ℝ)/(4*H : ℕ))))*w (x+q*i)) := by
  have hz : ∀ n : ℕ, 4*n < X → smoothedResidual D w n = 0 := by
    intro n hn
    simp [smoothedResidual,hcut n hn]
  unfold energy reflectionStarts
  rw [sum_filter]
  apply sum_congr rfl
  intro x hx
  dsimp only
  by_cases hx' : X/5 ≤ x
  · rw [if_pos hx']
    apply congrArg (fun z : ℂ => ‖z‖^2)
    apply sum_congr rfl
    intro i hi
    rw [phase_wave]
    unfold smoothedResidual
    ring
  · rw [if_neg hx', reflection_start_zero X q H x _ hsmall hz (by omega) v]
    simp

/-- The direct connection to T261. The cutoff is an arbitrary complex sequence
with the stated endpoint, variation, and support conditions; no smoothness
assumption is hidden in the statement. -/
theorem reflected_energy_of_prachar (hp : PracharReducedPrefix) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X a q H R D : ℕ) (δ c : ℝ)
        (K : Finset ℕ) (w h : ℕ → ℂ),
      0 < q → 0 < H → 0 < R → R*R ≤ 2*H →
      100*(q*(2*H)) ≤ X → a ≤ 2*X → 1 ≤ D →
      0 ≤ δ → (∀ m : ℕ, 0 < m → m ≤ q*R → delta m D ≤ δ) →
      0 ≤ c → (∀ n : ℕ, 4*n < X → w n = 0) →
      (∀ x ∈ reflectionStarts X a, ‖w (x+q*(2*H))‖ ≤ 1) →
      (∀ x ∈ reflectionStarts X a, ∀ j < 2*H,
        ‖w (x+q*j)-w (x+q*(j+1))‖ ≤ c/((2*H : ℕ) : ℝ)) →
      (∀ r ∈ K, 0 < r ∧ r+q*H ≤ a) →
      (R : ℝ)^2*((H : ℝ)^2*∑ k ∈ range H,
        ‖corr K (smoothedResidual D w) h (a+q*k)‖^2) ≤
      reflectionBudget C δ c X D R H * ((H : ℝ)*∑ r ∈ K, ‖h r‖^2) := by
  obtain ⟨C,hC,hvar⟩ := weighted_frequency_energy_four_windows hp
  refine ⟨C,hC,?_⟩
  intro X a q H R D δ c K w h hq hH hR hRR hsmall ha hD hδ htail hc hcut hend hdiff hK
  let S := reflectionStarts X a
  let A := reflectionBudget C δ c X D R H
  let W := A/(R : ℝ)^2
  have hRp : 0 < (R : ℝ)^2 := by positivity
  have hA : 0 ≤ A := reflectionBudget_nonneg C δ c X D R H hC.le hδ hD
  have hW : 0 ≤ W := div_nonneg hA hRp.le
  have hS : ∀ x ∈ S, X/5 ≤ x ∧ x ≤ 2*X := by
    intro x hx
    have hx0 : x ∈ (range (a+1)).filter (fun x => X/5 ≤ x) := hx
    have hx' := mem_filter.mp hx0
    have hxa := mem_range.mp hx'.1
    exact ⟨hx'.2, by omega⟩
  have hs : ∀ v ∈ range (4*H),
      (∑ x ∈ range (a+1), ‖∑ i ∈ range (2*H),
        smoothedResidual D w (x+q*i)*wave (4*H) i v‖^2) ≤ W := by
    intro v hv
    rw [reflection_energy_restrict X a q H v D w hsmall hcut]
    apply (le_div_iff₀ hRp).mpr
    rw [mul_comm]
    have hv' := hvar X q (2*H) R D 0 δ ((v : ℝ)/(4*H : ℕ)) c S
      (fun x j => w (x+q*j)) hq hR hRR (by omega) hsmall hD hδ htail hS hc hend hdiff
    simpa only [Nat.add_zero, A, reflectionBudget] using hv'
  have hb := reflected_square_any K (smoothedResidual D w) h a q H hH hK W hW hs
  calc
    _ ≤ (R : ℝ)^2*(W*((H : ℝ)*∑ r ∈ K, ‖h r‖^2)) :=
      mul_le_mul_of_nonneg_left hb hRp.le
    _ = _ := by
      have hmul : (R : ℝ)^2*W = A := by
        dsimp [W]
        field_simp [ne_of_gt hRp] <;> ring
      rw [← mul_assoc, hmul]

/-- A finite threshold bound, valid for any subset of indices. -/
theorem local_threshold_energy (H : ℕ) (B : Finset ℕ) (u : ℕ → ℂ) (lam : ℝ)
    (hlam : 0 ≤ lam) (hB : B ⊆ range H) (hbad : ∀ k ∈ B, lam ≤ ‖u k‖) :
    (B.card : ℝ)*lam^2 ≤ ∑ k ∈ range H, ‖u k‖^2 := by
  calc
    _ = ∑ _k ∈ B, lam^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ B, ‖u k‖^2 := sum_le_sum (fun k hk => pow_le_pow_left₀ hlam (hbad k hk) 2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => sq_nonneg _)

/-- A count bound with all scales still in integer powers. -/
theorem reflected_bad_count (K B : Finset ℕ) (f h : ℕ → ℂ) (a q H R : ℕ)
    (lam A : ℝ) (hlam : 0 ≤ lam) (hB : B ⊆ range H)
    (hbad : ∀ k ∈ B, lam ≤ ‖corr K f h (a+q*k)‖)
    (he : (R : ℝ)^2*((H : ℝ)^2*∑ k ∈ range H, ‖corr K f h (a+q*k)‖^2) ≤
      A*((H : ℝ)*∑ r ∈ K, ‖h r‖^2)) :
    (R : ℝ)^2*((H : ℝ)^2*((B.card : ℝ)*lam^2)) ≤
      A*((H : ℝ)*∑ r ∈ K, ‖h r‖^2) := by
  have hb := local_threshold_energy H B (fun k => corr K f h (a+q*k)) lam hlam hB hbad
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) (sq_nonneg _)).trans he

end Horizon.Frequency
