/- SPDX-License-Identifier: Apache-2.0
T264-D3: explicit finite grid and freeze budget. Candidate. -/
import HorizonWindowEnergy

open Finset Complex
open scoped BigOperators Classical
noncomputable section
namespace Horizon.GridFreeze
open Horizon.TwoChannels Horizon.PopulationFreeze Horizon.WindowEnergy
open Horizon.FiniteEnergy Horizon.Global Horizon.UniformSpectrum Horizon.CompleteMain

def changeBudget (X H R : ℕ) : ℕ :=
  2*(H+1)+(H/R^2+1)*(2*X/R+1)

def gridLabel (X H n : ℕ) : ℕ := (n-X)/H

def gridAnchor (X H i : ℕ) : ℕ := X+i*H

theorem changed_le_budget (c : Channel) (X a n H R : ℕ)
    (ha : a ≤ n) (hn : n ≤ 2*X) (hspan : n-a ≤ H)
    (hR : 0 < R) (hR3 : R^3 ≤ a) :
    (changed c a n).card ≤ changeBudget X H R := by
  cases c with
  | prime =>
    have h := changed_prime_card a n ha
    exact h.trans (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hspan 1)) (Nat.le_add_right _ _))
  | semi =>
    have h := changed_semi_card X a n R ha hn hR hR3
    have hd : (n-a)/R^2 ≤ H/R^2 := Nat.div_le_div_right hspan
    have hmul := Nat.mul_le_mul_right (2*X/R+1) (Nat.add_le_add_right hd 1)
    exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hspan 1)) hmul)

theorem changeBudget_mono (X H H' R : ℕ) (h : H ≤ H') :
    changeBudget X H R ≤ changeBudget X H' R := by
  unfold changeBudget
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add_right h 1))
    (Nat.mul_le_mul_right (2*X/R+1) (Nat.add_le_add_right (Nat.div_le_div_right h) 1))

theorem grid_anchor_bounds (X H i : ℕ) (hi : i ∈ range (X/H+1)) :
    X ≤ gridAnchor X H i ∧ gridAnchor X H i ≤ 2*X := by
  have hi' : i ≤ X/H := by have := mem_range.mp hi; omega
  have hm := (Nat.mul_le_mul_right H hi').trans (Nat.div_mul_le_self X H)
  unfold gridAnchor
  omega

theorem grid_changed_le (c : Channel) (X H R n : ℕ) (hH : 0 < H)
    (hR : 0 < R) (hR3 : R^3 ≤ X) (hn : X ≤ n) (hn' : n ≤ 2*X) :
    (changed c (gridAnchor X H (gridLabel X H n)) n).card ≤ changeBudget X H R := by
  obtain ⟨hi, ha, hs⟩ := grid_window X H n hH hn hn'
  have ha' := (grid_anchor_bounds X H ((n-X)/H) hi).1
  exact changed_le_budget c X (gridAnchor X H (gridLabel X H n)) n H R
    ha hn' hs.le hR (hR3.trans ha')

theorem globalBudget_nonneg (X D : ℕ) (hD : 1 ≤ D) : 0 ≤ globalBudget D (2*X+1) :=
  (sum_nonneg fun _ _ => sq_nonneg _).trans (reflected_compact_budget X D 0 hD (by omega))

/-- The grid no longer needs a pointwise freeze premise. The remaining
    numerical hypotheses concern only the main term, mass and scalar budget. -/
theorem grid_moving_energy (hGRH : PrimitiveGRH) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ (X D H R : ℕ) (c : Channel) (S : Finset ℕ)
      (lam M : ℝ), 256 ≤ X → 1 ≤ D → 4*(D:ℝ) ≤ Real.sqrt X →
      0 < H → 0 < R → R^3 ≤ X → 0 ≤ lam → 0 ≤ M →
      S ⊆ Icc X (2*X) → (∀ n ∈ Icc X (2*X), mass c n ≤ M) →
      (∀ n ∈ S, lam ≤ |Horizon.TwoChannels.residual singularSeries c n|) →
      (∀ n ∈ S, ‖((Horizon.TwoChannels.residual singularSeries c n : ℝ) : ℂ) -
        channelCorrelation c X n D‖ ≤ lam/4) →
      globalBudget D (2*X+1)*(changeBudget X H R : ℝ) ≤ (lam/4)^2 →
      (lam/2)^4*(S.card:ℝ)^4 ≤ ((X/H+1 : ℕ):ℝ)^3*
        (16*(globalBudget D (2*X+1)*M^2*(spectralBudget C X D*K)^2))*
        additiveEnergy (4*X+1) S := by
  obtain ⟨C,K,hC,hK,he⟩ := moving_window_energy hGRH
  refine ⟨C,K,hC,hK,?_⟩
  intro X D H R c S lam M hX hD hcut hH hR hR3 hlam hM hS hmass hlarge hmain hbudget
  have hs : S ⊆ range (2*X+1) := by
    intro n hn
    have := (mem_Icc.mp (hS hn)).2
    exact mem_range.mpr (by omega)
  have hl : ∀ n ∈ S, gridLabel X H n ∈ range (X/H+1) := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp (hS hn)
    exact (grid_window X H n hH h1 h2).1
  have ha : ∀ i ∈ range (X/H+1), gridAnchor X H i ≤ 2*X ∧ mass c (gridAnchor X H i) ≤ M := by
    intro i hi
    obtain ⟨h1,h2⟩ := grid_anchor_bounds X H i hi
    exact ⟨h2,hmass _ (mem_Icc.mpr ⟨h1,h2⟩)⟩
  have hf : ∀ n ∈ S, globalBudget D (2*X+1)*
      ((changed c (gridAnchor X H (gridLabel X H n)) n).card:ℝ) ≤ (lam/4)^2 := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp (hS hn)
    have hc := grid_changed_le c X H R n hH hR hR3 h1 h2
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (globalBudget_nonneg X D hD)).trans hbudget
  simpa only [card_range] using he X D c S (range (X/H+1)) (gridLabel X H)
    (gridAnchor X H) lam M hX hD hcut hlam hM hs hl ha hlarge hmain hf

end Horizon.GridFreeze
