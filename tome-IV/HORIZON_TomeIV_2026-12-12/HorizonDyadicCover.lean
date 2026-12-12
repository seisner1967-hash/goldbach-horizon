/- SPDX-License-Identifier: Apache-2.0
T263-E: exact cover of integer starts with four dyadic intervals.
Candidate, not compiled here. -/
import HorizonPrefixAssembly
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Ramanujan
open Horizon.Prachar

def fourScales (X : ℕ) : Finset ℕ := {X/8, X/4, X/2, X}

theorem dyadic_cover_start (X x : ℕ) (hx : X/8 ≤ x) (hx' : x ≤ 2*X) :
    ∃ Y ∈ fourScales X, x ∈ Icc Y (2*Y) := by
  by_cases h1 : x ≤ 2*(X/8)
  · exact ⟨X/8, by simp [fourScales], mem_Icc.mpr ⟨hx,h1⟩⟩
  by_cases h2 : x ≤ 2*(X/4)
  · exact ⟨X/4, by simp [fourScales], mem_Icc.mpr ⟨by omega,h2⟩⟩
  by_cases h3 : x ≤ 2*(X/2)
  · exact ⟨X/2, by simp [fourScales], mem_Icc.mpr ⟨by omega,h3⟩⟩
  exact ⟨X, by simp [fourScales], mem_Icc.mpr ⟨by omega,hx'⟩⟩

/-- Finite dyadic cover for any nonnegative energy density. -/
theorem four_window_energy_le (X : ℕ) (S : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hS : ∀ x ∈ S, X/8 ≤ x ∧ x ≤ 2*X) :
    (∑ x ∈ S, g x) ≤ ∑ Y ∈ fourScales X, ∑ x ∈ Icc Y (2*Y), g x := by
  have hsub : S ⊆ range (2*X+1) := fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hS x hx).2)
  have hi : ∀ Y ∈ fourScales X, Icc Y (2*Y) ⊆ range (2*X+1) := by
    intro Y hY x hx
    have hYX : Y ≤ X := by
      simp only [fourScales, mem_insert, mem_singleton] at hY
      rcases hY with h|h|h|h <;> omega
    exact mem_range.mpr (by have := (mem_Icc.mp hx).2; omega)
  calc
    _ ≤ ∑ x ∈ S, ∑ Y ∈ fourScales X, if x ∈ Icc Y (2*Y) then g x else 0 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨Y,hY,hxY⟩ := dyadic_cover_start X x (hS x hx).1 (hS x hx).2
      have hh := Finset.single_le_sum (f := fun Y => if x ∈ Icc Y (2*Y) then g x else 0)
        (fun i _ => by split_ifs <;> simp [hg]) hY
      simpa only [if_pos hxY] using hh
    _ ≤ ∑ x ∈ range (2*X+1), ∑ Y ∈ fourScales X,
        if x ∈ Icc Y (2*Y) then g x else 0 := by
      exact sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ =>
        sum_nonneg fun Y _ => by split_ifs <;> simp [hg])
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro Y hY
      rw [← sum_filter]
      congr 1
      ext x
      simp only [mem_filter]
      exact ⟨And.right, fun hx => ⟨hi Y hY hx,hx⟩⟩

/-- Reduced-start budget on all four windows, directly from the Prachar statement. -/
theorem reduced_energy_four_windows (h : PracharReducedPrefix) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m X J : ℕ) [NeZero m], 1 ≤ J → 3*m*J ≤ X/8 →
      ∀ (S : Finset ℕ), (∀ x ∈ S, X/8 ≤ x ∧ x ≤ 2*X) →
      (∑ x ∈ S.filter (m.Coprime ·), (prefixError m J x)^2) ≤
        ∑ Y ∈ fourScales X, C*(Y : ℝ)*(J : ℝ)*(1+Real.log (Y : ℝ))^4 := by
  obtain ⟨C,hC,hvar⟩ := h
  refine ⟨C,hC,?_⟩
  intro m X J _ hJ hstep S hS
  let g : ℕ → ℝ := fun x => if m.Coprime x then (prefixError m J x)^2 else 0
  have hg : ∀ x, 0 ≤ g x := by intro x; dsimp [g]; split_ifs <;> positivity
  rw [sum_filter]
  change (∑ x ∈ S, g x) ≤ _
  apply (four_window_energy_le X S g hg hS).trans
  apply sum_le_sum
  intro Y hY
  have hYX : X/8 ≤ Y := by
    simp only [fourScales, mem_insert, mem_singleton] at hY
    rcases hY with h|h|h|h <;> omega
  dsimp only [g]
  rw [← sum_filter]
  exact (reduced_energy_le_classes m Y J _ (fun _ hx => hx)).trans (hvar m Y J hJ (hstep.trans hYX))

end Horizon.Ramanujan
