import HorizonSingularSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! T262/T265 normalization obligations, candidate, not kernel checked. -/
namespace Horizon.TwoChannels

noncomputable def twinLoss (p : ℕ) : ℝ := by
  classical
  exact if p.Prime ∧ 2 < p then 1 / ((p : ℝ)-1)^2 else 0

theorem twinLoss_nonneg (p : ℕ) : 0 ≤ twinLoss p := by
  classical
  unfold twinLoss
  split <;> positivity

theorem twinLoss_le (p : ℕ) : twinLoss p ≤ 4 * (1 / (p : ℝ)^2) := by
  classical
  unfold twinLoss
  split
  · rename_i hp
    have hpr : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ)-1 := by linarith
    have hsq : (p : ℝ)^2 ≤ 4*((p : ℝ)-1)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ (p : ℝ)-2 by linarith) (show 0 ≤ 3*(p : ℝ)-2 by linarith)]
    rw [show 4*(1/(p : ℝ)^2)=4/(p : ℝ)^2 by ring]
    exact (div_le_div_iff₀ (by positivity : 0 < ((p : ℝ)-1)^2) (by positivity : 0 < (p : ℝ)^2)).2 (by linarith)
  · positivity

theorem twinLoss_summable : Summable twinLoss := by
  have hs : Summable (fun p : ℕ => 1 / (p : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))
  exact Summable.of_nonneg_of_le twinLoss_nonneg twinLoss_le (hs.mul_left 4)

theorem twin_factors_multipliable : Multipliable (fun p : ℕ =>
    if p.Prime ∧ 2 < p then (1 : ℝ) - 1 / ((p : ℝ)-1)^2 else 1) := by
  classical
  have hs := Real.multipliable_one_add_of_summable twinLoss_summable.neg
  convert hs using 1
  ext p
  unfold twinLoss
  split_ifs <;> ring


open Finset Filter
open scoped BigOperators Topology

noncomputable def allFactor (p : ℕ) : ℝ :=
  if 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1

theorem allFactor_nonneg (p : ℕ) : 0 ≤ allFactor p := by
  unfold allFactor
  split_ifs with hp
  · have hp' : (2 : ℝ) < p := by exact_mod_cast hp
    have hsq : 1 ≤ ((p : ℝ)-1)^2 := by nlinarith
    have hpos : 0 < ((p : ℝ)-1)^2 := by linarith
    exact sub_nonneg.mpr ((div_le_iff₀ hpos).mpr (by simpa using hsq))
  · norm_num

theorem allFactor_le_twin (p : ℕ) : allFactor p ≤
    (if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1) := by
  unfold allFactor
  have hx : 0 ≤ 1 / ((p : ℝ)-1)^2 := by positivity
  split_ifs <;> first | exact le_rfl | linarith | (exfalso; omega)

/-- Product over 0,…,n+2, i.e. nontrivial factors from 3 to n+2. -/
theorem allFactor_telescopes (n : ℕ) :
    (∏ p ∈ range (n+3), allFactor p) =
      ((n : ℝ)+2)/(2*((n : ℝ)+1)) := by
  induction n with
  | zero => norm_num [allFactor, Finset.prod_range_succ]
  | succ n ih =>
    rw [show n.succ+3 = (n+3)+1 by omega, Finset.prod_range_succ, ih]
    unfold allFactor
    rw [if_pos (by omega : 2 < n+3)]
    push_cast
    rw [show (n : ℝ) + 3 - 1 = (n : ℝ) + 2 by ring]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

theorem twin_partial_ge_half (n : ℕ) :
    (1/2 : ℝ) ≤ ∏ p ∈ range (n+3),
      if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1 := by
  calc
    (1/2 : ℝ) ≤ ((n : ℝ)+2)/(2*((n : ℝ)+1)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith
    _ = ∏ p ∈ range (n+3), allFactor p := (allFactor_telescopes n).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun p _ => allFactor_nonneg p)
      (fun p _ => allFactor_le_twin p)

theorem twin_hasProd : HasProd (fun p : ℕ =>
    if p.Prime ∧ 2 < p then (1 : ℝ) - 1 / ((p : ℝ)-1)^2 else 1) twinConstant := by
  unfold twinConstant
  exact twin_factors_multipliable.hasProd

theorem twinConstant_ge_half : (1/2 : ℝ) ≤ twinConstant := by
  apply ge_of_tendsto twin_hasProd.tendsto_prod_nat
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  simpa only [Nat.sub_add_cancel hn] using twin_partial_ge_half (n-3)

theorem singularSeries_ge_one (N : ℕ) : (1 : ℝ) ≤ singularSeries N := by
  classical
  have hp : (1 : ℝ) ≤ ∏ p ∈ N.divisors.filter (fun p => p.Prime ∧ 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2) := by
    apply Finset.one_le_prod₀
    intro p hp
    have h : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  unfold singularSeries
  have hc := twinConstant_ge_half
  calc
    (1 : ℝ) = 1 * 1 := by ring
    _ ≤ _ := mul_le_mul (by linarith : (1 : ℝ) ≤ 2*twinConstant) hp (by norm_num) (by linarith)

end Horizon.TwoChannels
