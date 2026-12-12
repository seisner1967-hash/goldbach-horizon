import Mathlib

open Finset
open scoped BigOperators
namespace Horizon.TwoChannels

/-- Explicit twin-prime constant, indexed by natural numbers. -/
noncomputable def twinConstant : ℝ := by
  classical
  exact ∏' p : ℕ, if p.Prime ∧ 2 < p then
    1 - 1 / ((p : ℝ) - 1)^2 else 1

/-- The intended classical Goldbach series, including the factor at 2.
    The arithmetic identification and convergence are separate obligations. -/
noncomputable def singularSeries (N : ℕ) : ℝ := by
  classical
  exact 2 * twinConstant * ∏ p ∈ N.divisors.filter (fun p => p.Prime ∧ 2 < p),
    ((p : ℝ) - 1) / ((p : ℝ) - 2)

end Horizon.TwoChannels
