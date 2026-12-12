import HorizonSingularSeries

/-!
Horizon T255 — corrected interface candidate, not kernel-checked in this environment.
The two-channel target below is a proposition, not a theorem already proved.
The imported file is pinned in README.md.  No upstream declarations are modified.
-/

open scoped BigOperators
open Finset

namespace Horizon.TwoChannels

/-- Integer central window: N/3 ≤ r ≤ 2N/3. -/
def central (N : ℕ) : Finset ℕ := Icc ((N + 2) / 3) ((2 * N) / 3)

/-- Distinct rough semiprimes, including prime squares. Strict threshold
    N^(1/3) < p is encoded by N < p^3. Ordering prevents double counting. -/
def roughSemi (N r : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ N < p^3 ∧ N < q^3 ∧ p*q = r

inductive Channel where
  | prime
  | semi
  deriving DecidableEq

def eligible (c : Channel) (N r : ℕ) : Prop :=
  match c with
  | .prime => r.Prime
  | .semi => roughSemi N r

noncomputable def population (c : Channel) (N : ℕ) : Finset ℕ := by
  classical
  exact (central N).filter (eligible c N)

noncomputable def mass (c : Channel) (N : ℕ) : ℝ := (population c N).card

noncomputable def theta (n : ℕ) : ℝ := if n.Prime then Real.log (n : ℝ) else 0

/-- One log weight on the reflected first prime, not a product of two logs. -/
noncomputable def signal (c : Channel) (N : ℕ) : ℝ :=
  ∑ r ∈ population c N, theta (N-r)

noncomputable def count (c : Channel) (N : ℕ) : ℕ := by
  classical
  exact ((population c N).filter (fun r => (N-r).Prime)).card

/-- A single shared singular-series function is used by both channels.
    Its identification with the Euler product must be proved separately. -/
noncomputable def residual (singular : ℕ → ℝ) (c : Channel) (N : ℕ) : ℝ :=
  signal c N - singular N * mass c N

/-- Both channels have the same fixed absolute error threshold on (X,2X]. -/
noncomputable def bad (singular : ℕ → ℝ) (A : ℝ) (c : Channel) (X : ℕ) : Finset ℕ := by
  classical
  exact (Ioc X (2*X)).filter (fun N => Even N ∧
    (X : ℝ) / (Real.log (X : ℝ))^A < |residual singular c N|)

noncomputable def badBoth (singular : ℕ → ℝ) (A : ℝ) (X : ℕ) : Finset ℕ := by
  classical
  exact bad singular A .prime X ∪ bad singular A .semi X

/-- Target T144-R3. No proof is provided here. The singular series is an explicit
    parameter to avoid silently accepting a wrongly normalized Euler product.
    Only instantiation by the classical singular series is the intended claim. -/
def QuantitativeTarget (singular : ℕ → ℝ) : Prop :=
  ∀ (A β : ℝ), 0 < A → 0 < β → β < 1/5 →
    ∃ (K : ℝ), 0 < K ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ((badBoth singular A X).card : ℝ) ≤
        K * Real.sqrt (X : ℝ) * Real.exp (-(Real.log (X : ℝ))^β)

/-- Intermediate target compatible with the upstream asymptotic conclusion. -/
def LittleOTarget (singular : ℕ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ((badBoth singular A X).card : ℝ) ≤ ε * Real.sqrt (X : ℝ)

/-- Exact signed identity; this is algebra, not the analytic estimate. -/
theorem signed_residual_identity (singular : ℕ → ℝ) (N : ℕ) :
    residual singular .semi N - residual singular .prime N =
      (signal .semi N - signal .prime N) -
        singular N * (mass .semi N - mass .prime N) := by
  unfold residual
  ring

/-- Union bound for the joint exceptional set. -/
theorem badBoth_card_le (singular : ℕ → ℝ) (A : ℝ) (X : ℕ) :
    (badBoth singular A X).card ≤
      (bad singular A .prime X).card + (bad singular A .semi X).card := by
  classical
  exact Finset.card_union_le _ _

def NormalizedLittleOTarget : Prop := LittleOTarget singularSeries

def NormalizedQuantitativeTarget : Prop := QuantitativeTarget singularSeries

end Horizon.TwoChannels
