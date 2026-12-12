/- SPDX-License-Identifier: Apache-2.0
HORIZON T264-B bis: exact expansion of the damped rational model.
Candidate, not compiled in the author environment. -/
import HorizonFullModelNorm
import HorizonSchwartzTransfer
import Mathlib.Analysis.SpecificLimits.Normed
open Finset Complex
open scoped BigOperators Classical
noncomputable section
namespace Horizon.DampedModel
open Horizon.Frequency Horizon.Fourier Horizon.Ramanujan

theorem phase_nat_mul (n : ℕ) (t : ℝ) : phase ((n : ℝ)*t) = phase t^n := by
  induction n with
  | zero => simp [phase]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, phase_add, ih, pow_succ]

theorem wave_phase (d a n : ℕ) : wave d a n = phase ((n : ℝ)*((a : ℝ)/(d : ℝ))) := by
  rw [wave_exp, phase]
  congr 1
  push_cast
  ring

/-- Finite superposition of absolutely convergent geometric series. -/
theorem finite_geom_hasSum {ι : Type*} (S : Finset ι) (c z : ι → ℂ)
    (hz : ∀ i ∈ S, ‖z i‖ < 1) :
    HasSum (fun n : ℕ => ∑ i ∈ S, c i*(z i)^n)
      (∑ i ∈ S, c i*(1-z i)⁻¹) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hfirst := (hasSum_geometric_of_norm_lt_one (hz i (mem_insert_self i S))).mul_left (c i)
    have hrest := ih (fun j hj => hz j (mem_insert_of_mem hj))
    simpa only [sum_insert hi] using hfirst.add hrest

/-- Exact expansion, including n=0 and the d=1 term. -/
theorem fullModel_damped_hasSum (D : ℕ) (r alpha : ℝ) (hr : |r| < 1) :
    HasSum (fun n : ℕ => fullModel D n*(r : ℂ)^n*phase ((n : ℝ)*alpha))
      (∑ p ∈ fullPairs D, moebiusWeight p.1 *
        (1-(r : ℂ)*phase (alpha+(p.2 : ℝ)/(p.1 : ℝ)))⁻¹) := by
  have h := finite_geom_hasSum (fullPairs D) (fun p => moebiusWeight p.1)
    (fun p => (r : ℂ)*phase (alpha+(p.2 : ℝ)/(p.1 : ℝ))) (by
      intro p hp
      rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, phase_norm, mul_one])
  convert h using 1
  funext n
  rw [fullModel_expansion, sum_mul, sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [wave_phase, phase_nat_mul n ((p.2 : ℝ)/(p.1 : ℝ)), phase_nat_mul n alpha, phase_add]
  simp only [mul_pow]
  ring

theorem fullModel_damped_tsum (D : ℕ) (r alpha : ℝ) (hr : |r| < 1) :
    (∑' n : ℕ, fullModel D n*(r : ℂ)^n*phase ((n : ℝ)*alpha)) =
      ∑ p ∈ fullPairs D, moebiusWeight p.1 *
        (1-(r : ℂ)*phase (alpha+(p.2 : ℝ)/(p.1 : ℝ)))⁻¹ :=
  (fullModel_damped_hasSum D r alpha hr).tsum_eq

end Horizon.DampedModel
