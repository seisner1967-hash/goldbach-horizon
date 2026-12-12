/- SPDX-License-Identifier: Apache-2.0
T263-E ter: divisor growth and a uniform bound on the omitted tail.
Candidate only; no new analytic hypotheses.
-/
import HorizonFourWindowPrefix
import Mathlib.NumberTheory.ArithmeticFunction.Misc

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Ramanujan

/-- Elementary exponential majorant, including e=0. -/
theorem exponent_succ_le_two_pow (e : ℕ) : e+1 ≤ 2^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    omega

/-- For large primes no multiplicative loss is necessary. -/
theorem divisor_factor_large (k p e : ℕ) (hp : 2^k ≤ p) :
    (e+1)^k ≤ p^e := by
  calc
    (e+1)^k ≤ (2^e)^k := Nat.pow_le_pow_left (exponent_succ_le_two_pow e) k
    _ = (2^k)^e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm e k]
    _ ≤ p^e := Nat.pow_le_pow_left hp e

/-- A uniform loss for each small prime, using quotient/remainder, not real powers. -/
theorem divisor_factor_small (k p e : ℕ) (hk : 0 < k) (hp : 2 ≤ p) :
    (e+1)^k ≤ k^k*p^e := by
  have hmod := Nat.mod_lt e hk
  have hde : k*(e/k)+e%k = e := by
    first | exact Nat.div_add_mod e k | simpa [Nat.mul_comm] using Nat.div_add_mod e k
  have h1 : e+1 ≤ k*(e/k+1) := by
    rw [Nat.mul_add, mul_one]
    omega
  have h2 : k*(e/k) ≤ e := by omega
  calc
    (e+1)^k ≤ (k*(e/k+1))^k := Nat.pow_le_pow_left h1 k
    _ = k^k*(e/k+1)^k := by rw [mul_pow]
    _ ≤ k^k*(2^(e/k))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (exponent_succ_le_two_pow (e/k)) k)
    _ = k^k*2^(k*(e/k)) := by rw [← pow_mul, Nat.mul_comm (e/k) k]
    _ ≤ k^k*2^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h2)
    _ ≤ k^k*p^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp e)

/-- Explicit constant; no attempt to optimize it. -/
def divisorGrowthConstant (k : ℕ) : ℕ := (k^k)^(2^k)

/-- Integer-power form of the classical divisor bound. -/
theorem divisor_card_pow_le (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    m.divisors.card^k ≤ divisorGrowthConstant k*m := by
  let P := m.primeFactors
  let c : ℕ → ℕ := fun p => if p < 2^k then k^k else 1
  have hC : (∏ p ∈ P, c p) ≤ divisorGrowthConstant k := by
    have hsub : P.filter (fun p => p < 2^k) ⊆ range (2^k) := by
      intro p hp
      exact mem_range.mpr (mem_filter.mp hp).2
    have hc : (P.filter (fun p => p < 2^k)).card ≤ 2^k := by
      simpa using card_le_card hsub
    calc
      (∏ p ∈ P, c p) = ∏ _p ∈ P.filter (fun p => p < 2^k), k^k := by
        rw [Finset.prod_filter] <;> rfl
      _ = (k^k)^((P.filter (fun p => p < 2^k)).card) := by rw [prod_const]
      _ ≤ divisorGrowthConstant k := Nat.pow_le_pow_right (Nat.pow_pos hk) hc
  have hf : ∀ p ∈ P, (m.factorization p+1)^k ≤ c p*p^(m.factorization p) := by
    intro p hp
    by_cases h : p < 2^k
    · simpa [c, h] using divisor_factor_small k p (m.factorization p) hk
        (Nat.prime_of_mem_primeFactors hp).two_le
    · simpa [c, h] using divisor_factor_large k p (m.factorization p) (Nat.le_of_not_gt h)
  have hfac : (∏ p ∈ P, p^(m.factorization p)) = m :=
    (Nat.prod_primeFactors_pow_factorization hm.ne').symm
  calc
    m.divisors.card^k = ∏ p ∈ P, (m.factorization p+1)^k := by
      rw [Nat.card_divisors hm.ne', ← Finset.prod_pow]
    _ ≤ ∏ p ∈ P, c p*p^(m.factorization p) := by
      exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) hf
    _ = (∏ p ∈ P, c p)*m := by rw [Finset.prod_mul_distrib, hfac]
    _ ≤ divisorGrowthConstant k*m := Nat.mul_le_mul_right _ hC

/-- The Euler identity already certified in T263-B makes a separate
asymptotic totient estimate unnecessary. -/
theorem ratio_totient_le_divisor_card (m : ℕ) (hm : 0 < m) :
    (m : ℝ)/(m.totient : ℝ) ≤ (m.divisors.card : ℝ) := by
  rw [← sum_moebius_sq_div_totient m]
  calc
    _ ≤ ∑ _d ∈ m.divisors, (1 : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hdp : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm
      have ht : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hdp
      have htN : 1 ≤ d.totient := Nat.totient_pos.mpr hdp
      have ht1 : (1 : ℝ) ≤ d.totient := by exact_mod_cast htN
      apply (div_le_iff₀ ht).2
      simpa only [one_mul] using (moebius_sq_le_one_real d).trans ht1
    _ = _ := by simp

/-- Uniform elementary bound for the omitted divisor tail. -/
theorem delta_le_divisor_card_sq (m D : ℕ) (hm : 0 < m) :
    delta m D ≤ (m.divisors.card : ℝ)^2/((D : ℝ)+1) := by
  calc
    _ ≤ (m.divisors.card : ℝ)*(((m : ℝ)/(m.totient : ℝ))/((D : ℝ)+1)) :=
      delta_le_divisor_card m D hm
    _ ≤ (m.divisors.card : ℝ)*((m.divisors.card : ℝ)/((D : ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (ratio_totient_le_divisor_card m hm) (by positivity)) (by positivity)
    _ = _ := by ring

/-- Raccord without real powers: taking k-th roots in the paper proof
gives delta ≤ C(2k)^(1/k) m^(1/k)/(D+1). -/
theorem delta_scaled_pow_le (m D k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    (((D : ℝ)+1)*delta m D)^k ≤ (divisorGrowthConstant (2*k) : ℝ)*(m : ℝ) := by
  have hD : 0 < (D : ℝ)+1 := by positivity
  have h1 : ((D : ℝ)+1)*delta m D ≤ (m.divisors.card : ℝ)^2 := by
    have h := (le_div_iff₀ hD).mp (delta_le_divisor_card_sq m D hm)
    simpa only [mul_comm] using h
  have h2 : 0 ≤ ((D : ℝ)+1)*delta m D :=
    mul_nonneg hD.le (delta_nonneg m D)
  calc
    _ ≤ ((m.divisors.card : ℝ)^2)^k := pow_le_pow_left₀ h2 h1 k
    _ = (m.divisors.card : ℝ)^(2*k) := by rw [pow_mul]
    _ ≤ _ := by exact_mod_cast divisor_card_pow_le m (2*k) hm (by omega)

end Horizon.Ramanujan
