/- SPDX-License-Identifier: Apache-2.0
T263-A: elementary divisor-tail bound. Candidate, not kernel checked.
No GRH, no external Goldbach repository dependency.
-/
import HorizonRamanujanTail

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Ramanujan

/-- Every reduced residue modulo m is reduced modulo d, with at most
m/d lifts per residue. Use the interval bound on [1,m) to avoid an
extra block. -/
theorem totient_le_quot_mul_totient {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hdiv : d ∣ m) : m.totient ≤ (m / d) * d.totient := by
  by_cases h1 : m = 1
  · have hdle := Nat.le_of_dvd hm hdiv
    have hd1 : d = 1 := by omega
    simp [h1, hd1]
  · have hmul : m / d * d = m := Nat.div_mul_cancel hdiv
    have hq : (m - 1) / d < m / d := by
      apply (Nat.div_lt_iff_lt_mul hd).2
      rw [hmul]
      omega
    have hq' : (m - 1) / d + 1 ≤ m / d := by omega
    have hm' : 1 + (m - 1) = m := by omega
    have hsubset : ((range m).filter (m.Coprime ·)) ⊆
        ((Ico 1 m).filter (d.Coprime ·)) := by
      intro x hx
      obtain ⟨hxlt, hcop⟩ := mem_filter.mp hx
      have hxlt' := mem_range.mp hxlt
      have hxpos : 1 ≤ x := by
        by_contra hn
        have hx0 : x = 0 := by omega
        subst x
        have heq : m = 1 := by simpa [Nat.Coprime] using hcop
        exact h1 heq
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hxpos, hxlt'⟩,
        Nat.Coprime.of_dvd_left hdiv hcop⟩
    calc
      m.totient = ((range m).filter (m.Coprime ·)).card := Nat.totient_eq_card_coprime m
      _ ≤ ((Ico 1 m).filter (d.Coprime ·)).card := card_le_card hsubset
      _ ≤ d.totient * ((m - 1) / d + 1) := by
        have hb := Nat.Ico_filter_coprime_le (a := d) 1 (m - 1) (Nat.ne_of_gt hd)
        rw [hm'] at hb
        exact hb
      _ ≤ (m / d) * d.totient := by
        rw [mul_comm (m / d) d.totient]
        exact Nat.mul_le_mul_left _ hq'

/-- Cross-multiplied version, avoiding division and casts. -/
theorem totient_cross_le {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hdiv : d ∣ m) : d * m.totient ≤ m * d.totient := by
  calc
    d * m.totient ≤ d * ((m / d) * d.totient) :=
      Nat.mul_le_mul_left _ (totient_le_quot_mul_totient hm hd hdiv)
    _ = (m / d * d) * d.totient := by ac_rfl
    _ = m * d.totient := by rw [Nat.div_mul_cancel hdiv]

/-- The elementary bound for a single omitted denominator, including D=0. -/
theorem reciprocal_totient_tail_le {m d D : ℕ} (hm : 0 < m)
    (hdiv : d ∣ m) (hD : D < d) :
    1 / (d.totient : ℝ) ≤ ((m : ℝ) / (m.totient : ℝ)) / ((D : ℝ) + 1) := by
  have hd : 0 < d := (Nat.zero_le D).trans_lt hD
  have hp : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hpm : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hDpos : 0 < (D : ℝ) + 1 := by positivity
  have hc : (D + 1) * m.totient ≤ m * d.totient :=
    (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hD)).trans (totient_cross_le hm hd hdiv)
  have hcR : ((D : ℝ) + 1) * (m.totient : ℝ) ≤ (m : ℝ) * (d.totient : ℝ) := by
    exact_mod_cast hc
  rw [div_div]
  apply (div_le_div_iff₀ hp (mul_pos hpm hDpos)).2
  simpa only [one_mul, mul_comm (m.totient : ℝ) ((D : ℝ) + 1)] using hcR

/-- The Möbius square never exceeds one. -/
theorem moebius_sq_le_one_real (d : ℕ) : (ArithmeticFunction.moebius d : ℝ)^2 ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> rw [h] <;> norm_num

/-- The tail is nonnegative. -/
theorem delta_nonneg (m D : ℕ) : 0 ≤ delta m D := by
  unfold delta
  exact sum_nonneg fun d _ => div_nonneg (sq_nonneg _) (by positivity)

/-- Exact bound with the number of omitted divisors. -/
theorem delta_le_tail_card (m D : ℕ) (hm : 0 < m) :
    delta m D ≤ ((tailDivisors m D).card : ℝ) *
      (((m : ℝ) / (m.totient : ℝ)) / ((D : ℝ) + 1)) := by
  let C : ℝ := ((m : ℝ) / (m.totient : ℝ)) / ((D : ℝ) + 1)
  unfold delta
  change (∑ d ∈ tailDivisors m D, (ArithmeticFunction.moebius d : ℝ)^2 / (d.totient : ℝ)) ≤
    ((tailDivisors m D).card : ℝ) * C
  calc
    _ ≤ ∑ d ∈ tailDivisors m D, C := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hdv, hlt⟩ := mem_filter.mp hd
      have hdpos : 0 < d := (Nat.zero_le D).trans_lt hlt
      have hp : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hdpos
      exact (div_le_div_of_nonneg_right (moebius_sq_le_one_real d) hp.le).trans
        (reciprocal_totient_tail_le hm (Nat.mem_divisors.mp hdv).1 hlt)
    _ = _ := by simp [nsmul_eq_mul]

/-- T263-A: uniform bound in terms of the divisor count τ(m). -/
theorem delta_le_divisor_card (m D : ℕ) (hm : 0 < m) :
    delta m D ≤ (m.divisors.card : ℝ) *
      (((m : ℝ) / (m.totient : ℝ)) / ((D : ℝ) + 1)) := by
  have hcard : (tailDivisors m D).card ≤ m.divisors.card :=
    card_le_card (filter_subset _ _)
  have hcardR : ((tailDivisors m D).card : ℝ) ≤ (m.divisors.card : ℝ) := by
    exact_mod_cast hcard
  exact (delta_le_tail_card m D hm).trans
    (mul_le_mul_of_nonneg_right hcardR (by positivity))

/-- Combine the already-certified Parseval identity with the new bound. -/
theorem divisorTail_mean_energy_le (m D : ℕ) (hm : 0 < m) :
    (∑ k ∈ range m, ‖divisorTail m D k‖^2) / (m : ℝ) ≤
      (m.divisors.card : ℝ) * (((m : ℝ) / (m.totient : ℝ)) / ((D : ℝ) + 1)) := by
  rw [divisorTail_mean_energy m D hm]
  exact delta_le_divisor_card m D hm

end Horizon.Ramanujan
