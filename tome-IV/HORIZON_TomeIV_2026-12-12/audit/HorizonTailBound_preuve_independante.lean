/- SPDX-License-Identifier: Apache-2.0
T263-A : majoration arithmétique de la queue des diviseurs.
Version écrite et compilée pendant l'audit (le module candidat n'était pas joint).
Noms et énoncés suivent le tableau de la note T263-A. -/
import HorizonRamanujanTail

open Finset
open scoped BigOperators
noncomputable section
namespace Horizon.Ramanujan

/-- φ(m)/m ≤ φ(d)/d pour d ∣ m, sous forme sans division (formule d'Euler sur ℚ). -/
theorem totient_cross_le {m d : ℕ} (hm : 0 < m) (hdiv : d ∣ m) :
    d * m.totient ≤ m * d.totient := by
  have hsub := Nat.primeFactors_mono hdiv hm.ne'
  have hf0 : ∀ p ∈ m.primeFactors, (0 : ℚ) ≤ 1 - (p : ℚ)⁻¹ := by
    intro p hp
    have h1 : (1 : ℚ) ≤ p := by exact_mod_cast Nat.pos_of_mem_primeFactors hp
    have := inv_le_one_of_one_le₀ h1
    linarith
  have hf1 : ∀ p ∈ m.primeFactors, 1 - (p : ℚ)⁻¹ ≤ 1 := by
    intro p _
    have : (0 : ℚ) ≤ (p : ℚ)⁻¹ := by positivity
    linarith
  have hprod : (∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹)) ≤
      ∏ p ∈ d.primeFactors, (1 - (p : ℚ)⁻¹) := by
    rw [← Finset.prod_sdiff hsub]
    have h1 : (∏ p ∈ m.primeFactors \ d.primeFactors, (1 - (p : ℚ)⁻¹)) ≤ 1 :=
      Finset.prod_le_one₀ (fun p hp => hf0 p (Finset.sdiff_subset hp))
        (fun p hp => hf1 p (Finset.sdiff_subset hp))
    have h2 : (0 : ℚ) ≤ ∏ p ∈ d.primeFactors, (1 - (p : ℚ)⁻¹) :=
      Finset.prod_nonneg (fun p hp => hf0 p (hsub hp))
    calc _ ≤ 1 * ∏ p ∈ d.primeFactors, (1 - (p : ℚ)⁻¹) := mul_le_mul_of_nonneg_right h1 h2
      _ = _ := one_mul _
  have key : ((d * m.totient : ℕ) : ℚ) ≤ ((m * d.totient : ℕ) : ℚ) := by
    push_cast
    rw [Nat.totient_eq_mul_prod_factors m, Nat.totient_eq_mul_prod_factors d]
    calc (d : ℚ) * (m * ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹))
        = ((d : ℚ) * m) * ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) := by ring
      _ ≤ ((d : ℚ) * m) * ∏ p ∈ d.primeFactors, (1 - (p : ℚ)⁻¹) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by ring
  exact_mod_cast key

/-- φ(m) ≤ (m/d)·φ(d) pour d ∣ m. -/
theorem totient_le_quot_mul_totient {m d : ℕ} (hm : 0 < m) (hdiv : d ∣ m) :
    m.totient ≤ (m / d) * d.totient := by
  have h := totient_cross_le hm hdiv
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdiv hm
  obtain ⟨e, rfl⟩ := hdiv
  rw [Nat.mul_div_cancel_left e hd]
  apply Nat.le_of_mul_le_mul_left _ hd
  calc d * (d * e).totient ≤ d * e * d.totient := h
    _ = d * (e * d.totient) := Nat.mul_assoc _ _ _

/-- Un terme de la queue : 1/φ(d) ≤ m/((D+1)φ(m)) dès que d ∣ m et d > D. -/
theorem reciprocal_totient_tail_le {m d D : ℕ} (hm : 0 < m) (hdiv : d ∣ m) (hD : D < d) :
    (1 : ℝ) / d.totient ≤ (m : ℝ) / (((D : ℝ) + 1) * m.totient) := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdiv hm
  have hφd : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hφm : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  rw [div_le_div_iff₀ hφd (by positivity)]
  have hc : (d : ℝ) * m.totient ≤ m * d.totient := by exact_mod_cast totient_cross_le hm hdiv
  have hD' : (D : ℝ) + 1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt hD
  calc 1 * (((D : ℝ) + 1) * m.totient) = ((D : ℝ) + 1) * m.totient := one_mul _
    _ ≤ (d : ℝ) * m.totient := mul_le_mul_of_nonneg_right hD' hφm.le
    _ ≤ _ := hc

theorem moebius_sq_le_one_real (d : ℕ) : (ArithmeticFunction.moebius d : ℝ)^2 ≤ 1 := by
  have h : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  exact (sq_le_one_iff_abs_le_one _).2 h

theorem delta_nonneg (m D : ℕ) : 0 ≤ delta m D := by
  unfold delta
  exact sum_nonneg fun d _ => by positivity

/-- Version fine : nombre de diviseurs omis. -/
theorem delta_le_tail_card (m D : ℕ) (hm : 0 < m) :
    delta m D ≤ ((tailDivisors m D).card : ℝ) * ((m : ℝ) / (((D : ℝ) + 1) * m.totient)) := by
  unfold delta
  calc (∑ d ∈ tailDivisors m D, (ArithmeticFunction.moebius d : ℝ)^2 / (d.totient : ℝ))
      ≤ ∑ _d ∈ tailDivisors m D, (m : ℝ) / (((D : ℝ) + 1) * m.totient) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hdv, hlt⟩ := mem_filter.mp hd
        have hdiv := (Nat.mem_divisors.mp hdv).1
        calc (ArithmeticFunction.moebius d : ℝ)^2 / (d.totient : ℝ)
            ≤ 1 / (d.totient : ℝ) :=
              div_le_div_of_nonneg_right (moebius_sq_le_one_real d) (Nat.cast_nonneg _)
          _ ≤ _ := reciprocal_totient_tail_le hm hdiv hlt
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Version uniforme : τ(m) = #diviseurs de m. -/
theorem delta_le_divisor_card (m D : ℕ) (hm : 0 < m) :
    delta m D ≤ (m.divisors.card : ℝ) * ((m : ℝ) / (((D : ℝ) + 1) * m.totient)) := by
  apply (delta_le_tail_card m D hm).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (filter_subset _ _)

/-- Application à l'énergie moyenne exacte de T262-R. -/
theorem divisorTail_mean_energy_le (m D : ℕ) (hm : 0 < m) :
    (∑ k ∈ range m, ‖divisorTail m D k‖^2) / (m : ℝ) ≤
      (m.divisors.card : ℝ) * ((m : ℝ) / (((D : ℝ) + 1) * m.totient)) := by
  rw [divisorTail_mean_energy m D hm]
  exact delta_le_divisor_card m D hm

end Horizon.Ramanujan
