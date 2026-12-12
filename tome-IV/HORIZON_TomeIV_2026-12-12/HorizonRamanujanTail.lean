/- SPDX-License-Identifier: Apache-2.0
T262-R: exact Ramanujan tail energy. New proof candidate, NOT compiled.
The wave_exp proof is reproduced from AuditCheck.lean in the supplied
Horizon_Jalon_Mathlib_compile.zip, with a namespaced declaration.
-/
import HorizonRamanujan

open Finset Complex Real
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Ramanujan
open Horizon.Fourier

/-- The audited character agrees with the usual exponential. -/
theorem wave_exp (d a k : ℕ) :
    wave d a k = Complex.exp (2 * π * I * (((k : ℝ) * a / d : ℝ) : ℂ)) := by
  by_cases hd : d = 0
  · subst hd; simp [wave]
  · haveI : NeZero d := ⟨hd⟩
    rw [wave_std, show ((a : ZMod d) * (k : ZMod d)) = (((a * k : ℕ) : ℤ) : ZMod d) by push_cast; ring,
      ZMod.stdAddChar_coe]
    congr 1; push_cast; field_simp

/-- Rescale a reduced frequency from a divisor to the full modulus. -/
theorem wave_rescale {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hdiv : d ∣ m)
    (a k : ℕ) : wave m ((m/d)*a) k = wave d a k := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hmul : (m : ℝ) = ((m/d : ℕ) : ℝ) * (d : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hdiv).symm
  have hphase : (k : ℝ) * (((m/d)*a : ℕ) : ℝ) / m = (k : ℝ) * a / d := by
    push_cast
    apply (div_eq_div_iff hm0 hd0).2
    rw [hmul]
    ring
  rw [wave_exp m ((m/d)*a) k, wave_exp d a k, hphase]

/-- Numerators in [0,d), including a=0 when d=1. -/
def reducedNumerators (d : ℕ) : Finset ℕ := (range d).filter (d.Coprime ·)

theorem reducedNumerators_card (d : ℕ) : (reducedNumerators d).card = d.totient := by
  exact (Nat.totient_eq_card_coprime d).symm

/-- Complex Ramanujan sum, with the conventional additive character. -/
def ramanujan (d k : ℕ) : ℂ := ∑ a ∈ reducedNumerators d, wave d a k

/-- A finite family of divisor/numerator pairs. -/
def ramPairs (m : ℕ) (B : Finset ℕ) : Finset (ℕ × ℕ) :=
  (B ×ˢ range m).filter (fun p => p.2 < p.1 ∧ p.1.Coprime p.2)

theorem mem_ramPairs {m : ℕ} (hm : 0 < m) {B : Finset ℕ}
    (hB : ∀ d ∈ B, 0 < d ∧ d ∣ m) (p : ℕ × ℕ) :
    p ∈ ramPairs m B ↔ p.1 ∈ B ∧ p.2 ∈ reducedNumerators p.1 := by
  simp only [ramPairs, reducedNumerators, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨hb, _⟩, ha, hc⟩
    exact ⟨hb, ha, hc⟩
  · rintro ⟨hb, ha, hc⟩
    exact ⟨⟨hb, ha.trans_le (Nat.le_of_dvd hm (hB p.1 hb).2)⟩, ha, hc⟩

/-- Arbitrary complex weights, grouped by denominator. -/
theorem weighted_ramanujan_energy (m : ℕ) (hm : 0 < m) (B : Finset ℕ)
    (hB : ∀ d ∈ B, 0 < d ∧ d ∣ m) (w : ℕ → ℂ) :
    (∑ k ∈ range m, ‖∑ d ∈ B, w d * ramanujan d k‖^2) =
      (m : ℝ) * ∑ d ∈ B, (d.totient : ℝ) * ‖w d‖^2 := by
  classical
  let A := ramPairs m B
  have hmem (p : ℕ × ℕ) : p ∈ A ↔ p.1 ∈ B ∧ p.2 ∈ reducedNumerators p.1 :=
    mem_ramPairs hm hB p
  have hA : ∀ p ∈ A, 0 < p.1 ∧ p.1 ∣ m ∧ p.2 < p.1 ∧ p.2.Coprime p.1 := by
    intro p hp
    obtain ⟨hb, ha⟩ := (hmem p).mp hp
    have ha' : p.2 < p.1 ∧ p.1.Coprime p.2 := by
      simpa only [reducedNumerators, mem_filter, mem_range] using ha
    exact ⟨(hB p.1 hb).1, (hB p.1 hb).2, ha'.1, ha'.2.symm⟩
  have hsum (k : ℕ) : (∑ p ∈ A, w p.1 * wave m ((m/p.1)*p.2) k) =
      ∑ d ∈ B, w d * ramanujan d k := by
    rw [Finset.sum_finset_product A B reducedNumerators hmem]
    apply sum_congr rfl
    intro d hd
    rw [ramanujan, Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    rw [wave_rescale hm (hB d hd).1 (hB d hd).2]
  have henergy : (∑ p ∈ A, ‖w p.1‖^2) =
      ∑ d ∈ B, (d.totient : ℝ) * ‖w d‖^2 := by
    rw [Finset.sum_finset_product A B reducedNumerators hmem]
    apply sum_congr rfl
    intro d _
    simp only [sum_const, nsmul_eq_mul, reducedNumerators_card]
  simpa only [hsum, henergy] using divisor_pair_parseval m hm A (fun p => w p.1) hA

/-- The omitted divisors. No squarefree filter is required: μ vanishes otherwise. -/
def tailDivisors (m D : ℕ) : Finset ℕ := m.divisors.filter (fun d => D < d)

def moebiusWeight (d : ℕ) : ℂ :=
  Complex.ofReal ((ArithmeticFunction.moebius d : ℝ) / (d.totient : ℝ))

def divisorTail (m D k : ℕ) : ℂ :=
  ∑ d ∈ tailDivisors m D, moebiusWeight d * ramanujan d k

def delta (m D : ℕ) : ℝ :=
  ∑ d ∈ tailDivisors m D, (ArithmeticFunction.moebius d : ℝ)^2 / (d.totient : ℝ)

theorem moebiusWeight_energy {d : ℕ} (hd : 0 < d) :
    (d.totient : ℝ) * ‖moebiusWeight d‖^2 =
      (ArithmeticFunction.moebius d : ℝ)^2 / (d.totient : ℝ) := by
  have hφ : (d.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr hd))
  rw [moebiusWeight, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp <;> ring

/-- T262-R, unnormalized: exact energy of the omitted Ramanujan model. -/
theorem divisorTail_energy (m D : ℕ) (hm : 0 < m) :
    (∑ k ∈ range m, ‖divisorTail m D k‖^2) = (m : ℝ) * delta m D := by
  have hB : ∀ d ∈ tailDivisors m D, 0 < d ∧ d ∣ m := by
    intro d hd
    obtain ⟨hdv, hlt⟩ := mem_filter.mp hd
    exact ⟨(Nat.zero_le D).trans_lt hlt, (Nat.mem_divisors.mp hdv).1⟩
  unfold divisorTail delta
  rw [weighted_ramanujan_energy m hm (tailDivisors m D) hB moebiusWeight]
  congr 1
  exact sum_congr rfl fun d hd => moebiusWeight_energy (hB d hd).1

/-- T262-R, normalized: exact identity required by the prefix lemma. -/
theorem divisorTail_mean_energy (m D : ℕ) (hm : 0 < m) :
    (∑ k ∈ range m, ‖divisorTail m D k‖^2) / (m : ℝ) = delta m D := by
  rw [divisorTail_energy m D hm]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  field_simp

end Horizon.Ramanujan
