/- SPDX-License-Identifier: Apache-2.0
T263-B1. Mathlib-only candidate; not compiled in the delivery environment.
Uses the certified T262-R frequency pairing, not the GRH repository. -/
import HorizonTailBound
open Finset Complex
open scoped BigOperators Classical ComplexConjugate
noncomputable section
namespace Horizon.Ramanujan
open Horizon.Fourier

/-- All reduced pairs of divisors exhaust the m frequencies. -/
theorem all_pairs_frequency_image (m : ℕ) (hm : 0 < m) :
    (ramPairs m m.divisors).image (fun p => (m/p.1)*p.2) = range m := by
  classical
  let A := ramPairs m m.divisors
  let b : ℕ × ℕ → ℕ := fun p => (m/p.1)*p.2
  have hB : ∀ d ∈ m.divisors, 0 < d ∧ d ∣ m := by
    intro d hd
    exact ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm, (Nat.mem_divisors.mp hd).1⟩
  have hmem (p : ℕ × ℕ) : p ∈ A ↔ p.1 ∈ m.divisors ∧ p.2 ∈ reducedNumerators p.1 :=
    mem_ramPairs hm hB p
  have hA : ∀ p ∈ A, 0 < p.1 ∧ p.1 ∣ m ∧ p.2 < p.1 ∧ p.2.Coprime p.1 := by
    intro p hp
    obtain ⟨hd,ha⟩ := (hmem p).mp hp
    have ha' : p.2 < p.1 ∧ p.1.Coprime p.2 := by
      simpa only [reducedNumerators, mem_filter, mem_range] using ha
    exact ⟨(hB _ hd).1,(hB _ hd).2,ha'.1,ha'.2.symm⟩
  have hs : A.image b ⊆ range m := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    obtain ⟨hd,hdiv,ha,hc⟩ := hA p hp
    have he : m/p.1*p.1 = m := Nat.div_mul_cancel hdiv
    have ht : 0 < m/p.1 := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at he
      omega
    exact mem_range.mpr ((Nat.mul_lt_mul_of_pos_left ha ht).trans_eq he)
  have hi : Set.InjOn b (A : Set (ℕ × ℕ)) := by
    intro p hp t ht hpt
    obtain ⟨hd,hdiv,ha,hc⟩ := hA p hp
    obtain ⟨he,hediv,hz,hcz⟩ := hA t ht
    have hp' : m/p.1*p.1 = m := Nat.div_mul_cancel hdiv
    have ht' : m/t.1*t.1 = m := Nat.div_mul_cancel hediv
    have hpos : 0 < m/p.1 := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hp'
      omega
    have hh := frequency_injective hpos hc hcz (hp'.trans ht'.symm) hpt
    exact Prod.ext hh.2.2 hh.2.1
  have hcard : A.card = m := by
    calc
      A.card = ∑ p ∈ A, (1 : ℕ) := by simp
      _ = ∑ d ∈ m.divisors, ∑ a ∈ reducedNumerators d, (1 : ℕ) := by
        rw [Finset.sum_finset_product A m.divisors reducedNumerators hmem]
      _ = ∑ d ∈ m.divisors, d.totient := by simp [reducedNumerators_card]
      _ = m := Nat.sum_totient m
  apply Finset.eq_of_subset_of_card_le hs
  rw [Finset.card_image_of_injOn hi, hcard, card_range]

/-- Character sum over the full modulus. -/
theorem full_wave_sum (m x : ℕ) (hm : 0 < m) :
    (∑ a ∈ range m, wave m a x) = if m ∣ x then (m : ℂ) else 0 := by
  letI : NeZero m := ⟨hm.ne'⟩
  have ha : x % m < m := Nat.mod_lt _ hm
  have hb : 0 < m := hm
  have hpoint (a : ℕ) : wave m a x = wave m (x % m) a * conj (wave m 0 a) := by
    simp only [wave_std, ZMod.natCast_mod, Nat.cast_zero, mul_zero, one_mul,
      AddChar.map_zero_eq_one, map_one, mul_one, mul_comm]
  simp_rw [hpoint]
  rw [wave_orthogonal hm ha hb]
  by_cases h : m ∣ x
  · simp [h, Nat.mod_eq_zero_of_dvd h]
  · have hn : x % m ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
    simp [h, hn]

/-- Sum of Ramanujan rows over all divisors. -/
theorem ramanujan_divisor_sum (m x : ℕ) (hm : 0 < m) :
    (∑ d ∈ m.divisors, ramanujan d x) = if m ∣ x then (m : ℂ) else 0 := by
  classical
  let A := ramPairs m m.divisors
  let b : ℕ × ℕ → ℕ := fun p => (m/p.1)*p.2
  have hB : ∀ d ∈ m.divisors, 0 < d ∧ d ∣ m := by
    intro d hd
    exact ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm,(Nat.mem_divisors.mp hd).1⟩
  have hmem (p : ℕ × ℕ) : p ∈ A ↔ p.1 ∈ m.divisors ∧ p.2 ∈ reducedNumerators p.1 :=
    mem_ramPairs hm hB p
  have him : A.image b = range m := all_pairs_frequency_image m hm
  have hcard : A.card = m := by
    calc
      A.card = ∑ p ∈ A, (1 : ℕ) := by simp
      _ = ∑ d ∈ m.divisors, ∑ a ∈ reducedNumerators d, (1 : ℕ) := by
        rw [Finset.sum_finset_product A m.divisors reducedNumerators hmem]
      _ = ∑ d ∈ m.divisors, d.totient := by simp [reducedNumerators_card]
      _ = m := Nat.sum_totient m
  have hi : Set.InjOn b (A : Set (ℕ × ℕ)) := by
    apply Finset.card_image_iff.mp
    rw [him, card_range, hcard]
  calc
    _ = ∑ p ∈ A, wave m (b p) x := by
      rw [Finset.sum_finset_product A m.divisors reducedNumerators hmem]
      apply sum_congr rfl
      intro d hd
      unfold ramanujan
      apply sum_congr rfl
      intro a _
      exact (wave_rescale hm (hB d hd).1 (hB d hd).2 a x).symm
    _ = ∑ a ∈ A.image b, wave m a x := (sum_image (f := fun a => wave m a x) hi).symm
    _ = _ := by rw [him, full_wave_sum m x hm]

/-- Möbius inversion in antidiagonal form; also valid for x = 0. -/
theorem ramanujan_moebius_formula (m x : ℕ) (hm : 0 < m) :
    ramanujan m x = ∑ p ∈ m.divisorsAntidiagonal,
      (ArithmeticFunction.moebius p.1 : ℂ) * (if p.2 ∣ x then (p.2 : ℂ) else 0) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
      (f := fun d => ramanujan d x)
      (g := fun d => if d ∣ x then (d : ℂ) else 0)).mp
      (fun n hn => ramanujan_divisor_sum n x hn)
  exact (h m hm).symm

/-- The requested coprime case. -/
theorem ramanujan_coprime (m x : ℕ) (hm : 0 < m) (hc : m.Coprime x) :
    ramanujan m x = (ArithmeticFunction.moebius m : ℂ) := by
  rw [ramanujan_moebius_formula m x hm]
  have hmem : (m,1) ∈ m.divisorsAntidiagonal := by
    simp [Nat.mem_divisorsAntidiagonal, hm.ne']
  rw [sum_eq_single_of_mem (m,1) hmem]
  · simp
  · intro p hp hne
    obtain ⟨he,_⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have hd : p.2 ∣ m := ⟨p.1, by rw [←he, mul_comm]⟩
    have hx : ¬ p.2 ∣ x := by
      intro hdx
      have h1 : p.2 ∣ 1 := by
        rw [←hc.gcd_eq_one]
        exact Nat.dvd_gcd hd hdx
      have h2 : p.2 = 1 := Nat.dvd_one.mp h1
      have h3 : p.1 = m := by simpa [h2] using he
      exact hne (Prod.ext h3 h2)
    simp [hx]

/-- The truncated divisor part plus its omitted tail is the full divisor sum. -/
def strideModel (m D x : ℕ) : ℂ :=
  ∑ d ∈ m.divisors.filter (fun d => d ≤ D), moebiusWeight d * ramanujan d x

theorem strideModel_add_tail (m D x : ℕ) :
    strideModel m D x + divisorTail m D x =
      ∑ d ∈ m.divisors, moebiusWeight d * ramanujan d x := by
  classical
  unfold strideModel divisorTail tailDivisors
  simp only [Finset.sum_filter, ←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro d _
  by_cases hd : d ≤ D
  · have hn : ¬ D < d := Nat.not_lt_of_ge hd
    simp [hd, hn]
  · have ht : D < d := Nat.lt_of_not_ge hd
    simp [hd, ht]

/-- On a reduced start, the omitted tail is a real constant. -/
theorem divisorTail_coprime (m D x : ℕ) (hm : 0 < m) (hc : m.Coprime x) :
    divisorTail m D x = (delta m D : ℂ) := by
  unfold divisorTail delta
  push_cast
  apply sum_congr rfl
  intro d hd
  have hdiv : d ∣ m := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdiv hm
  rw [ramanujan_coprime d x hpos (Nat.Coprime.of_dvd_left hdiv hc), moebiusWeight]
  push_cast
  ring

end Horizon.Ramanujan
