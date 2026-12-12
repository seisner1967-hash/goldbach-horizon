/- SPDX-License-Identifier: Apache-2.0
T264-C2f: ordered rough prime pairs and the finite distribution bridge.
Candidate: no Lean compiler was available in the delivery environment. -/
import HorizonSharpPrime
import Mathlib.Data.Nat.ModEq

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.SemiAggregation
open Horizon.TwoChannels Horizon.SharpPrime Horizon.SharpWindow
open Horizon.Ramanujan Horizon.ChannelMain Horizon.ProgressionSmooth Horizon.UniformSpectrum Horizon.CenteredCharacters

/-- The lower endpoint uses positive integer ceiling division, with N ≥ 1. -/
def semiLower (N p : ℕ) : ℕ := max p (((N+2)/3-1)/p+1)
def semiUpper (N p : ℕ) : ℕ := (2*N/3)/p

def semiOuter (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter (fun p => p.Prime ∧ N < p^3 ∧ semiLower N p ≤ semiUpper N p)

def semiRow (N p : ℕ) : Finset ℕ :=
  (Icc (semiLower N p) (semiUpper N p)).filter Nat.Prime

def semiPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((semiOuter N).product (range (N+1))).filter (fun z => z.2 ∈ semiRow N z.1)

def factorPair (r : ℕ) : ℕ × ℕ := (r.minFac,r/r.minFac)

theorem minFac_ordered_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    (p*q).minFac = p := by
  have hne : p*q ≠ 1 := by nlinarith [hp.two_le,hq.two_le]
  have hm := Nat.minFac_prime hne
  have hle := Nat.minFac_le_of_dvd hp.two_le (show p ∣ p*q from dvd_mul_right p q)
  rcases hm.dvd_mul.mp (Nat.minFac_dvd (p*q)) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hm hp).mp h
  · have he := (Nat.prime_dvd_prime_iff_eq hm hq).mp h
    omega

theorem factorPair_ordered (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    factorPair (p*q) = (p,q) := by
  unfold factorPair
  rw [minFac_ordered_primes p q hp hq hpq]
  simp [Nat.mul_comm p q, hp.ne_zero, hp.pos]

/-- Exact endpoints of a row, including both endpoints. -/
theorem semiRow_iff (N p q : ℕ) (hN : 1 ≤ N) (hp : 0 < p) :
    q ∈ semiRow N p ↔ q.Prime ∧ p ≤ q ∧ p*q ∈ central N := by
  have hL : 1 ≤ (N+2)/3 := by omega
  have hlow : ((N+2)/3-1)/p+1 ≤ q ↔ (N+2)/3 ≤ p*q := by
    rw [show ((N+2)/3-1)/p+1 ≤ q ↔ ((N+2)/3-1)/p < q by omega,
      Nat.div_lt_iff_lt_mul hp, Nat.mul_comm q p]
    omega
  have hu : q ≤ (2*N/3)/p ↔ p*q ≤ 2*N/3 := by
    rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm q p]
  simp only [semiRow, mem_filter, mem_Icc, semiLower, semiUpper, max_le_iff,
    central, hlow, hu]
  tauto

theorem semiPairs_iff (N p q : ℕ) (hN : 1 ≤ N) :
    (p,q) ∈ semiPairs N ↔
      p.Prime ∧ q.Prime ∧ p ≤ q ∧ N < p^3 ∧ N < q^3 ∧ p*q ∈ central N := by
  constructor
  · intro h
    have hh := mem_filter.mp h
    have hp := (mem_filter.mp (mem_product.mp hh.1).1).2
    dsimp only at hp
    have hr := (semiRow_iff N p q hN hp.1.pos).mp hh.2
    have hpow : p^3 ≤ q^3 := by
      have hh := hr.2.1
      gcongr
    exact ⟨hp.1,hr.1,hr.2.1,hp.2.1,hp.2.1.trans_le hpow,hr.2.2⟩
  · rintro ⟨hp,hq,hpq,hpn,hqn,hcent⟩
    have hprod : p*q ≤ N := by have hh := (mem_Icc.mp hcent).2; omega
    have hpl : p ≤ p*q := by simpa using Nat.mul_le_mul_left p hq.one_le
    have hql : q ≤ p*q := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left q hp.one_le
    have hr := (semiRow_iff N p q hN hp.pos).mpr ⟨hq,hpq,hcent⟩
    have hbounds := mem_Icc.mp (mem_filter.mp hr).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),
      hp,hpn,hbounds.1.trans hbounds.2⟩,mem_range.mpr (by omega)⟩,hr⟩

/-- All sums over the historical population agree with sums over the canonical pairs. -/
theorem semi_population_sum (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℝ) :
    (∑ r ∈ population .semi N, f r) = ∑ z ∈ semiPairs N, f (z.1*z.2) := by
  apply sum_bij' (fun r _ => factorPair r) (fun z _ => z.1*z.2)
  · intro r hr
    have hh := mem_filter.mp hr
    have hs : roughSemi N r := hh.2
    obtain ⟨p,q,hp,hq,hpq,hpn,hqn,he⟩ := hs
    rw [← he, factorPair_ordered p q hp hq hpq]
    exact (semiPairs_iff N p q hN).mpr ⟨hp,hq,hpq,hpn,hqn,by rw [he]; exact hh.1⟩
  · intro z hz
    obtain ⟨p,q⟩ := z
    obtain ⟨hp,hq,hpq,hpn,hqn,hc⟩ := (semiPairs_iff N p q hN).mp hz
    exact mem_filter.mpr ⟨hc,show roughSemi N (p*q) from ⟨p,q,hp,hq,hpq,hpn,hqn,rfl⟩⟩
  · intro r hr
    have hs : roughSemi N r := (mem_filter.mp hr).2
    obtain ⟨p,q,hp,hq,hpq,_,_,he⟩ := hs
    rw [← he, factorPair_ordered p q hp hq hpq]
  · intro z hz
    obtain ⟨p,q⟩ := z
    obtain ⟨hp,hq,hpq,_,_,_⟩ := (semiPairs_iff N p q hN).mp hz
    exact factorPair_ordered p q hp hq hpq
  · intro r hr
    have hs : roughSemi N r := (mem_filter.mp hr).2
    obtain ⟨p,q,hp,hq,hpq,_,_,he⟩ := hs
    rw [← he, factorPair_ordered p q hp hq hpq]

theorem semi_row_sum (N : ℕ) (f : ℕ → ℝ) :
    (∑ z ∈ semiPairs N, f (z.1*z.2)) =
      ∑ p ∈ semiOuter N, ∑ q ∈ semiRow N p, f (p*q) := by
  unfold semiPairs
  rw [sum_filter, Finset.product_eq_sprod, Finset.sum_product]
  apply sum_congr rfl
  intro p hp
  dsimp only
  rw [← sum_filter]
  have he : (range (N+1)).filter (fun q => q ∈ semiRow N p) = semiRow N p := by
    ext q
    simp only [mem_filter,mem_range]
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    have hq := (mem_Icc.mp (mem_filter.mp h).1).2
    have hu : semiUpper N p ≤ N := by
      unfold semiUpper
      have hh := Nat.div_le_self (2*N/3) p
      omega
    omega
  rw [he]

/-- Multiplication by a reduced element permutes canonical residues. -/
theorem residue_preimage (d p b : ℕ) (hd : 0 < d) (hp : d.Coprime p) (hb : b < d) :
    ∃ c < d, (p*c)%d = b := by
  let f : ℕ → ℕ := fun c => (p*c)%d
  have hi : Set.InjOn f ↑(range d) := by
    intro x hx y hy he
    change (p*x)%d = (p*y)%d at he
    have hmod : x % d = y % d := Nat.ModEq.cancel_left_of_coprime hp he
    have hx' : x < d := mem_range.mp hx
    have hy' : y < d := mem_range.mp hy
    simpa only [Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hy'] using hmod
  have hs : (range d).image f ⊆ range d := by
    intro c hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    exact mem_range.mpr (Nat.mod_lt _ hd)
  have he : (range d).image f = range d := by
    apply Finset.eq_of_subset_of_card_le hs
    rw [card_image_of_injOn hi]
  have hmem : b ∈ range d := mem_range.mpr hb
  rw [← he] at hmem
  obtain ⟨c,hc,hcb⟩ := mem_image.mp hmem
  exact ⟨c,mem_range.mp hc,hcb⟩

/-- Transport the centered linear functional, without choosing an inverse formula. -/
theorem coefficient_transport (d p b : ℕ) (hd : 0 < d) (hp : d.Coprime p)
    (hb : b ∈ reducedNumerators d) :
    ∃ c ∈ reducedNumerators d, ∀ q, classCoefficient d b (p*q) = classCoefficient d c q := by
  have hb' := mem_filter.mp hb
  obtain ⟨c,hc,he⟩ := residue_preimage d p b hd hp (mem_range.mp hb'.1)
  have hcop : d.Coprime (p*c) := by
    change Nat.gcd d (p*c) = 1
    rw [Nat.gcd_rec d (p*c)]
    rw [he]
    exact Nat.Coprime.symm hb'.2
  have hc' : d.Coprime c := (Nat.coprime_mul_iff_right.mp hcop).2
  refine ⟨c,mem_filter.mpr ⟨mem_range.mpr hc,hc'⟩,?_⟩
  intro q
  have hiff : (p*q)%d = b ↔ q%d = c := by
    constructor
    · intro h
      have hh : q%d = c%d := Nat.ModEq.cancel_left_of_coprime hp (h.trans he.symm)
      simpa only [Nat.mod_eq_of_lt hc] using hh
    · intro h
      have hh : q ≡ c [MOD d] := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hc] using h
      have hmod : p*q ≡ p*c [MOD d] := Nat.ModEq.mul_left p hh
      exact (show (p*q)%d = (p*c)%d from hmod).trans he
  have hcp : (p*q).Coprime d ↔ q.Coprime d := by
    rw [Nat.coprime_mul_iff_left]
    exact and_iff_right (Nat.Coprime.symm hp)
  unfold classCoefficient
  simp only [hiff,hcp]

/-- Centering over a reduced population agrees with the historical classCount. -/
theorem population_centered (S : Finset ℕ) (d b : ℕ) (hs : ∀ r ∈ S, r.Coprime d) :
    classCount S d b - (S.card : ℝ)/(d.totient : ℝ) =
      ∑ r ∈ S, classCoefficient d b r := by
  have hred : S.filter (fun r => r.Coprime d) = S := filter_eq_self.mpr hs
  have h := centered_as_sum S d b (fun _ => 1)
  simpa [weightedClass,reducedWeight,classCount,hred] using h

/-- A prime row is exactly the sharp indicator on the common finite universe. -/
theorem prime_row_centered (l u Y d b : ℕ) (hu : u ≤ Y) :
    (∑ q ∈ (Icc l u).filter Nat.Prime, classCoefficient d b q) =
      weightedClass (range (2*Y+1)) d b (sharpPrimeIndicator l u) -
        reducedWeight (range (2*Y+1)) d (sharpPrimeIndicator l u)/(d.totient : ℝ) := by
  rw [centered_as_sum]
  have he : (range (2*Y+1)).filter (fun q => (l ≤ q ∧ q ≤ u) ∧ q.Prime) =
      (Icc l u).filter Nat.Prime := by
    ext q
    simp only [mem_filter,mem_range,mem_Icc]
    exact ⟨fun h => h.2, fun h => ⟨by have := h.1.2; omega, h⟩⟩
  rw [← he, sum_filter]
  apply sum_congr rfl
  intro q hq
  by_cases h : l ≤ q ∧ q ≤ u <;> by_cases hp : q.Prime <;>
    simp [sharpPrimeIndicator,h,hp]

/-- Exact row scales; the nonempty interval condition is part of semiOuter. -/
theorem semiOuter_bounds (N p : ℕ) (hp : p ∈ semiOuter N) :
    2 ≤ semiLower N p ∧ semiLower N p ≤ semiUpper N p ∧ semiUpper N p ≤ N/p := by
  have hh := (mem_filter.mp hp).2
  exact ⟨hh.1.two_le.trans (le_max_left _ _),hh.2.2,
    Nat.div_le_div_right (by omega : 2*N/3 ≤ N)⟩

/-- Aggregation with an arbitrary explicit per-row error, under no analytic hypothesis. -/
theorem semi_centered_le (N d b : ℕ) (hN : 1 ≤ N) (hd : 0 < d)
    (hb : b ∈ reducedNumerators d) (hs : ∀ r ∈ population .semi N, r.Coprime d)
    (hp : ∀ p ∈ semiOuter N, d.Coprime p) (err : ℕ → ℝ)
    (hrow : ∀ p ∈ semiOuter N, ∀ c ∈ reducedNumerators d,
      |∑ q ∈ semiRow N p, classCoefficient d c q| ≤ err p) :
    |classCount (population .semi N) d b - (mass .semi N)/(d.totient : ℝ)| ≤
      ∑ p ∈ semiOuter N, err p := by
  unfold mass
  rw [population_centered _ d b hs, semi_population_sum N hN, semi_row_sum]
  apply (show |∑ p ∈ semiOuter N, ∑ q ∈ semiRow N p, classCoefficient d b (p*q)| ≤
    ∑ p ∈ semiOuter N, |∑ q ∈ semiRow N p, classCoefficient d b (p*q)| by
      simpa only [Real.norm_eq_abs] using norm_sum_le (semiOuter N)
        (fun p => ∑ q ∈ semiRow N p, classCoefficient d b (p*q))).trans
  apply sum_le_sum
  intro p hpm
  obtain ⟨c,hc,he⟩ := coefficient_transport d p b hd (hp p hpm) hb
  simpa only [he] using hrow p hpm c hc

end Horizon.SemiAggregation
