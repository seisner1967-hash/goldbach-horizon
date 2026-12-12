/- SPDX-License-Identifier: Apache-2.0
T264-A. Weighted factor pairs and the masses of the two central channels.
Candidate: not compiled by author. -/
import HorizonGlobalNorm

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Global
open Horizon.TwoChannels
local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- Positive ordered factor pairs of products at most Y. -/
def factorPairs (Y : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 Y ×ˢ Icc 1 Y).filter (fun z => z.1*z.2 ≤ Y)

def divisorPairs (Y : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 Y ×ˢ Icc 1 Y).filter (fun z => z.2 ∣ z.1)

theorem mem_factorPairs_rows (Y : ℕ) (z : ℕ × ℕ) :
    z ∈ factorPairs Y ↔ z.1 ∈ Icc 1 Y ∧ z.2 ∈ Icc 1 (Y/z.1) := by
  simp only [factorPairs, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨ha,hb⟩,hprod⟩
    exact ⟨ha,hb.1,(Nat.le_div_iff_mul_le (by omega : 0 < z.1)).mpr
      (by simpa [Nat.mul_comm] using hprod)⟩
  · rintro ⟨ha,hb⟩
    exact ⟨⟨ha,hb.1,hb.2.trans (Nat.div_le_self ..)⟩,
      by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by omega : 0 < z.1)).mp hb.2⟩

theorem mem_divisorPairs_rows (Y : ℕ) (z : ℕ × ℕ) :
    z ∈ divisorPairs Y ↔ z.1 ∈ Icc 1 Y ∧ z.2 ∈ z.1.divisors := by
  simp only [divisorPairs, mem_filter, mem_product, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨ha,hb⟩,hd⟩
    exact ⟨ha,hd,by omega⟩
  · rintro ⟨ha,hd,hn⟩
    have hb := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
    exact ⟨⟨ha,by omega,(Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans ha.2⟩,hd⟩

/-- Logarithmic divisor identity bounds the first-factor weights. -/
theorem factorPairs_left_sum_le (Y : ℕ) :
    (∑ z ∈ factorPairs Y, Λ z.1) ≤ (Y : ℝ)*Real.log (Y : ℝ) := by
  let e : ℕ × ℕ → ℕ × ℕ := fun z => (z.1*z.2,z.1)
  have hi : Set.InjOn e ↑(factorPairs Y) := by
    intro a ha b hb hab
    change (a.1*a.2,a.1) = (b.1*b.2,b.1) at hab
    have h1 := congrArg Prod.snd hab
    have h2 := congrArg Prod.fst hab
    change a.1 = b.1 at h1
    change a.1*a.2 = b.1*b.2 at h2
    have hpos : 0 < a.1 := by
      have := (mem_Icc.mp ((mem_factorPairs_rows Y a).mp ha).1).1
      omega
    apply Prod.ext h1
    exact Nat.eq_of_mul_eq_mul_left hpos (by simpa only [← h1] using h2)
  have hs : (factorPairs Y).image e ⊆ divisorPairs Y := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hp₁,hp₃⟩ := mem_filter.mp hp
    have ha := mem_Icc.mp (mem_product.mp hp₁).1
    have hb := mem_Icc.mp (mem_product.mp hp₁).2
    have hprod : 0 < p.1*p.2 := Nat.mul_pos (by omega) (by omega)
    apply (mem_divisorPairs_rows Y (e p)).mpr
    exact ⟨mem_Icc.mpr ⟨by dsimp [e]; omega, hp₃⟩,
      Nat.mem_divisors.mpr ⟨⟨p.2,rfl⟩,by dsimp [e]; omega⟩⟩
  have hh := Finset.sum_le_sum_of_injOn
    (f := fun z : ℕ × ℕ => Λ z.1) (g := fun z : ℕ × ℕ => Λ z.2)
    e hi hs (by intro z hz; exact le_rfl)
    (fun z _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  rw [Finset.sum_finset_product (divisorPairs Y) (Icc 1 Y) Nat.divisors
    (mem_divisorPairs_rows Y)] at hh
  simp_rw [ArithmeticFunction.vonMangoldt_sum] at hh
  apply hh.trans
  calc
    _ ≤ ∑ _n ∈ Icc 1 Y, Real.log (Y : ℝ) := by
      apply sum_le_sum
      intro n hn
      have h := mem_Icc.mp hn
      exact Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast h.2)
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]

/-- Chebyshev bounds a row of positive factor pairs, using the exact psi sum. -/
theorem mangoldt_Icc_le (M : ℕ) :
    (∑ j ∈ Icc 1 M, Λ j) ≤ chebConst*(M : ℝ) := by
  have he : Icc 1 M = Ioc 0 M := by ext j; simp only [mem_Icc,mem_Ioc]; omega
  have hpsi : Chebyshev.psi (M : ℝ) = ∑ j ∈ Ioc 0 M, Λ j := by simp [Chebyshev.psi]
  rw [he, ← hpsi]
  exact Chebyshev.psi_le_const_mul_self (by positivity)

/-- Weighted product bound, without Mertens or asymptotic estimates. -/
theorem factorPairs_weight_le (Y : ℕ) :
    (∑ z ∈ factorPairs Y, Λ z.1 * Λ z.2) ≤
      chebConst*(Y : ℝ)*Real.log (Y : ℝ) := by
  rw [Finset.sum_finset_product (factorPairs Y) (Icc 1 Y)
    (fun p => Icc 1 (Y/p)) (mem_factorPairs_rows Y)]
  calc
    _ ≤ ∑ p ∈ Icc 1 Y, Λ p * (chebConst*((Y/p : ℕ) : ℝ)) := by
      apply sum_le_sum
      intro p hp
      dsimp only
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mangoldt_Icc_le (Y/p))
        ArithmeticFunction.vonMangoldt_nonneg
    _ = chebConst*(∑ z ∈ factorPairs Y, Λ z.1) := by
      rw [Finset.sum_finset_product (factorPairs Y) (Icc 1 Y)
        (fun p => Icc 1 (Y/p)) (mem_factorPairs_rows Y), mul_sum]
      apply sum_congr rfl
      intro p hp
      dsimp only
      rw [sum_const, nsmul_eq_mul]
      simp [Nat.card_Icc] <;> ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (factorPairs_left_sum_le Y) chebConst_nonneg
      simpa only [mul_assoc] using hh

/-- The prime channel is bounded by the explicit Mathlib pi estimate. -/
theorem prime_mass_le (N : ℕ) (hN : 1 < N) :
    mass .prime N ≤ Real.log 4*(N : ℝ)/Real.log (Real.sqrt (N : ℝ)) + Real.sqrt (N : ℝ) := by
  have hs : population .prime N ⊆ Nat.primesLE N := by
    intro n hn
    have hh := mem_filter.mp hn
    have hcent := (mem_Icc.mp hh.1).2
    have hp : n.Prime := hh.2
    have hle : n ≤ N := by omega
    exact Nat.mem_primesLE.mpr ⟨hle,hp⟩
  have hcard : mass .prime N ≤ (Nat.primeCounting N : ℝ) := by
    unfold mass
    exact_mod_cast (card_le_card hs).trans_eq (Nat.primesLE_card_eq_primeCounting N)
  have hpi := Chebyshev.pi_le_log4_mul_div (x := (N : ℝ)) (by exact_mod_cast hN)
  exact hcard.trans (by simpa using hpi)

/-- A rough factor has log p > log N / 3, expressed without real powers. -/
theorem rough_factor_log (N p : ℕ) (hN : 1 ≤ N) (hp : p.Prime) (hrough : N < p^3) :
    Real.log (N : ℝ) / 3 ≤ Real.log (p : ℝ) := by
  have h := Real.log_le_log (show (0 : ℝ) < N by exact_mod_cast (show 0 < N by omega))
    (show (N : ℝ) ≤ (p : ℝ)^3 by exact_mod_cast hrough.le)
  rw [Real.log_pow] at h
  push_cast at h
  linarith

/-- For the rough channel we choose one witness pair per product.
The product identity alone ensures injection; prime squares are counted once. -/
theorem semi_mass_log_sq_le (N : ℕ) (hN : 1 ≤ N) :
    mass .semi N * (Real.log (N : ℝ)/3)^2 ≤ chebConst*(N : ℝ)*Real.log (N : ℝ) := by
  have hwit : ∀ n : ℕ, n ∈ population .semi N →
      ∃ z : ℕ × ℕ, z ∈ factorPairs N ∧ z.1*z.2 = n ∧
      (Real.log (N : ℝ)/3)^2 ≤ Λ z.1 * Λ z.2 := by
    intro n hn
    have hh := mem_filter.mp hn
    have hcent := (mem_Icc.mp hh.1).2
    have hrough : roughSemi N n := hh.2
    obtain ⟨p,q,hp,hq,_,hpn,hqn,he⟩ := hrough
    have hnle : n ≤ N := by omega
    have hpq : p*q ≤ N := by rw [he]; exact hnle
    have hp₁ : p ≤ p*q := by simpa using Nat.mul_le_mul_left p hq.one_le
    have hq₁ : q ≤ p*q := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left q hp.one_le
    refine ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hp.one_le,hp₁.trans hpq⟩,
      mem_Icc.mpr ⟨hq.one_le,hq₁.trans hpq⟩⟩,hpq⟩,he,?_⟩
    dsimp only
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp, ArithmeticFunction.vonMangoldt_apply_prime hq,pow_two]
    exact mul_le_mul (rough_factor_log N p hN hp hpn) (rough_factor_log N q hN hq hqn)
      (by positivity) (Real.log_nonneg (by exact_mod_cast hp.one_le))
  let e : ℕ → ℕ × ℕ := fun n => if h : n ∈ population .semi N then Classical.choose (hwit n h) else (0,0)
  have he (n : ℕ) (hn : n ∈ population .semi N) :
      e n ∈ factorPairs N ∧ (e n).1*(e n).2 = n ∧
        (Real.log (N : ℝ)/3)^2 ≤ Λ (e n).1 * Λ (e n).2 := by
    simpa only [e,dif_pos hn] using Classical.choose_spec (hwit n hn)
  have hi : Set.InjOn e ↑(population .semi N) := by
    intro n hn m hm hh
    have hn' := (he n hn).2.1
    have hm' := (he m hm).2.1
    change e n = e m at hh
    rw [hh,hm'] at hn'
    exact hn'.symm
  have hs : (population .semi N).image e ⊆ factorPairs N := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    exact (he n hn).1
  have hb := Finset.sum_le_sum_of_injOn
    (f := fun _ : ℕ => (Real.log (N : ℝ)/3)^2)
    (g := fun z : ℕ × ℕ => Λ z.1 * Λ z.2)
    e hi hs (fun n hn => (he n hn).2.2)
    (fun z _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg)
  rw [sum_const,nsmul_eq_mul] at hb
  exact hb.trans (factorPairs_weight_le N)

/-- Explicit mass bound, without an asymptotic conversion. -/
theorem semi_mass_le (N : ℕ) (hN : 1 < N) :
    mass .semi N ≤ 9*chebConst*(N : ℝ)/Real.log (N : ℝ) := by
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have h := semi_mass_log_sq_le N hN.le
  apply (le_div_iff₀ hl).2
  have h' : (mass .semi N * Real.log (N : ℝ)) * Real.log (N : ℝ) ≤
      (9*chebConst*(N : ℝ))*Real.log (N : ℝ) := by nlinarith only [h]
  exact le_of_mul_le_mul_right h' hl

/-- An indicator has squared norm equal to its cardinality, exactly. -/
def channelIndicator (c : Channel) (N r : ℕ) : ℂ :=
  if r ∈ population c N then 1 else 0

theorem channelIndicator_energy (c : Channel) (N : ℕ) (K : Finset ℕ)
    (hK : population c N ⊆ K) :
    (∑ r ∈ K, ‖channelIndicator c N r‖^2) = mass c N := by
  have hs : K.filter (fun r => r ∈ population c N) = population c N := by
    ext r
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hK h,h⟩⟩
  unfold channelIndicator mass
  calc
    _ = ∑ r ∈ K, (if r ∈ population c N then (1 : ℝ) else 0) := by
      apply sum_congr rfl
      intro r hr
      by_cases h : r ∈ population c N <;> simp [h]
    _ = _ := by rw [← sum_filter, hs, sum_const, nsmul_eq_mul, mul_one]

end Horizon.Global
