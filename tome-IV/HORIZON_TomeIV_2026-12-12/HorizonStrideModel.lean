/- SPDX-License-Identifier: Apache-2.0
T263-B2. Candidate: finite Euler identity and the reduced-start bridge.
No analytic assumptions. Not compiled here. -/
import HorizonRamanujanCoprime
import HorizonPracharInterface
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Ramanujan

private def muPhi : ArithmeticFunction ℝ where
  toFun n := (ArithmeticFunction.moebius n : ℝ)^2 / (n.totient : ℝ)
  map_zero' := by simp

private theorem muPhi_mult : muPhi.IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · norm_num [muPhi, ArithmeticFunction.moebius_apply_one]
  · intro m n hc
    change (ArithmeticFunction.moebius (m*n) : ℝ)^2 / ((m*n).totient : ℝ) =
      (ArithmeticFunction.moebius m : ℝ)^2 / (m.totient : ℝ) *
      ((ArithmeticFunction.moebius n : ℝ)^2 / (n.totient : ℝ))
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
      Nat.totient_mul hc]
    push_cast
    rw [mul_pow, mul_div_mul_comm]

private def ratioPhi : ArithmeticFunction ℝ where
  toFun n := (n : ℝ) / (n.totient : ℝ)
  map_zero' := by simp

private theorem ratioPhi_mult : ratioPhi.IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · norm_num [ratioPhi]
  · intro m n hc
    change ((m*n : ℕ) : ℝ) / ((m*n).totient : ℝ) =
      ((m : ℝ) / (m.totient : ℝ)) * ((n : ℝ) / (n.totient : ℝ))
    rw [Nat.totient_mul hc]
    push_cast
    rw [mul_div_mul_comm]

private def sumMuPhi : ArithmeticFunction ℝ := muPhi * (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ)

private theorem sumMuPhi_mult : sumMuPhi.IsMultiplicative :=
  muPhi_mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast

private theorem sumMuPhi_apply (m : ℕ) : sumMuPhi m = ∑ d ∈ m.divisors, muPhi d := by
  exact ArithmeticFunction.coe_mul_zeta_apply

/-- Euler identity, including m=0 (both sides totalized to zero). -/
theorem sum_moebius_sq_div_totient (m : ℕ) :
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)^2 / (d.totient : ℝ)) =
      (m : ℝ) / (m.totient : ℝ) := by
  have he : sumMuPhi = ratioPhi := by
    apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
      sumMuPhi sumMuPhi_mult ratioPhi ratioPhi_mult).2
    intro p k hp
    cases k with
    | zero => simp [sumMuPhi_mult.map_one, ratioPhi_mult.map_one]
    | succ k =>
      rw [sumMuPhi_apply, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ',
        Finset.sum_range_succ', pow_zero, pow_one]
      have hz : (∑ j ∈ range k, muPhi (p^(j+1+1))) = 0 := by
        apply sum_eq_zero
        intro j _
        change (ArithmeticFunction.moebius (p^(j+1+1)) : ℝ)^2 /
          ((p^(j+1+1) : ℕ).totient : ℝ) = 0
        rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega : j+1+1 ≠ 1)]
        simp
      rw [hz, zero_add]
      change (ArithmeticFunction.moebius p : ℝ)^2 / (p.totient : ℝ) +
        (ArithmeticFunction.moebius 1 : ℝ)^2 / (Nat.totient 1 : ℝ) =
        ((p^(k+1) : ℕ) : ℝ) / ((p^(k+1) : ℕ).totient : ℝ)
      rw [ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp,
        Nat.totient_prime_pow_succ hp, ArithmeticFunction.moebius_apply_one]
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hp1 : (p : ℝ) - 1 ≠ 0 := by
        have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
        linarith
      simp only [Nat.totient_one, Int.cast_neg, Int.cast_one, Nat.cast_one,
        Nat.cast_sub hp.one_le, Nat.cast_mul, Nat.cast_pow, pow_succ]
      field_simp <;> ring
  calc
    _ = sumMuPhi m := (sumMuPhi_apply m).symm
    _ = ratioPhi m := congrArg (fun f : ArithmeticFunction ℝ => f m) he
    _ = _ := rfl

/-- Full divisor sum on reduced starts, using the finite Euler identity. -/
theorem full_stride_coprime (m x : ℕ) (hm : 0 < m) (hc : m.Coprime x) :
    (∑ d ∈ m.divisors, moebiusWeight d * ramanujan d x) =
      Complex.ofReal ((m : ℝ) / (m.totient : ℝ)) := by
  rw [←sum_moebius_sq_div_totient m]
  push_cast
  apply sum_congr rfl
  intro d hd
  have hdiv : d ∣ m := (Nat.mem_divisors.mp hd).1
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdiv hm
  rw [ramanujan_coprime d x hpos (Nat.Coprime.of_dvd_left hdiv hc), moebiusWeight]
  push_cast
  ring

/-- Truncation error on reduced starts is exactly delta, with its sign. -/
theorem strideModel_coprime (m D x : ℕ) (hm : 0 < m) (hc : m.Coprime x) :
    strideModel m D x = Complex.ofReal ((m : ℝ)/(m.totient : ℝ) - delta m D) := by
  have h := strideModel_add_tail m D x
  rw [divisorTail_coprime m D x hm hc, full_stride_coprime m x hm hc] at h
  rw [Complex.ofReal_sub, eq_sub_iff_add_eq]
  exact h

/-- Exact prefix bridge. The reduced-start condition for each term is exposed
rather than hiding it in a tactic; it follows from gcd(m,x+m*j)=gcd(m,x). -/
theorem reduced_stride_prefix (m D x J : ℕ) (hm : 0 < m)
    (hc : ∀ j ∈ range J, m.Coprime (x+m*(j+1))) :
    (∑ j ∈ range J, ((ArithmeticFunction.vonMangoldt (x+m*(j+1)) : ℂ) -
      strideModel m D (x+m*(j+1)))) =
    Complex.ofReal (Horizon.Prachar.prefixError m J x + (J : ℝ)*delta m D) := by
  simp_rw [Finset.sum_sub_distrib]
  have hs : (∑ j ∈ range J, strideModel m D (x+m*(j+1))) =
      (J : ℂ) * Complex.ofReal ((m : ℝ)/(m.totient : ℝ) - delta m D) := by
    calc
      _ = ∑ _j ∈ range J, Complex.ofReal ((m : ℝ)/(m.totient : ℝ) - delta m D) :=
        sum_congr rfl (fun j hj => strideModel_coprime m D _ hm (hc j hj))
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  rw [hs]
  unfold Horizon.Prachar.prefixError
  push_cast
  ring

/-- Ajout d'audit (10/12/2026) : la coprimalité du départ x suffit,
car gcd(m, x+m(j+1)) = gcd(m, x). -/
theorem reduced_stride_prefix_of_coprime (m D x J : ℕ) (hm : 0 < m) (hc : m.Coprime x) :
    (∑ j ∈ range J, ((ArithmeticFunction.vonMangoldt (x+m*(j+1)) : ℂ) -
      strideModel m D (x+m*(j+1)))) =
    Complex.ofReal (Horizon.Prachar.prefixError m J x + (J : ℝ)*delta m D) :=
  reduced_stride_prefix m D x J hm fun j _ => (Nat.coprime_add_mul_left_right m x (j+1)).2 hc

end Horizon.Ramanujan
