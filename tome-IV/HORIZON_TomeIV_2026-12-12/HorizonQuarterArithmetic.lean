/- SPDX-License-Identifier: Apache-2.0
T263-D bis. Candidate, not compiled in the authoring environment.
Finite arithmetic estimate, no Mertens, no analytic assumptions. -/
import HorizonQuarterPrefix
import HorizonTailBound
import Mathlib.NumberTheory.Harmonic.Bounds

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Ramanujan

/-- Local excess in the square of n/φ(n). -/
def localExcess (p : ℕ) : ℝ := (2*(p : ℝ)-1)/((p : ℝ)-1)^2

def excessProduct : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors localExcess

def scaledExcessProduct : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => localExcess p / (p : ℝ))

def sfRange (D : ℕ) : Finset ℕ := (Icc 1 D).filter Squarefree

theorem localExcess_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ localExcess p := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold localExcess
  exact div_nonneg (by linarith) (sq_nonneg _)

theorem localExcess_scaled_le {p : ℕ} (hp : p.Prime) :
    localExcess p / (p : ℝ) ≤ 6 / (p : ℝ)^2 := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : 0 < (p : ℝ)-1 := by linarith
  have hpoly : (2*(p : ℝ)-1)*(p : ℝ) ≤ 6*((p : ℝ)-1)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (p : ℝ)-2 by linarith)
      (show 0 ≤ 4*(p : ℝ)-3 by linarith)]
  unfold localExcess
  rw [div_div]
  apply (div_le_div_iff₀ (mul_pos (by positivity : 0 < ((p : ℝ)-1)^2) hp0) (by positivity : 0 < (p : ℝ)^2)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hpoly) hp0.le]

theorem excessProduct_nonneg (n : ℕ) : 0 ≤ excessProduct n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [excessProduct, ArithmeticFunction.prodPrimeFactors_apply hn]
  exact prod_nonneg fun p hp => localExcess_nonneg (Nat.prime_of_mem_primeFactors hp)

theorem scaledExcessProduct_nonneg (n : ℕ) : 0 ≤ scaledExcessProduct n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [scaledExcessProduct, ArithmeticFunction.prodPrimeFactors_apply hn]
  exact prod_nonneg fun p hp => div_nonneg
    (localExcess_nonneg (Nat.prime_of_mem_primeFactors hp)) (by positivity)

theorem scaledExcessProduct_eq_div {n : ℕ} (hn : Squarefree n) (hn0 : n ≠ 0) :
    scaledExcessProduct n = excessProduct n / (n : ℝ) := by
  rw [scaledExcessProduct, excessProduct, ArithmeticFunction.prodPrimeFactors_apply hn0,
    ArithmeticFunction.prodPrimeFactors_apply hn0, prod_div_distrib]
  congr 1
  rw [← Nat.cast_prod]
  exact_mod_cast Nat.prod_primeFactors_of_squarefree hn

/-- Squarefree divisor expansion suffices: μ² vanishes elsewhere. -/
theorem ratio_sq_divisor_expansion {n : ℕ} (hn : Squarefree n) (hn0 : 0 < n) :
    ((n : ℝ)/(n.totient : ℝ))^2 = ∑ k ∈ n.divisors, excessProduct k := by
  have hm : excessProduct.IsMultiplicative :=
    ArithmeticFunction.IsMultiplicative.prodPrimeFactors localExcess
  rw [← hm.prodPrimeFactors_one_add_of_squarefree hn]
  have hphi : (n.totient : ℝ) = (n : ℝ)*
      ∏ p ∈ n.primeFactors, (1-(p : ℝ)⁻¹) := by
    have hq := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at hq
    exact hq
  have hpos : 0 < (n.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hprod : (∏ p ∈ n.primeFactors, (1-(p : ℝ)⁻¹)) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hphi
    linarith
  calc
    _ = (1 / ∏ p ∈ n.primeFactors, (1-(p : ℝ)⁻¹))^2 := by
      rw [hphi]
      field_simp <;> ring
    _ = (∏ p ∈ n.primeFactors, (1 / (1-(p : ℝ)⁻¹)))^2 := by
      rw [prod_div_distrib, prod_const_one]
    _ = ∏ p ∈ n.primeFactors, (1 / (1-(p : ℝ)⁻¹))^2 := by
      first | rw [Finset.prod_pow] | rw [← Finset.prod_pow]
    _ = _ := by
      apply prod_congr rfl
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpr.ne_zero
      have hp1 : (p : ℝ)-1 ≠ 0 := by
        have h : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
        linarith
      rw [excessProduct, ArithmeticFunction.prodPrimeFactors_apply hpr.ne_zero,
        hpr.primeFactors, prod_singleton]
      unfold localExcess
      field_simp
      <;> ring

/-- Finite telescoping majorant for the reciprocal squares. -/
theorem reciprocal_square_range_le (N : ℕ) :
    (∑ j ∈ range N, 1/((j : ℝ)+2)^2) ≤ 1-1/((N : ℝ)+1) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have hs : 1/((n : ℝ)+2)^2 ≤
        1/((n : ℝ)+1) - 1/((n : ℝ)+2) := by
      have h1 : 0 < (n : ℝ)+1 := by positivity
      have h2 : 0 < (n : ℝ)+2 := by positivity
      rw [show 1/((n : ℝ)+1) - 1/((n : ℝ)+2) =
          1/(((n : ℝ)+1)*((n : ℝ)+2)) by field_simp <;> ring]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith
    rw [show (n : ℝ)+1+1 = (n : ℝ)+2 by ring]
    linarith

/-- Uniform bound for every finite family of primes. -/
theorem scaled_excess_euler_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, (1+localExcess p/(p : ℝ))) ≤ Real.exp 6 := by
  have hs : (∑ p ∈ P, 1/(p : ℝ)^2) ≤ 1 := by
    let B := P.sup id
    have hsub : P ⊆ (range B).image (fun j => j+2) := by
      intro p hp
      have h2 := (hP p hp).two_le
      have hB : p ≤ B := Finset.le_sup (f := id) hp
      exact mem_image.mpr ⟨p-2, mem_range.mpr (by omega), by omega⟩
    calc
      _ ≤ ∑ p ∈ (range B).image (fun j : ℕ => j+2), 1/((p : ℕ) : ℝ)^2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ j ∈ range B, 1/((j : ℝ)+2)^2 := by
        rw [sum_image (fun a _ b _ hab => Nat.add_right_cancel hab)]
        push_cast <;> rfl
      _ ≤ _ := (reciprocal_square_range_le B).trans (by linarith [show 0 ≤ 1/((B : ℝ)+1) by positivity])
  calc
    _ ≤ ∏ p ∈ P, Real.exp (localExcess p/(p : ℝ)) := by
      apply prod_le_prod₀
      · intro p hp
        exact add_nonneg (by norm_num) (div_nonneg (localExcess_nonneg (hP p hp)) (by positivity))
      · intro p hp
        simpa [add_comm] using Real.add_one_le_exp (localExcess p/(p : ℝ))
    _ = Real.exp (∑ p ∈ P, localExcess p/(p : ℝ)) := by rw [Real.exp_sum]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ ∑ p ∈ P, 6/(p : ℝ)^2 := sum_le_sum fun p hp => localExcess_scaled_le (hP p hp)
        _ = 6 * ∑ p ∈ P, 1/(p : ℝ)^2 := by rw [mul_sum]; apply sum_congr rfl; intro p _; ring
        _ ≤ 6 := by linarith

/-- Enlarge the finite sum to divisors of the squarefree kernel of D!. -/
theorem scaled_excess_sum_le (D : ℕ) :
    (∑ k ∈ sfRange D, scaledExcessProduct k) ≤ Real.exp 6 := by
  let M := ∏ p ∈ (D.factorial).primeFactors, p
  have hM : Squarefree M := Nat.squarefree_prod_primeFactors D.factorial
  have hM0 : M ≠ 0 := by
    dsimp [M]
    exact prod_ne_zero_iff.mpr (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hsub : sfRange D ⊆ M.divisors := by
    intro k hk
    obtain ⟨hkI, hks⟩ := mem_filter.mp hk
    have hkpos := (mem_Icc.mp hkI).1
    have hkdiv := Nat.dvd_factorial (by omega : 0 < k) (mem_Icc.mp hkI).2
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hM0⟩
    calc
      k = ∏ p ∈ k.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hks).symm
      _ ∣ M := by
        apply (Nat.prod_primeFactors_dvd_iff hM0).2
        rw [show M.primeFactors = D.factorial.primeFactors from Nat.primeFactors_prod_primeFactors D.factorial]
        exact Nat.primeFactors_mono hkdiv (Nat.factorial_ne_zero D)
  have hmult : scaledExcessProduct.IsMultiplicative :=
    ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  calc
    _ ≤ ∑ k ∈ M.divisors, scaledExcessProduct k :=
      sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => scaledExcessProduct_nonneg k)
    _ = ∏ p ∈ M.primeFactors, (1+scaledExcessProduct p) :=
      (hmult.prodPrimeFactors_one_add_of_squarefree hM).symm
    _ = ∏ p ∈ M.primeFactors, (1+localExcess p/(p : ℝ)) := by
      apply prod_congr rfl; intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      rw [scaledExcessProduct, ArithmeticFunction.prodPrimeFactors_apply hpr.ne_zero,
        hpr.primeFactors, prod_singleton]
    _ ≤ _ := scaled_excess_euler_le _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)

/-- Generic positive divisor sum majorized by a rectangle of pairs. -/
theorem squarefree_divisor_rectangle (D : ℕ) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) :
    (∑ n ∈ sfRange D, ∑ k ∈ n.divisors, g k/(n : ℝ)) ≤
      (∑ k ∈ sfRange D, g k/(k : ℝ)) * ∑ l ∈ Icc 1 D, 1/(l : ℝ) := by
  let S := ((sfRange D) ×ˢ Icc 1 D).filter (fun p : ℕ × ℕ => p.2 ∣ p.1)
  let T := sfRange D ×ˢ Icc 1 D
  have hmem (p : ℕ × ℕ) : p ∈ S ↔ p.1 ∈ sfRange D ∧ p.2 ∈ p.1.divisors := by
    constructor
    · intro hp
      obtain ⟨hp, hd⟩ := mem_filter.mp hp
      have hx := (mem_product.mp hp).1
      exact ⟨hx, Nat.mem_divisors.mpr ⟨hd, by have := (mem_Icc.mp (mem_filter.mp hx).1).1; omega⟩⟩
    · rintro ⟨hx, hd⟩
      have hv := Nat.mem_divisors.mp hd
      have hpos : 0 < p.2 := Nat.pos_of_dvd_of_pos hv.1 (Nat.pos_of_ne_zero hv.2)
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hv.2) hv.1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, mem_Icc.mpr ⟨hpos, hle.trans (mem_Icc.mp (mem_filter.mp hx).1).2⟩⟩, hv.1⟩
  let e (p : ℕ × ℕ) : ℕ × ℕ := (p.2, p.1/p.2)
  have hinj : Set.InjOn e ↑S := by
    intro a ha b hb hab
    have ha' := Nat.mem_divisors.mp ((hmem a).mp ha).2
    have hb' := Nat.mem_divisors.mp ((hmem b).mp hb).2
    have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    change a.2 = b.2 at h1
    change a.1/a.2 = b.1/b.2 at h2
    apply Prod.ext
    · calc
        a.1 = a.1/a.2*a.2 := (Nat.div_mul_cancel ha'.1).symm
        _ = b.1/b.2*b.2 := by rw [h2,h1]
        _ = b.1 := Nat.div_mul_cancel hb'.1
    · exact h1
  have hsub : S.image e ⊆ T := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨hn,hk⟩ := (hmem a).mp ha
    have hnI := mem_Icc.mp (mem_filter.mp hn).1
    have hs := (mem_filter.mp hn).2
    have hd := (Nat.mem_divisors.mp hk).1
    have hnp : 0 < a.1 := hnI.1
    have hkp : 0 < a.2 := Nat.pos_of_dvd_of_pos hd hnp
    have hle := Nat.le_of_dvd hnp hd
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hkp,hle.trans hnI.2⟩,
      hs.squarefree_of_dvd hd⟩, mem_Icc.mpr ⟨Nat.div_pos hle hkp,(Nat.div_le_self ..).trans hnI.2⟩⟩
  have hb := Finset.sum_le_sum_of_injOn (f := fun p : ℕ × ℕ => g p.2/(p.1 : ℝ))
    (g := fun p : ℕ × ℕ => (g p.1/(p.1 : ℝ))*(1/(p.2 : ℝ))) e hinj hsub (by
      intro p hp
      have hd := (Nat.mem_divisors.mp ((hmem p).mp hp).2).1
      have hmul : ((p.1/p.2 : ℕ) : ℝ)*(p.2 : ℝ) = (p.1 : ℝ) := by exact_mod_cast Nat.div_mul_cancel hd
      change g p.2/(p.1 : ℝ) ≤ (g p.2/(p.2 : ℝ))*(1/((p.1/p.2 : ℕ) : ℝ))
      rw [div_mul_div_comm, mul_one, mul_comm (p.2 : ℝ), hmul] <;> exact le_rfl)
    (fun p _ _ => mul_nonneg (div_nonneg (hg _) (by positivity)) (by positivity))
  rw [Finset.sum_finset_product S (sfRange D) Nat.divisors hmem] at hb
  rw [Finset.sum_product] at hb
  simpa only [← mul_sum, ← sum_mul] using hb

/-- Main finite logarithmic estimate with no prime distribution theorem. -/
theorem quarter_arithmetic_sum_le (D : ℕ) (hD : 1 ≤ D) :
    (∑ d ∈ Icc 1 D, (d : ℝ)*‖moebiusWeight d‖^2) ≤
      Real.exp 6 * (1+Real.log (D : ℝ)) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hh : (∑ l ∈ Icc 1 D, 1/(l : ℝ)) ≤ 1+Real.log (D : ℝ) := by
    have h := harmonic_le_one_add_log D
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa only [one_div] using h
  have he : (∑ d ∈ Icc 1 D, (d : ℝ)*‖moebiusWeight d‖^2) =
      ∑ d ∈ sfRange D, ∑ k ∈ d.divisors, excessProduct k/(d : ℝ) := by
    rw [sfRange, sum_filter]
    apply sum_congr rfl; intro d hd
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    have hphi : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd0
    by_cases hs : Squarefree d
    · rw [if_pos hs, ← sum_div, ← ratio_sq_divisor_expansion hs hd0]
      have hm := moebiusWeight_energy hd0
      have hmu : (ArithmeticFunction.moebius d : ℝ)^2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs
      rw [hmu] at hm
      have hw : ‖moebiusWeight d‖^2 = 1/(d.totient : ℝ)^2 := by
        apply (eq_div_iff (by positivity : (d.totient : ℝ)^2 ≠ 0)).2
        calc
          _ = (d.totient : ℝ)*((d.totient : ℝ)*‖moebiusWeight d‖^2) := by ring
          _ = 1 := by rw [hm]; field_simp
      rw [hw]
      field_simp
      <;> ring
    · simp [hs, moebiusWeight, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
  rw [he]
  apply (squarefree_divisor_rectangle D excessProduct excessProduct_nonneg).trans
  have hsum : (∑ k ∈ sfRange D, excessProduct k/(k : ℝ)) ≤ Real.exp 6 := by
    calc
      _ = ∑ k ∈ sfRange D, scaledExcessProduct k := by
        apply sum_congr rfl; intro k hk
        obtain ⟨hi,hs⟩ := mem_filter.mp hk
        exact (scaledExcessProduct_eq_div hs (by have := (mem_Icc.mp hi).1; omega)).symm
      _ ≤ _ := scaled_excess_sum_le D
  exact mul_le_mul hsum hh (sum_nonneg fun _ _ => by positivity) (by positivity)

/-- Raccord to the already compiled finite prefix inequality. -/
theorem nondiv_prefix_log_bound (m D J s N : ℕ) (hD : 1 ≤ D) :
    (∑ x ∈ range N, ‖∑ j ∈ range J, nondivModel m D (s+x+m*(j+1))‖^2) ≤
      ((N : ℝ)+(D : ℝ)^4)*((J : ℝ)*(Real.exp 6*(1+Real.log (D : ℝ)))) := by
  apply (nondiv_prefix_energy m D J s N).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
    (quarter_arithmetic_sum_le D hD)

/-- The full rational model's coefficient energy is also logarithmic. -/
theorem full_model_coeff_sum_le (D : ℕ) (hD : 1 ≤ D) :
    (∑ d ∈ Icc 1 D, (d.totient : ℝ)*‖moebiusWeight d‖^2) ≤
      Real.exp 6 * (1+Real.log (D : ℝ)) := by
  apply le_trans _ (quarter_arithmetic_sum_le D hD)
  apply sum_le_sum
  intro d _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le d) (sq_nonneg _)

end Horizon.Ramanujan
