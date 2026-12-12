/- SPDX-License-Identifier: Apache-2.0
T264-C3a: L1 rows and the two divisor budgets. Candidate, not compiled. -/
import HorizonChannelDistribution
import HorizonLogArcs

open Finset Complex
open scoped BigOperators Classical
noncomputable section
namespace Horizon.RowBudget
open Horizon.Ramanujan Horizon.ChannelMain Horizon.ProgressionSmooth
open Horizon.Frequency Horizon.Global

/-- A full interval of residues contains at most d/e elements of any e-class
    when e divides d. -/
theorem full_class_card_le (d e b : ℕ) (hd : 0 < d) (he : e ∣ d) :
    ((range d).filter (fun x => x % e = b)).card ≤ d / e := by
  have hep : 0 < e := Nat.pos_of_dvd_of_pos he hd
  have hm : d / e * e = d := Nat.div_mul_cancel he
  have hq : (d-1)/e < d/e := (Nat.div_lt_iff_lt_mul hep).2 (by rw [hm]; omega)
  have h := interval_class_card_le ((range d).filter (fun x => x % e = b)) e b 0 (d-1) hep
    (fun n hn => ⟨by omega, by have := mem_range.mp (mem_filter.mp hn).1; omega, (mem_filter.mp hn).2⟩)
  rw [Nat.zero_div, Nat.sub_zero] at h
  omega

/-- Shift the signed row by a full period before using natural subtraction. -/
theorem shiftedRow_add_modulus (d N b : ℕ) (hd : 0 < d) :
    shiftedRow d (N+d) b = shiftedRow d N b := by
  unfold shiftedRow
  apply sum_congr rfl
  intro a ha
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [show (((N+d : ℕ) : ℝ) - (b : ℝ)) * ((a : ℝ)/(d : ℝ)) =
      ((N : ℝ)-(b : ℝ))*((a : ℝ)/(d : ℝ)) + ((a : ℤ) : ℝ) by
        push_cast; field_simp; ring,
      phase_add, phase_int, mul_one]

/-- Divisibility in the reflected row is an ordinary residue class. -/
theorem reflected_divisor_card_le (d e N : ℕ) (hd : 0 < d) (he : e ∣ d) :
    ((range d).filter (fun b => e ∣ N+d-b)).card ≤ d/e := by
  have hsub : (range d).filter (fun b => e ∣ N+d-b) ⊆
      (range d).filter (fun b => b % e = (N+d)%e) := by
    intro b hb
    obtain ⟨hb, hdiv⟩ := mem_filter.mp hb
    have hlt := mem_range.mp hb
    have heq : N+d-b+b = N+d := by omega
    have hh := congrArg (fun n : ℕ => n % e) heq
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, zero_add, Nat.mod_mod] at hh
    exact mem_filter.mpr ⟨hb, hh⟩
  exact (card_le_card hsub).trans (full_class_card_le d e ((N+d)%e) hd he)

/-- Divisor antidiagonal has at most as many entries as the divisor set. -/
theorem antidiagonal_card_le (d : ℕ) (hd : 0 < d) :
    d.divisorsAntidiagonal.card ≤ d.divisors.card := by
  have hi : Set.InjOn (fun p : ℕ × ℕ => p.2) ↑d.divisorsAntidiagonal := by
    intro a ha b hb he
    change a.2 = b.2 at he
    have ha' := (Nat.mem_divisorsAntidiagonal.mp ha).1
    have hb' := (Nat.mem_divisorsAntidiagonal.mp hb).1
    have hpos : 0 < a.2 := Nat.pos_of_dvd_of_pos ⟨a.1, by rw [← ha', mul_comm]⟩ hd
    refine Prod.ext ?_ he
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc
      a.1*a.2 = d := ha'
      _ = b.1*b.2 := hb'.symm
      _ = b.1*a.2 := by rw [he]
  have hs : (d.divisorsAntidiagonal.image Prod.snd) ⊆ d.divisors := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact Nat.mem_divisors.mpr ⟨⟨p.1, by rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, mul_comm]⟩,hd.ne'⟩
  rw [← card_image_of_injOn hi]
  exact card_le_card hs

/-- Full row L1 bound. Uses only Möbius inversion and exact class counting. -/
theorem shiftedRow_l1_le (d N : ℕ) (hd : 0 < d) :
    (∑ b ∈ range d, ‖shiftedRow d N b‖) ≤ (d : ℝ)*(d.divisors.card : ℝ) := by
  calc
    _ ≤ ∑ b ∈ range d, ∑ p ∈ d.divisorsAntidiagonal,
        (if p.2 ∣ N+d-b then (p.2 : ℝ) else 0) := by
      apply sum_le_sum
      intro b hb
      rw [← shiftedRow_add_modulus d N b hd,
        shiftedRow_eq_ramanujan d (N+d) b (by have := mem_range.mp hb; omega),
        ramanujan_moebius_formula d (N+d-b) hd]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro p hp
      rw [norm_mul]
      split_ifs with h
      · rw [Complex.norm_natCast]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (GoldbachDensity.norm_moebius_le p.1) (show 0 ≤ (p.2 : ℝ) by positivity)
      · simp
    _ = ∑ p ∈ d.divisorsAntidiagonal,
        (p.2 : ℝ) * (((range d).filter (fun b => p.2 ∣ N+d-b)).card : ℝ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      rw [← sum_filter]
      rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ _p ∈ d.divisorsAntidiagonal, (d : ℝ) := by
      apply sum_le_sum
      intro p hp
      have hdiv : p.2 ∣ d := ⟨p.1,by rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, mul_comm]⟩
      -- Explicit multiplication orientation avoids ambiguity in rewriting.
      have h' : p.2 * ((range d).filter (fun b => p.2 ∣ N+d-b)).card ≤ d := by
        calc
          _ ≤ p.2*(d/p.2) := Nat.mul_le_mul_left _ (reflected_divisor_card_le d p.2 N hd hdiv)
          _ = d := by rw [mul_comm, Nat.div_mul_cancel hdiv]
      exact_mod_cast h'
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast antidiagonal_card_le d hd) (by positivity)

/-- Weighted reduced row, with the certified logarithmic totient estimate. -/
theorem rowWeight_le (d N : ℕ) (hd : 0 < d) :
    rowWeight d N ≤ Real.exp 6 * (1+Real.log (d : ℝ)) * (d.divisors.card : ℝ) := by
  have hphi : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> rw [h] <;> norm_num
  have hw : ‖moebiusWeight d‖ ≤ 1/(d.totient : ℝ) := by
    rw [moebiusWeight, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hphi]
    exact div_le_div_of_nonneg_right hmu hphi.le
  have hsub : reducedNumerators d ⊆ range d := filter_subset _ _
  have hr : (∑ b ∈ reducedNumerators d, ‖shiftedRow d N b‖) ≤ (d : ℝ)*(d.divisors.card : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans (shiftedRow_l1_le d N hd)
  unfold rowWeight
  calc
    _ ≤ (1/(d.totient : ℝ))*((d : ℝ)*(d.divisors.card : ℝ)) :=
      mul_le_mul hw hr (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = ((d : ℝ)/(d.totient : ℝ))*(d.divisors.card : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Horizon.LogArcs.totient_ratio_log d hd) (by positivity)

/-- Exact divisor-pair reindexing, applicable to both counting and harmonics. -/
theorem divisor_factor_sum (D : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 D, ∑ e ∈ n.divisors, f n) =
      ∑ a ∈ Icc 1 D, ∑ b ∈ Icc 1 (D/a), f (a*b) := by
  have h1 : (∑ n ∈ Icc 1 D, ∑ e ∈ n.divisors, f n) = ∑ p ∈ divisorPairs D, f p.1 :=
    (Finset.sum_finset_product (divisorPairs D) (Icc 1 D) Nat.divisors (mem_divisorPairs_rows D)
      (f := fun p => f p.1)).symm
  have h2 : (∑ a ∈ Icc 1 D, ∑ b ∈ Icc 1 (D/a), f (a*b)) = ∑ p ∈ factorPairs D, f (p.1*p.2) :=
    (Finset.sum_finset_product (factorPairs D) (Icc 1 D) (fun a => Icc 1 (D/a)) (mem_factorPairs_rows D)
      (f := fun p => f (p.1*p.2))).symm
  rw [h1, h2]
  refine sum_bij' (fun p _ => (p.2,p.1/p.2)) (fun p _ => (p.1*p.2,p.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hn,he⟩ := (mem_divisorPairs_rows D p).mp hp
    have hnp := (mem_Icc.mp hn).1
    have hdiv := (Nat.mem_divisors.mp he).1
    have hep := Nat.pos_of_dvd_of_pos hdiv hnp
    have hle := Nat.le_of_dvd hnp hdiv
    apply (mem_factorPairs_rows D _).mpr
    exact ⟨mem_Icc.mpr ⟨hep,hle.trans (mem_Icc.mp hn).2⟩,
      mem_Icc.mpr ⟨Nat.div_pos hle hep,Nat.div_le_div_right (mem_Icc.mp hn).2⟩⟩
  · intro p hp
    obtain ⟨ha,hb⟩ := (mem_factorPairs_rows D p).mp hp
    have hap := (mem_Icc.mp ha).1
    have hbp := (mem_Icc.mp hb).1
    have hpos := Nat.mul_pos hap hbp
    have hle : p.1*p.2 ≤ D := by
      simpa [mul_comm] using (Nat.le_div_iff_mul_le hap).mp (mem_Icc.mp hb).2
    exact (mem_divisorPairs_rows D _).mpr ⟨mem_Icc.mpr ⟨hpos,hle⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hpos.ne'⟩⟩
  · intro p hp
    have hdiv := (Nat.mem_divisors.mp ((mem_divisorPairs_rows D p).mp hp).2).1
    exact Prod.ext (by rw [mul_comm, Nat.div_mul_cancel hdiv]) rfl
  · intro p hp
    have hap := (mem_Icc.mp ((mem_factorPairs_rows D p).mp hp).1).1
    refine Prod.ext rfl ?_
    change p.1*p.2/p.1 = p.2
    rw [mul_comm]
    exact Nat.mul_div_cancel _ hap
  · intro p hp
    have hdiv := (Nat.mem_divisors.mp ((mem_divisorPairs_rows D p).mp hp).2).1
    dsimp only
    rw [mul_comm p.2, Nat.div_mul_cancel hdiv]

theorem harmonic_budget (D : ℕ) (hD : 1 ≤ D) :
    (∑ a ∈ Icc 1 D, 1/(a : ℝ)) ≤ 1+Real.log (D : ℝ) := by
  have h := harmonic_le_one_add_log D
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa only [one_div] using h

theorem divisor_count_sum_le (D : ℕ) (hD : 1 ≤ D) :
    (∑ n ∈ Icc 1 D, (n.divisors.card : ℝ)) ≤ (D : ℝ)*(1+Real.log (D : ℝ)) := by
  -- The exact cardinal of Icc 1 m is m.
  have hcard (m : ℕ) : (Icc 1 m).card = m := by simp [Nat.card_Icc]
  have hEq : (∑ n ∈ Icc 1 D, (n.divisors.card : ℝ)) = ∑ a ∈ Icc 1 D, ((D/a : ℕ) : ℝ) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one, hcard] using divisor_factor_sum D (fun _ => (1 : ℝ))
  rw [hEq]
  calc
    _ ≤ ∑ a ∈ Icc 1 D, (D : ℝ)*(1/(a : ℝ)) := by
      apply sum_le_sum
      intro a ha
      have hap := (mem_Icc.mp ha).1
      have hmul : D/a*a ≤ D := Nat.div_mul_le_self _ _
      have haR : 0 < (a : ℝ) := by exact_mod_cast hap
      rw [mul_one_div]
      exact (le_div_iff₀ haR).mpr (by exact_mod_cast hmul)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (harmonic_budget D hD) (by positivity)

theorem divisor_harmonic_sum_le (D : ℕ) (hD : 1 ≤ D) :
    (∑ n ∈ Icc 1 D, (n.divisors.card : ℝ)/(n : ℝ)) ≤ (1+Real.log (D : ℝ))^2 := by
  have he : (∑ n ∈ Icc 1 D, (n.divisors.card : ℝ)/(n : ℝ)) =
      ∑ a ∈ Icc 1 D, ∑ b ∈ Icc 1 (D/a), 1/((a*b : ℕ) : ℝ) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one_div] using divisor_factor_sum D (fun n => 1/(n : ℝ))
  rw [he]
  calc
    _ ≤ ∑ a ∈ Icc 1 D, ∑ b ∈ Icc 1 D, 1/((a*b : ℕ) : ℝ) := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum_of_subset_of_nonneg
      · intro b hb
        exact mem_Icc.mpr ⟨(mem_Icc.mp hb).1,(mem_Icc.mp hb).2.trans (Nat.div_le_self ..)⟩
      · intro b hb hnot
        positivity
    _ = ∑ a ∈ Icc 1 D, ∑ b ∈ Icc 1 D, (1/(a : ℝ))*(1/(b : ℝ)) := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      rw [Nat.cast_mul, div_mul_div_comm, one_mul]
    _ = (∑ a ∈ Icc 1 D, 1/(a : ℝ))^2 := by
      rw [pow_two, sum_mul]
      simp_rw [mul_sum]
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (harmonic_budget D hD) 2

theorem rowWeight_sum_le (D N : ℕ) (hD : 1 ≤ D) :
    (∑ d ∈ Icc 1 D, rowWeight d N) ≤ Real.exp 6*(D : ℝ)*(1+Real.log (D : ℝ))^2 := by
  calc
    _ ≤ ∑ d ∈ Icc 1 D, (Real.exp 6*(1+Real.log (D : ℝ)))*(d.divisors.card : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hp := (mem_Icc.mp hd).1
      have hlog : Real.log (d : ℝ) ≤ Real.log (D : ℝ) :=
        Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast (mem_Icc.mp hd).2)
      exact (rowWeight_le d N hp).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog) (by positivity)) (by positivity))
    _ ≤ _ := by
      rw [← mul_sum]
      have hh := mul_le_mul_of_nonneg_left (divisor_count_sum_le D hD)
        (show 0 ≤ Real.exp 6*(1+Real.log (D : ℝ)) from mul_nonneg (by positivity) (by linarith [Real.log_nonneg (by exact_mod_cast hD : (1 : ℝ) ≤ D)]))
      convert hh using 1 <;> ring

theorem rowWeight_div_sum_le (D N : ℕ) (hD : 1 ≤ D) :
    (∑ d ∈ Icc 1 D, rowWeight d N/(d : ℝ)) ≤ Real.exp 6*(1+Real.log (D : ℝ))^3 := by
  calc
    _ ≤ ∑ d ∈ Icc 1 D, (Real.exp 6*(1+Real.log (D : ℝ)))*((d.divisors.card : ℝ)/(d : ℝ)) := by
      apply sum_le_sum
      intro d hd
      have hp := (mem_Icc.mp hd).1
      have hlog : Real.log (d : ℝ) ≤ Real.log (D : ℝ) :=
        Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast (mem_Icc.mp hd).2)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right ((rowWeight_le d N hp).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog) (by positivity)) (by positivity))) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      have hh := mul_le_mul_of_nonneg_left (divisor_harmonic_sum_le D hD)
        (show 0 ≤ Real.exp 6*(1+Real.log (D : ℝ)) from mul_nonneg (by positivity) (by linarith [Real.log_nonneg (by exact_mod_cast hD : (1 : ℝ) ≤ D)]))
      convert hh using 1 <;> ring

theorem finite_main_log_budgets (S : Finset ℕ) (D N : ℕ) (U V : ℝ) (hD : 1 ≤ D)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hS : ∀ d ∈ Icc 1 D, ∀ r ∈ S, r ≤ N ∧ d.Coprime r)
    (he : ∀ d ∈ Icc 1 D, ∀ b ∈ reducedNumerators d,
      |classCount S d b - (S.card : ℝ)/(d.totient : ℝ)| ≤ U + V/(d : ℝ)) :
    ‖(∑ r ∈ S, fullModel D (N-r)) - (S.card : ℂ)*Horizon.ChannelMain.truncatedSingular D N‖ ≤
      U*(Real.exp 6*(D : ℝ)*(1+Real.log (D : ℝ))^2) + V*(Real.exp 6*(1+Real.log (D : ℝ))^3) :=
  (finite_main_two_budget S D N U V hS he).trans (add_le_add
    (mul_le_mul_of_nonneg_left (rowWeight_sum_le D N hD) hU)
    (mul_le_mul_of_nonneg_left (rowWeight_div_sum_le D N hD) hV))
end Horizon.RowBudget
