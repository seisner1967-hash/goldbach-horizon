/- SPDX-License-Identifier: Apache-2.0
T263-E: finite all-start prefix assembly. Candidate; not kernel-checked here.
Prachar remains an explicit hypothesis. The prime-power defect is an exact
finite sum, not a new analytic axiom. -/
import HorizonQuarterArithmetic
import HorizonTwoChannels

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Ramanujan
open Horizon.Prachar

def fullModel (D n : ℕ) : ℂ :=
  ∑ d ∈ Icc 1 D, moebiusWeight d * ramanujan d n

def mangoldtC (n : ℕ) : ℂ := Complex.ofReal (ArithmeticFunction.vonMangoldt n)

def primeDefect (n : ℕ) : ℂ := mangoldtC n - Complex.ofReal (Horizon.TwoChannels.theta n)

def defectEnergy (X : ℕ) : ℝ := ∑ n ∈ range (3*X+1), ‖primeDefect n‖^2

def completePrefix (m J x : ℕ) : ℂ :=
  ∑ j ∈ range J, (mangoldtC (x+m*(j+1)) - completeStride m (x+m*(j+1)))

def fullPrefix (m D J x : ℕ) : ℂ :=
  ∑ j ∈ range J, (mangoldtC (x+m*(j+1)) - fullModel D (x+m*(j+1)))

/-- Splitting the finite rational model uses only the divisor condition. -/
theorem fullModel_eq_stride_add_nondiv (m D x : ℕ) (hm : 0 < m) :
    fullModel D x = strideModel m D x + nondivModel m D x := by
  have hs : m.divisors.filter (fun d => d ≤ D) = (Icc 1 D).filter (fun d => d ∣ m) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hdiv,_⟩,hle⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdiv hm,hle⟩,hdiv⟩
    · rintro ⟨⟨_,hle⟩,hdiv⟩
      exact ⟨⟨hdiv,hm.ne'⟩,hle⟩
  unfold fullModel strideModel nondivModel nondivRows
  rw [hs, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  by_cases h : d ∣ m <;> simp [h]

/-- Reduced starts: exact equality to the real upstream prefix error. -/
theorem completePrefix_reduced (m J x : ℕ) (hm : 0 < m) (hc : m.Coprime x) :
    completePrefix m J x = Complex.ofReal (prefixError m J x) := by
  have hmodel : ∀ j ∈ range J, completeStride m (x+m*(j+1)) =
      Complex.ofReal ((m : ℝ)/(m.totient : ℝ)) := by
    intro j hj
    exact completeStride_coprime m _ hm ((Nat.coprime_add_mul_left_right m x (j+1)).2 hc)
  unfold completePrefix prefixError
  rw [sum_sub_distrib]
  have hs : (∑ j ∈ range J, completeStride m (x+m*(j+1))) =
      (J : ℂ) * Complex.ofReal ((m : ℝ)/(m.totient : ℝ)) := by
    calc
      _ = ∑ _j ∈ range J, Complex.ofReal ((m : ℝ)/(m.totient : ℝ)) := sum_congr rfl hmodel
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  rw [hs]
  unfold mangoldtC
  push_cast
  ring

/-- On nonreduced progressions past the modulus, theta vanishes. -/
theorem theta_nonreduced_zero (m n : ℕ) (hm : 0 < m) (hn : m < n)
    (hc : ¬ m.Coprime n) : Horizon.TwoChannels.theta n = 0 := by
  unfold Horizon.TwoChannels.theta
  apply if_neg
  intro hp
  have hnd : ¬ n ∣ m := fun hd => (not_le_of_gt hn) (Nat.le_of_dvd hm hd)
  exact hc ((hp.coprime_iff_not_dvd.mpr hnd).symm)

/-- The exceptional support is contained in the prime-power defect. -/
theorem completePrefix_nonreduced (m J x : ℕ) (hm : 0 < m) (hx : 0 < x)
    (hc : ¬ m.Coprime x) :
    completePrefix m J x = ∑ j ∈ range J, primeDefect (x+m*(j+1)) := by
  unfold completePrefix
  apply sum_congr rfl
  intro j hj
  have hmj : m ≤ m*(j+1) := by
    simpa using Nat.mul_le_mul_left m (show 1 ≤ j+1 by omega)
  have hn : m < x+m*(j+1) := by omega
  have hnc : ¬ m.Coprime (x+m*(j+1)) := fun h =>
    hc ((Nat.coprime_add_mul_left_right m x (j+1)).1 h)
  rw [completeStride_all _ _ hm, if_neg hnc, primeDefect,
    theta_nonreduced_zero m _ hm hn hnc, Complex.ofReal_zero]

/-- Cauchy-Schwarz for a finite complex sum. -/
theorem prefix_norm_sq_le (J : ℕ) (z : ℕ → ℂ) :
    ‖∑ j ∈ range J, z j‖^2 ≤ (J : ℝ)*∑ j ∈ range J, ‖z j‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (range J) z) 2
  apply h.trans
  simpa using (sum_mul_sq_le_sq_mul_sq (range J) (fun _ => (1 : ℝ)) (fun j => ‖z j‖))

/-- A translated sum is a subsum of the full energy, by an injection. -/
theorem defect_translate_le (X t : ℕ) (S : Finset ℕ)
    (hS : ∀ x ∈ S, x+t ≤ 3*X) :
    (∑ x ∈ S, ‖primeDefect (x+t)‖^2) ≤ defectEnergy X := by
  have hi : Set.InjOn (fun x : ℕ => x+t) (↑S : Set ℕ) := by
    intro a ha b hb hab
    exact Nat.add_right_cancel hab
  have hsub : S.image (fun x => x+t) ⊆ range (3*X+1) := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le (hS x hx))
  unfold defectEnergy
  calc
    _ = ∑ n ∈ S.image (fun x => x+t), ‖primeDefect n‖^2 := by
      rw [sum_image hi]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

/-- Summing all translated defects costs at most J² times the full budget. -/
theorem nonreduced_complete_energy (m J X : ℕ) (hm : 0 < m) (S : Finset ℕ)
    (hS : ∀ x ∈ S, 0 < x ∧ x ≤ 2*X ∧ ¬ m.Coprime x) (hstep : m*J ≤ X) :
    (∑ x ∈ S, ‖completePrefix m J x‖^2) ≤ (J : ℝ)^2*defectEnergy X := by
  calc
    _ ≤ ∑ x ∈ S, (J : ℝ)*∑ j ∈ range J, ‖primeDefect (x+m*(j+1))‖^2 := by
      apply sum_le_sum
      intro x hx
      rw [completePrefix_nonreduced m J x hm (hS x hx).1 (hS x hx).2.2]
      exact prefix_norm_sq_le J _
    _ = (J : ℝ)*∑ j ∈ range J, ∑ x ∈ S, ‖primeDefect (x+m*(j+1))‖^2 := by
      rw [← mul_sum]
      congr 1
      exact sum_comm
    _ ≤ (J : ℝ)*∑ _j ∈ range J, defectEnergy X := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro j hj
      apply defect_translate_le
      intro x hx
      have hh : m*(j+1) ≤ m*J := Nat.mul_le_mul_left m (by simpa using Nat.succ_le_of_lt (mem_range.mp hj))
      have := (hS x hx).2.1
      omega
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- Every reduced start belongs to at least one of the unit-indexed classes.
No analytic input is used in the reindexing inequality. -/
theorem reduced_energy_le_classes (m Y J : ℕ) [NeZero m] (S : Finset ℕ)
    (hS : S ⊆ Icc Y (2*Y)) :
    (∑ x ∈ S.filter (m.Coprime ·), (prefixError m J x)^2) ≤
      ∑ a : (ZMod m)ˣ, ∑ x ∈ classStarts a Y, (prefixError m J x)^2 := by
  classical
  simp only [classStarts, sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ x ∈ S, ∑ a : (ZMod m)ˣ,
        if (x : ZMod m) = a then (prefixError m J x)^2 else 0 := by
      apply sum_le_sum
      intro x hx
      by_cases hc : m.Coprime x
      · let a : (ZMod m)ˣ := ZMod.unitOfCoprime x hc.symm
        have ha : (x : ZMod m) = (a : ZMod m) := by simp [a]
        rw [if_pos hc]
        have hh := Finset.single_le_sum (f := fun b : (ZMod m)ˣ =>
          if (x : ZMod m) = b then (prefixError m J x)^2 else 0)
          (fun b _ => by split_ifs <;> positivity) (mem_univ a)
        simpa only [if_pos ha] using hh
      · rw [if_neg hc]
        exact sum_nonneg fun a _ => by split_ifs <;> positivity
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS (fun x _ _ =>
      sum_nonneg fun a _ => by split_ifs <;> positivity)

/-- General complete-prefix bound with the reduced-start budget explicit. -/
theorem completePrefix_energy_of_reduced (m J X : ℕ) (hm : 0 < m) (S : Finset ℕ)
    (hS : ∀ x ∈ S, 0 < x ∧ x ≤ 2*X) (hstep : m*J ≤ X) (P : ℝ)
    (hP : (∑ x ∈ S.filter (m.Coprime ·), (prefixError m J x)^2) ≤ P) :
    (∑ x ∈ S, ‖completePrefix m J x‖^2) ≤ P+(J : ℝ)^2*defectEnergy X := by
  have hred : (∑ x ∈ S.filter (m.Coprime ·), ‖completePrefix m J x‖^2) ≤ P := by
    calc
      _ = ∑ x ∈ S.filter (m.Coprime ·), (prefixError m J x)^2 := by
        apply sum_congr rfl
        intro x hx
        rw [completePrefix_reduced m J x hm (mem_filter.mp hx).2,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ _ := hP
  have hnon := nonreduced_complete_energy m J X hm (S.filter (fun x => ¬ m.Coprime x))
    (fun x hx => ⟨(hS x (mem_filter.mp hx).1).1,(hS x (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩) hstep
  have hsplit : (∑ x ∈ S, ‖completePrefix m J x‖^2) =
      (∑ x ∈ S.filter (m.Coprime ·), ‖completePrefix m J x‖^2) +
      ∑ x ∈ S.filter (fun x => ¬ m.Coprime x), ‖completePrefix m J x‖^2 := by
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    by_cases hc : m.Coprime x <;> simp [hc]
  rw [hsplit]
  exact add_le_add hred hnon

/-- Assemble the three contributions on arbitrary finite starts in (0,2X]. -/
theorem fullPrefix_energy_of_reduced (m D J X : ℕ) (hm : 0 < m) (hmX : m ≤ X)
    (hD : 1 ≤ D) (S : Finset ℕ) (hS : ∀ x ∈ S, 0 < x ∧ x ≤ 2*X)
    (hstep : m*J ≤ X) (P : ℝ)
    (hP : (∑ x ∈ S.filter (m.Coprime ·), (prefixError m J x)^2) ≤ P) :
    (∑ x ∈ S, ‖fullPrefix m D J x‖^2) ≤
      4*(P+(J : ℝ)^2*defectEnergy X) + 12*(J : ℝ)^2*(X : ℝ)*delta m D +
      2*((2*(X : ℝ)+1)+(D : ℝ)^4)*((J : ℝ)*(Real.exp 6*(1+Real.log (D : ℝ)))) := by
  let U (x : ℕ) : ℂ := ∑ j ∈ range J, (mangoldtC (x+m*(j+1)) - strideModel m D (x+m*(j+1)))
  let V (x : ℕ) : ℂ := ∑ j ∈ range J, nondivModel m D (x+m*(j+1))
  have hU : (∑ x ∈ S, ‖U x‖^2) ≤
      2*(P+(J : ℝ)^2*defectEnergy X)+6*(J : ℝ)^2*(X : ℝ)*delta m D := by
    exact stride_prefix_energy_le m D X J hm hmX S (fun x hx => (hS x hx).2)
      mangoldtC _ (completePrefix_energy_of_reduced m J X hm S hS hstep P hP)
  have hV : (∑ x ∈ S, ‖V x‖^2) ≤
      ((2*(X : ℝ)+1)+(D : ℝ)^4)*((J : ℝ)*(Real.exp 6*(1+Real.log (D : ℝ)))) := by
    have hsub : S ⊆ range (2*X+1) := fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hS x hx).2)
    apply (sum_le_sum_of_subset_of_nonneg (f := fun x => ‖V x‖^2) hsub (fun _ _ _ => sq_nonneg _)).trans
    simpa [V, Nat.cast_add, Nat.cast_mul] using nondiv_prefix_log_bound m D J 0 (2*X+1) hD
  have he (x : ℕ) : fullPrefix m D J x = U x - V x := by
    unfold fullPrefix
    dsimp only [U, V]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    rw [fullModel_eq_stride_add_nondiv _ _ _ hm]
    ring
  have hpoint (x : ℕ) : ‖fullPrefix m D J x‖^2 ≤ 2*‖U x‖^2+2*‖V x‖^2 := by
    rw [he]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (U x) (V x)) 2
    nlinarith [sq_nonneg (‖U x‖-‖V x‖)]
  calc
    _ ≤ ∑ x ∈ S, (2*‖U x‖^2+2*‖V x‖^2) := sum_le_sum fun x _ => hpoint x
    _ = 2*(∑ x ∈ S, ‖U x‖^2)+2*(∑ x ∈ S, ‖V x‖^2) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := by linarith

/-- Direct Prachar specialization on a dyadic window, with no hidden axiom. -/
theorem fullPrefix_energy_dyadic (h : PracharReducedPrefix) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m D J X : ℕ) [NeZero m], 1 ≤ D → 1 ≤ J → 3*m*J ≤ X →
    (∑ x ∈ Icc X (2*X), ‖fullPrefix m D J x‖^2) ≤
      4*(C*(X : ℝ)*(J : ℝ)*(1+Real.log (X : ℝ))^4+(J : ℝ)^2*defectEnergy X) +
      12*(J : ℝ)^2*(X : ℝ)*delta m D +
      2*((2*(X : ℝ)+1)+(D : ℝ)^4)*((J : ℝ)*(Real.exp 6*(1+Real.log (D : ℝ)))) := by
  obtain ⟨C,hC,hvar⟩ := h
  refine ⟨C,hC,?_⟩
  intro m D J X _ hD hJ hstep
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmJ : m ≤ m*J := by simpa using Nat.mul_le_mul_left m hJ
  have hstep' : 3*(m*J) ≤ X := by simpa [Nat.mul_assoc] using hstep
  have hmX : m ≤ X := by omega
  have hX : 0 < X := hm.trans_le hmX
  apply fullPrefix_energy_of_reduced m D J X hm hmX hD (Icc X (2*X))
    (fun x hx => ⟨hX.trans_le (mem_Icc.mp hx).1,(mem_Icc.mp hx).2⟩) (by omega)
  exact (reduced_energy_le_classes m X J _ (fun _ hx => hx)).trans (hvar m X J hJ hstep)

end Horizon.Ramanujan
