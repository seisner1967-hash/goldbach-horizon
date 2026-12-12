/- SPDX-License-Identifier: Apache-2.0
T264-C1: finite rational main term and the central-channel signal bridge.
Candidate, not compiled in the delivery environment. No new axioms.
-/
import HorizonWeightLocal
import HorizonChannelMass
import HorizonPrimeDefect
import HorizonDampedModel

open Finset Complex
open scoped BigOperators Classical ComplexConjugate
noncomputable section
namespace Horizon.ChannelMain
open Horizon.Ramanujan Horizon.Frequency Horizon.Fourier Horizon.DampedModel
open Horizon.TwoChannels Horizon.CompactWeight

/-- Signed argument avoids truncated subtraction when forming a residue row. -/
def shiftedRow (d N b : ℕ) : ℂ :=
  ∑ a ∈ reducedNumerators d, phase (((N : ℝ) - (b : ℝ)) * ((a : ℝ) / (d : ℝ)))

theorem phase_neg_conj (t : ℝ) : phase (-t) = conj (phase t) := by
  have hn : phase t ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_norm]; norm_num)
  have h : phase (-t) * phase t = 1 := by
    rw [← phase_add, neg_add_cancel]
    simp [phase]
  rw [← Complex.inv_eq_conj (phase_norm t)]
  rw [← one_div]
  exact (eq_div_iff hn).2 h

/-- Reality of the coprime Ramanujan row gives the signed character sum. -/
theorem reduced_phase_neg_sum (d a : ℕ) (hd : 0 < d) (ha : d.Coprime a) :
    (∑ b ∈ reducedNumerators d, phase (-((b : ℝ) * ((a : ℝ) / (d : ℝ))))) =
      (ArithmeticFunction.moebius d : ℂ) := by
  simp_rw [phase_neg_conj, ← wave_phase]
  rw [← map_sum]
  have he : (∑ b ∈ reducedNumerators d, wave d a b) = ramanujan d a := by
    unfold ramanujan
    apply sum_congr rfl
    intro b hb
    rw [wave_exp, wave_exp, mul_comm (b : ℝ) (a : ℝ)]
  rw [he, ramanujan_coprime d a hd ha]
  simp

/-- The reduced-class average, with no prime-distribution input. -/
theorem shiftedRow_sum (d N : ℕ) (hd : 0 < d) :
    (∑ b ∈ reducedNumerators d, shiftedRow d N b) =
      (ArithmeticFunction.moebius d : ℂ) * ramanujan d N := by
  unfold shiftedRow
  rw [sum_comm]
  calc
    _ = ∑ a ∈ reducedNumerators d, phase ((N : ℝ) * ((a : ℝ) / (d : ℝ))) *
        ∑ b ∈ reducedNumerators d, phase (-((b : ℝ) * ((a : ℝ) / (d : ℝ)))) := by
      apply sum_congr rfl
      intro a ha
      rw [mul_sum]
      apply sum_congr rfl
      intro b hb
      rw [show ((N : ℝ) - (b : ℝ)) * ((a : ℝ) / (d : ℝ)) =
        (N : ℝ) * ((a : ℝ) / (d : ℝ)) + -((b : ℝ) * ((a : ℝ) / (d : ℝ))) by ring,
        phase_add]
    _ = _ := by
      unfold ramanujan
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      rw [reduced_phase_neg_sum d a hd (mem_filter.mp ha).2, ← wave_phase, mul_comm]

/-- Shifted row equals the ordinary reflected row whenever subtraction is exact. -/
theorem shiftedRow_eq_ramanujan (d N r : ℕ) (hr : r ≤ N) :
    shiftedRow d N r = ramanujan d (N-r) := by
  unfold shiftedRow ramanujan
  apply sum_congr rfl
  intro a ha
  rw [wave_phase, Nat.cast_sub hr]

/-- Periodicity in the subtracted argument, including non-reduced residues. -/
theorem shiftedRow_mod (d N r : ℕ) (hd : 0 < d) :
    shiftedRow d N r = shiftedRow d N (r % d) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdecomp : (r : ℝ) = (r % d : ℕ) + (d : ℝ) * (r / d : ℕ) := by
    exact_mod_cast (Nat.mod_add_div r d).symm
  unfold shiftedRow
  apply sum_congr rfl
  intro a ha
  have he : ((N : ℝ) - (r : ℝ)) * ((a : ℝ) / (d : ℝ)) =
      ((N : ℝ) - (r % d : ℕ)) * ((a : ℝ) / (d : ℝ)) +
        ((-((r / d : ℕ) : ℤ) * (a : ℤ) : ℤ) : ℝ) := by
    rw [hdecomp]
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
    field_simp <;> ring
  rw [he, phase_add, phase_int, mul_one]

/-- Counts in residue classes and the exact finite singular series. -/
def classCount (S : Finset ℕ) (d b : ℕ) : ℝ := ((S.filter (fun r => r % d = b)).card : ℝ)
def truncatedSingular (D N : ℕ) : ℂ :=
  ∑ d ∈ Icc 1 D, moebiusWeight d * ((ArithmeticFunction.moebius d : ℂ) / (d.totient : ℂ)) * ramanujan d N

/-- If all elements are reduced, grouping by residue is exact. -/
theorem row_group (S : Finset ℕ) (d N : ℕ) (hd : 0 < d)
    (hS : ∀ r ∈ S, r ≤ N ∧ d.Coprime r) :
    (∑ r ∈ S, ramanujan d (N-r)) =
      ∑ b ∈ reducedNumerators d, (classCount S d b : ℂ) * shiftedRow d N b := by
  have hm : ∀ r ∈ S, r % d ∈ reducedNumerators d := by
    intro r hr
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
    have hc := (hS r hr).2
    have he : d.Coprime (r % d + d * (r / d)) := by
      rw [Nat.mod_add_div]; exact hc
    exact (Nat.coprime_add_mul_left_right d (r % d) (r / d)).1 he
  calc
    _ = ∑ r ∈ S, shiftedRow d N (r % d) := by
      apply sum_congr rfl
      intro r hr
      rw [← shiftedRow_mod d N r hd, shiftedRow_eq_ramanujan d N r (hS r hr).1]
    _ = ∑ b ∈ reducedNumerators d, ∑ r ∈ S.filter (fun r => r % d = b), shiftedRow d N b := by
      calc
        _ = ∑ b ∈ reducedNumerators d, ∑ r ∈ S.filter (fun r => r % d = b), shiftedRow d N (r % d) :=
          (Finset.sum_fiberwise_of_maps_to hm (fun r => shiftedRow d N (r % d))).symm
        _ = _ := by
          apply sum_congr rfl
          intro b hb
          apply sum_congr rfl
          intro r hr
          rw [(mem_filter.mp hr).2]
    _ = _ := by
      apply sum_congr rfl
      intro b hb
      rw [sum_const, nsmul_eq_mul]
      simp [classCount]

/-- A single row's discrepancy from the uniform reduced-class average. -/
theorem row_discrepancy (S : Finset ℕ) (d N : ℕ) (hd : 0 < d)
    (hS : ∀ r ∈ S, r ≤ N ∧ d.Coprime r) :
    (∑ r ∈ S, ramanujan d (N-r)) -
      (((S.card : ℝ) / (d.totient : ℝ) : ℝ) : ℂ) *
        ((ArithmeticFunction.moebius d : ℂ) * ramanujan d N) =
      ∑ b ∈ reducedNumerators d,
        ((classCount S d b - (S.card : ℝ) / (d.totient : ℝ) : ℝ) : ℂ) * shiftedRow d N b := by
  rw [row_group S d N hd hS, ← shiftedRow_sum d N hd, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro b hb
  push_cast
  ring

/-- Explicit error budget, without assuming a progression theorem. -/
theorem row_discrepancy_le (S : Finset ℕ) (d N : ℕ) (hd : 0 < d)
    (hS : ∀ r ∈ S, r ≤ N ∧ d.Coprime r) (err : ℝ)
    (he : ∀ b ∈ reducedNumerators d, |classCount S d b - (S.card : ℝ) / (d.totient : ℝ)| ≤ err) :
    ‖(∑ r ∈ S, ramanujan d (N-r)) -
      (((S.card : ℝ) / (d.totient : ℝ) : ℝ) : ℂ) *
        ((ArithmeticFunction.moebius d : ℂ) * ramanujan d N)‖ ≤
      err * ∑ b ∈ reducedNumerators d, ‖shiftedRow d N b‖ := by
  rw [row_discrepancy S d N hd hS]
  apply (norm_sum_le _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (he b hb) (norm_nonneg _)

/-- Exact central plateau: N in [X,2X] and r in its central window. -/
theorem central_weight_one (X N r : ℕ) (hX : 0 < X) (hN : X ≤ N) (hN' : N ≤ 2*X)
    (hr : r ∈ central N) : scaledWeight X (N-r) = 1 := by
  have hh : (N+2)/3 ≤ r ∧ r ≤ (2*N)/3 := mem_Icc.mp hr
  have hl : X ≤ 3*(N-r) := by omega
  have hu : 3*(N-r) ≤ 4*X := by omega
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hll : (X : ℝ) ≤ 3*((N-r : ℕ) : ℝ) := by exact_mod_cast hl
  have huu : 3*((N-r : ℕ) : ℝ) ≤ 4*(X : ℝ) := by exact_mod_cast hu
  unfold scaledWeight
  simp only [W_plateau (((N-r : ℕ) : ℝ)/(X : ℝ)) ((le_div_iff₀ hx).2 (by linarith)) ((div_le_iff₀ hx).2 (by linarith)), Complex.ofReal_one]

/-- The signal minus its finite rational model is the compact residual
    correlation minus the prime-power defect, with the certified sign Λ-F_D. -/
theorem signal_model_decomp (c : Channel) (X N D : ℕ) (hX : 0 < X)
    (hN : X ≤ N) (hN' : N ≤ 2*X) :
    (signal c N : ℂ) - (∑ r ∈ population c N, fullModel D (N-r)) =
      (∑ r ∈ population c N, smoothedResidual D (scaledWeight X) (N-r)) -
      ∑ r ∈ population c N, primeDefect (N-r) := by
  unfold signal
  push_cast
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro r hr
  have hc : r ∈ central N := (mem_filter.mp hr).1
  rw [smoothedResidual, central_weight_one X N r hX hN hN' hc, mul_one]
  unfold Horizon.Frequency.residual primeDefect
  ring

/-- The defect is controlled in L¹ by the rectangle, not by a weaker L² bound. -/
theorem reflected_defect_l1 (S : Finset ℕ) (N : ℕ) (hN : 1 ≤ N)
    (hS : ∀ r ∈ S, r ≤ N) :
    ‖∑ r ∈ S, primeDefect (N-r)‖ ≤
      (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) * Real.log (N : ℝ) := by
  let A := S.filter (fun r => primeDefect (N-r) ≠ 0)
  have he : (∑ r ∈ S, primeDefect (N-r)) = ∑ r ∈ A, primeDefect (N-r) := by
    unfold A
    rw [sum_filter]
    apply sum_congr rfl
    intro r hr
    by_cases h : primeDefect (N-r) = 0 <;> simp [h]
  have hi : Set.InjOn (fun r : ℕ => N-r) ↑A := by
    intro r hr s hs heq
    change N-r = N-s at heq
    have h1 := hS r (mem_filter.mp hr).1
    have h2 := hS s (mem_filter.mp hs).1
    omega
  have hs : A.image (fun r => N-r) ⊆ powerRectangle N := by
    intro n hn
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hn
    exact primeDefect_support N (N-r) (Nat.sub_le _ _) (mem_filter.mp hr).2
  have hc : A.card ≤ Nat.sqrt N * Nat.log 2 N := by
    rw [← card_image_of_injOn hi]
    exact (card_le_card hs).trans (powerRectangle_card N)
  rw [he]
  calc
    _ ≤ ∑ r ∈ A, ‖primeDefect (N-r)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ A, Real.log (N : ℝ) := by
      apply sum_le_sum
      intro r hr
      exact primeDefect_norm_le N (N-r) hN (Nat.sub_le _ _)
    _ = (A.card : ℝ) * Real.log (N : ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hN))
      exact_mod_cast hc

/-- Full finite main-term discrepancy as a sum of denominator errors. -/
theorem finite_main_discrepancy (S : Finset ℕ) (D N : ℕ) :
    (∑ r ∈ S, fullModel D (N-r)) - (S.card : ℂ) * truncatedSingular D N =
      ∑ d ∈ Icc 1 D, moebiusWeight d *
        ((∑ r ∈ S, ramanujan d (N-r)) -
          (((S.card : ℝ) / (d.totient : ℝ) : ℝ) : ℂ) *
            ((ArithmeticFunction.moebius d : ℂ) * ramanujan d N)) := by
  unfold fullModel truncatedSingular
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  rw [← mul_sum]
  push_cast
  ring

/-- Finite main-term bound from the individual reduced class discrepancies.
No claim that these discrepancies have already been proved under GRH. -/
theorem finite_main_error_le (S : Finset ℕ) (D N : ℕ) (err : ℕ → ℝ)
    (hS : ∀ d ∈ Icc 1 D, ∀ r ∈ S, r ≤ N ∧ d.Coprime r)
    (he : ∀ d ∈ Icc 1 D, ∀ b ∈ reducedNumerators d,
      |classCount S d b - (S.card : ℝ) / (d.totient : ℝ)| ≤ err d) :
    ‖(∑ r ∈ S, fullModel D (N-r)) - (S.card : ℂ) * truncatedSingular D N‖ ≤
      ∑ d ∈ Icc 1 D, ‖moebiusWeight d‖ *
        (err d * ∑ b ∈ reducedNumerators d, ‖shiftedRow d N b‖) := by
  rw [finite_main_discrepancy]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro d hd
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (row_discrepancy_le S d N (mem_Icc.mp hd).1 (hS d hd) (err d) (he d hd)) (norm_nonneg _)

end Horizon.ChannelMain
