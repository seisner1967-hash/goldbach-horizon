/- SPDX-License-Identifier: Apache-2.0
T264-C2a: finite smoothing and nonprincipal character interfaces.
Candidate, not compiled in the delivery environment. No new axiom.
The level-change proof uses the public theorem of the pinned Goldbach.tech source.
-/
import HorizonChannelMain
import HorizonSchwartzTransfer
import upstream.GrhGoldbachExceptionDensity

open Finset Complex MeasureTheory
open scoped BigOperators Classical FourierTransform
noncomputable section
namespace Horizon.ProgressionSmooth
open Horizon.ChannelMain Horizon.Ramanujan Horizon.SmoothTransfer
open GoldbachDensity GoldbachDensityCircle

/-- Quotients of the elements of a single residue class in an integer interval
are distinct. This exact bound retains the modulus in the boundary cost. -/
theorem interval_class_card_le (S : Finset ℕ) (d b l u : ℕ)
    (hd : 0 < d) (hS : ∀ n ∈ S, l ≤ n ∧ n ≤ u ∧ n % d = b) :
    S.card ≤ u / d + 1 - l / d := by
  have hi : Set.InjOn (fun n : ℕ => n / d) (S : Set ℕ) := by
    intro n hn m hm he
    change n / d = m / d at he
    have hn' := (hS n hn).2.2
    have hm' := (hS m hm).2.2
    calc
      n = n % d + d * (n / d) := (Nat.mod_add_div n d).symm
      _ = m % d + d * (m / d) := by rw [hn', hm', he]
      _ = m := Nat.mod_add_div m d
  have hs : S.image (fun n => n / d) ⊆ Icc (l / d) (u / d) := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨Nat.div_le_div_right (hS n hn).1,
      Nat.div_le_div_right (hS n hn).2.1⟩
  rw [← card_image_of_injOn hi]
  exact (card_le_card hs).trans (by rw [Nat.card_Icc])

/-- Weighted class count on a common finite universe. -/
def weightedClass (S : Finset ℕ) (d b : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ n ∈ S.filter (fun n => n % d = b), w n

/-- If two weights differ by at most one and only in the transition set B,
the change of a class count is controlled by the number of boundary integers. -/
theorem weightedClass_boundary (S B : Finset ℕ) (d b : ℕ) (v w : ℕ → ℝ)
    (h : ∀ n ∈ S, |v n - w n| ≤ if n ∈ B then 1 else 0) :
    |weightedClass S d b v - weightedClass S d b w| ≤
      ((B.filter (fun n => n % d = b)).card : ℝ) := by
  unfold weightedClass
  rw [← sum_sub_distrib, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑ n ∈ S.filter (fun n => n % d = b), ‖v n - w n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ S.filter (fun n => n % d = b), (if n ∈ B then (1 : ℝ) else 0) := by
      apply sum_le_sum
      intro n hn
      rw [Real.norm_eq_abs]
      exact h n (mem_filter.mp hn).1
    _ = ∑ n ∈ (S.filter (fun n => n % d = b)).filter (fun n => n ∈ B), (1 : ℝ) := by
      rw [← sum_filter]
    _ ≤ ∑ n ∈ B.filter (fun n => n % d = b), (1 : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact mem_filter.mpr ⟨(mem_filter.mp hn).2, (mem_filter.mp (mem_filter.mp hn).1).2⟩
      · intro n hn hnot
        norm_num
    _ = _ := by simp

/-- Centering by a finite mean costs at most twice the pointwise smoothing
error. A nonprincipal character estimate may therefore be used directly. -/
theorem centered_perturbation {ι : Type*} (S : Finset ι) (i : ι) (v w : ι → ℝ)
    (A B : ℝ) (hi : i ∈ S) (hB : 0 ≤ B)
    (h : ∀ j ∈ S, |v j - w j| ≤ B)
    (hw : |w i - (∑ j ∈ S, w j) / (S.card : ℝ)| ≤ A) :
    |v i - (∑ j ∈ S, v j) / (S.card : ℝ)| ≤ A + 2 * B := by
  have hp : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
  have hmean : |((∑ j ∈ S, v j) - ∑ j ∈ S, w j) / (S.card : ℝ)| ≤ B := by
    rw [abs_div, abs_of_pos hp, ← sum_sub_distrib]
    apply (div_le_iff₀ hp).2
    calc
      _ ≤ ∑ j ∈ S, |v j - w j| := by simpa only [Real.norm_eq_abs] using
        (norm_sum_le S (fun j => v j - w j))
      _ ≤ ∑ _j ∈ S, B := sum_le_sum h
      _ = B * (S.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [show v i - (∑ j ∈ S, v j) / (S.card : ℝ) =
    (w i - (∑ j ∈ S, w j) / (S.card : ℝ)) +
    ((v i - w i) - ((∑ j ∈ S, v j) - ∑ j ∈ S, w j) / (S.card : ℝ)) by ring]
  calc
    _ ≤ |w i - (∑ j ∈ S, w j) / (S.card : ℝ)| +
        |(v i - w i) - ((∑ j ∈ S, v j) - ∑ j ∈ S, w j) / (S.card : ℝ)| := abs_add_le _ _
    _ ≤ A + (B + B) := by
      apply add_le_add hw
      rw [sub_eq_add_neg]
      apply (abs_add_le _ _).trans
      rw [abs_neg]
      exact add_le_add (h i hi) hmean
    _ = _ := by ring

/-- A version of the certified Schwartz transfer with a frequency-dependent
majorant, rather than a uniform sup. Integrability of the product is explicit. -/
theorem multiplier_envelope_bound (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖))
    (psi : SchwartzMap ℝ ℂ) (X alpha : ℝ) (B : ℝ → ℝ)
    (hI : Integrable (fun t : ℝ => B t * ‖psi t‖))
    (hB : ∀ t : ℝ, ‖twistSeries a (alpha - t / X)‖ ≤ B t) :
    ‖∑' n : ℕ, a n * Horizon.Frequency.phase ((n : ℝ) * alpha) *
        (𝓕 psi) ((n : ℝ) / X)‖ ≤ ∫ t : ℝ, B t * ‖psi t‖ := by
  rw [multiplier_identity a ha psi X alpha]
  apply norm_integral_le_of_norm_le hI
  exact Filter.Eventually.of_forall fun t => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB t) (norm_nonneg _)

/-- Level change for nonprincipal characters: the inducing primitive
character is nonprincipal too. No use of the additive sqrt(phi) loss. -/
theorem nonprincipal_sequence_bound (q : ℕ) [NeZero q] {X : ℝ} (hX : 1 ≤ X)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ = ‖mangoldtWeight X n‖)
    (B : ℝ) (hprim : ∀ (d : ℕ) [NeZero d], d ∣ q →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 →
        ‖sequenceTwist χ w‖ ≤ B)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖sequenceTwist χ w‖ ≤ badMass q X + B := by
  have : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q)).ne'⟩
  have hc := sequenceTwist_changeLevel χ.conductor_dvd_level χ.primitiveCharacter hX w hw
  rw [χ.changeLevel_primitiveCharacter] at hc
  have hnp : χ.primitiveCharacter ≠ 1 := by
    intro he
    apply hχ
    have heq : χ = 1 ↔ χ.primitiveCharacter = 1 := by
      simpa only [χ.changeLevel_primitiveCharacter] using
        (DirichletCharacter.changeLevel_eq_one_iff (χ := χ.primitiveCharacter) χ.conductor_dvd_level)
    exact heq.mpr he
  calc
    _ ≤ ‖sequenceTwist χ w - sequenceTwist χ.primitiveCharacter w‖ +
        ‖sequenceTwist χ.primitiveCharacter w‖ := by
      simpa only [sub_zero] using
        (norm_sub_le_norm_sub_add_norm_sub (sequenceTwist χ w) (sequenceTwist χ.primitiveCharacter w) 0)
    _ ≤ _ := add_le_add hc (hprim _ χ.conductor_dvd_level _ χ.primitiveCharacter_isPrimitive hnp)

/-- Weight of a denominator in the exact main-term discrepancy. -/
def rowWeight (d N : ℕ) : ℝ := ‖moebiusWeight d‖ * ∑ b ∈ reducedNumerators d, ‖shiftedRow d N b‖

/-- Separate the distribution error into a uniform part U and a boundary
part V/d. The second sum, not D times the boundary error, must be retained. -/
theorem finite_main_two_budget (S : Finset ℕ) (D N : ℕ) (U V : ℝ)
    (hS : ∀ d ∈ Icc 1 D, ∀ r ∈ S, r ≤ N ∧ d.Coprime r)
    (he : ∀ d ∈ Icc 1 D, ∀ b ∈ reducedNumerators d,
      |classCount S d b - (S.card : ℝ) / (d.totient : ℝ)| ≤ U + V / (d : ℝ)) :
    ‖(∑ r ∈ S, Horizon.Ramanujan.fullModel D (N-r)) -
      (S.card : ℂ) * Horizon.ChannelMain.truncatedSingular D N‖ ≤
      U * (∑ d ∈ Icc 1 D, rowWeight d N) +
      V * (∑ d ∈ Icc 1 D, rowWeight d N / (d : ℝ)) := by
  apply (finite_main_error_le S D N (fun d => U + V / (d : ℝ)) hS he).trans_eq
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  unfold rowWeight
  ring

end Horizon.ProgressionSmooth
