/- SPDX-License-Identifier: Apache-2.0
T264-D1: integer-power energy inequality and compact spectrum. Candidate. -/
import HorizonFiniteEnergy

open Finset Complex
open scoped BigOperators Classical ComplexConjugate
noncomputable section
namespace Horizon.EnergyAssembly
open Horizon.FiniteEnergy Horizon.Fourier Horizon.Frequency
open Horizon.CompactWeight Horizon.UniformSpectrum Horizon.Global

/-- Real part of a complex correlation inherits the real residual threshold. -/
theorem real_threshold (r : ℝ) (z : ℂ) (lam E : ℝ)
    (he : ‖(r : ℂ)-z‖ ≤ E) (hl : lam ≤ |r|) : lam-E ≤ |z.re| := by
  have h := Complex.abs_re_le_norm ((r : ℂ)-z)
  rw [Complex.sub_re, Complex.ofReal_re] at h
  have ht : |r| ≤ |r-z.re|+|z.re| := by
    calc
      |r| = |(r-z.re)+z.re| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  linarith

/-- Select a common sign while retaining at least half of the set. -/
theorem select_real_sign (S : Finset ℕ) (z : ℕ → ℂ) (lam : ℝ)
    (h : ∀ n ∈ S, lam ≤ |(z n).re|) :
    ∃ T : Finset ℕ, T ⊆ S ∧ S.card ≤ 2*T.card ∧
      lam*(T.card : ℝ) ≤ ‖∑ n ∈ T, z n‖ := by
  let A := S.filter (fun n => 0 ≤ (z n).re)
  let B := S.filter (fun n => ¬ 0 ≤ (z n).re)
  have hc : A.card+B.card = S.card := by
    exact Finset.card_filter_add_card_filter_not (s := S) (fun n => 0 ≤ (z n).re)
  have hs (T : Finset ℕ) (ht : T ⊆ S) (hsign : ∀ n ∈ T, 0 ≤ (z n).re) :
      lam*(T.card : ℝ) ≤ ‖∑ n ∈ T, z n‖ := by
    have hsum : (∑ _n ∈ T, lam) ≤ ∑ n ∈ T, (z n).re := by
      apply sum_le_sum
      intro n hn
      simpa only [abs_of_nonneg (hsign n hn)] using h n (ht hn)
    rw [sum_const, nsmul_eq_mul] at hsum
    rw [mul_comm (T.card : ℝ) lam] at hsum
    have hr : (∑ n ∈ T, (z n).re) = (∑ n ∈ T, z n).re := by simp
    rw [hr] at hsum
    exact hsum.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  by_cases hab : B.card ≤ A.card
  · exact ⟨A, filter_subset _ _, by omega, hs A (filter_subset _ _)
      (fun n hn => (mem_filter.mp hn).2)⟩
  · refine ⟨B, filter_subset _ _, by omega, ?_⟩
    have hsum : (∑ _n ∈ B, lam) ≤ ∑ n ∈ B, -(z n).re := by
      apply sum_le_sum
      intro n hn
      have hn' : (z n).re ≤ 0 := le_of_lt (lt_of_not_ge (mem_filter.mp hn).2)
      simpa only [abs_of_nonpos hn'] using h n ((filter_subset _ _) hn)
    rw [sum_const, nsmul_eq_mul, sum_neg_distrib] at hsum
    rw [mul_comm (B.card : ℝ) lam] at hsum
    have hr : (∑ n ∈ B, (z n).re) = (∑ n ∈ B, z n).re := by simp
    rw [hr] at hsum
    exact hsum.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))

/-- No fractional powers: the fourth power of a sum of Fourier products. -/
theorem spectral_product_fourth (P : ℕ) (A B S : Finset ℕ) (f g : ℕ → ℂ)
    (hP : 0 < P) (hA : A ⊆ range P) (hB : B ⊆ range P)
    (hspan : ∀ i ∈ S, ∀ j ∈ S, i+j < P)
    (U : ℝ) (hU : 0 ≤ U)
    (hsup : ∀ v ∈ range P, ‖spectrum P A f v‖ ≤ U) :
    ‖∑ v ∈ range P, spectrum P A f v * spectrum P B g v *
      conj (spectrum P S (fun _ => 1) v)‖^4 ≤
      (P : ℝ)^4 * ((∑ i ∈ A, ‖f i‖^2) * (∑ j ∈ B, ‖g j‖^2)^2 *
        U^2 * additiveEnergy P S) := by
  let F := spectrum P A f
  let G := spectrum P B g
  let Q := spectrum P S (fun _ => 1)
  let p : ℕ → ℝ := fun v => ‖F v‖*‖G v‖
  let q : ℕ → ℝ := fun v => ‖Q v‖
  have hp (v : ℕ) (_ : v ∈ range P) : 0 ≤ p v := by dsimp [p]; positivity
  have hq (v : ℕ) (_ : v ∈ range P) : 0 ≤ q v := norm_nonneg _
  have hf : (∑ v ∈ range P, ‖F v‖^2) = (P : ℝ)*∑ i ∈ A, ‖f i‖^2 :=
    finite_parseval hP A hA f
  have hg : (∑ v ∈ range P, ‖G v‖^2) = (P : ℝ)*∑ j ∈ B, ‖g j‖^2 :=
    finite_parseval hP B hB g
  have h4 : (∑ v ∈ range P, q v^4) = (P : ℝ)*additiveEnergy P S :=
    fourth_moment P S hP hspan
  have h1 := sum_mul_sq_le_sq_mul_sq (range P) (fun v => ‖F v‖) (fun v => ‖G v‖)
  change (∑ v ∈ range P, p v)^2 ≤ _ at h1
  rw [hf, hg] at h1
  have h2 : (∑ v ∈ range P, p v^2) ≤ U^2*((P : ℝ)*∑ j ∈ B, ‖g j‖^2) := by
    rw [← hg, mul_sum]
    apply sum_le_sum
    intro v hv
    dsimp only [p]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hsup v hv) 2) (sq_nonneg _)
  have ht : ‖∑ v ∈ range P, F v*G v*conj (Q v)‖ ≤ ∑ v ∈ range P, p v*q v := by
    simpa only [p, q, norm_mul, Complex.norm_conj] using
      norm_sum_le (range P) (fun v => F v*G v*conj (Q v))
  change ‖∑ v ∈ range P, F v*G v*conj (Q v)‖^4 ≤ _
  calc
    _ ≤ (∑ v ∈ range P, p v*q v)^4 := pow_le_pow_left₀ (norm_nonneg _) ht 4
    _ ≤ (∑ v ∈ range P, p v)^2*(∑ v ∈ range P, p v^2)*
        (∑ v ∈ range P, q v^4) := double_cauchy _ p q hp hq
    _ ≤ (((P : ℝ)*∑ i ∈ A, ‖f i‖^2)*((P : ℝ)*∑ j ∈ B, ‖g j‖^2))*
        (U^2*((P : ℝ)*∑ j ∈ B, ‖g j‖^2))*(∑ v ∈ range P, q v^4) := by
      apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun v hv => by positivity)
      exact mul_le_mul h1 h2 (sum_nonneg fun v hv => sq_nonneg _) (by positivity)
    _ = _ := by rw [h4]; ring

/-- Ordinary convolution coefficients, with no aliasing of the two supports. -/
theorem convolution_energy (P : ℕ) (A B S : Finset ℕ) (f g : ℕ → ℂ)
    (hP : 0 < P) (hA : A ⊆ range P) (hB : B ⊆ range P) (hS : S ⊆ range P)
    (hab : ∀ i ∈ A, ∀ j ∈ B, i+j < P) (hss : ∀ i ∈ S, ∀ j ∈ S, i+j < P)
    (U lam : ℝ) (hU : 0 ≤ U) (hlam : 0 ≤ lam)
    (hsup : ∀ v ∈ range P, ‖spectrum P A f v‖ ≤ U)
    (hlarge : lam*(S.card : ℝ) ≤ ‖∑ n ∈ S, pairCoeff A B f g n‖) :
    lam^4*(S.card : ℝ)^4 ≤ (∑ i ∈ A, ‖f i‖^2)*
      (∑ j ∈ B, ‖g j‖^2)^2*U^2*additiveEnergy P S := by
  have h := spectral_product_fourth P A B S f g hP hA hB hss U hU hsup
  have he := spectrum_pairing P hP (range P) S Subset.rfl hS (pairCoeff A B f g)
  have hs : (range P).filter (fun n => n ∈ S) = S := by
    ext n
    simp only [mem_filter]
    exact ⟨fun hn => hn.2, fun hn => ⟨hS hn, hn⟩⟩
  rw [hs] at he
  simp_rw [pair_spectrum P A B f g hP hab] at he
  rw [he, norm_mul, Complex.norm_natCast, mul_pow] at h
  have hp : (0 : ℝ) < (P : ℝ)^4 := by positivity
  have hl := pow_le_pow_left₀ (show 0 ≤ lam*(S.card : ℝ) by positivity) hlarge 4
  rw [mul_pow] at hl
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_left hl hp.le).trans h) hp

/-- The compact weight is zero past 2X, including the endpoint. -/
theorem compact_upper_zero (X n : ℕ) (hX : 0 < X) (hn : 2*X ≤ n) :
    scaledWeight X n = 0 := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hh : (2 : ℝ)*(X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hz : (33/24 : ℝ) ≤ (n : ℝ)/(X : ℝ) := by
    apply (le_div_iff₀ hx).mpr
    linarith
  simp [scaledWeight, W_zero _ (Or.inr hz)]

/-- Finite spectral bound for the very same compact residual. -/
theorem compact_finite_spectrum (hGRH : PrimitiveGRH) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ (X D P v : ℕ), 256 ≤ X → 1 ≤ D →
      4*(D : ℝ) ≤ Real.sqrt X →
      ‖spectrum P (range (2*X+1)) (smoothedResidual D (scaledWeight X)) v‖ ≤
        spectralBudget C X D*K := by
  obtain ⟨C,K,hC,hK,H⟩ := uniform_compact_bound hGRH
  refine ⟨C,K,hC,hK,?_⟩
  intro X D P v hX hD hsize
  have hx : (256 : ℝ) ≤ X := by exact_mod_cast hX
  have hb := H D (X : ℝ) ((v : ℝ)/(P : ℝ)) hx hD hsize
  have he : (∑' n : ℕ, Horizon.Frequency.residual D n *
      (W ((n : ℝ)/(X : ℝ)) : ℂ)*phase ((n : ℝ)*((v : ℝ)/(P : ℝ)))) =
      spectrum P (range (2*X+1)) (smoothedResidual D (scaledWeight X)) v := by
    rw [tsum_eq_sum (s := range (2*X+1)) (fun n hn => ?_)]
    · simp only [FiniteEnergy.spectrum, smoothedResidual, scaledWeight, phase_wave]
    · have hn' : 2*X ≤ n := by simp only [mem_range, not_lt] at hn; omega
      have hz := compact_upper_zero X n (by omega) hn'
      change (W ((n : ℝ)/(X : ℝ)) : ℂ) = 0 at hz
      rw [hz, mul_zero, zero_mul]
  rw [he] at hb
  exact hb

/-- Ordinary convolution equals the reflected correlation when n-r is valid. -/
theorem pairCoeff_corr (M : ℕ) (B : Finset ℕ) (f g : ℕ → ℂ) (n : ℕ)
    (hn : n < M) (hB : ∀ r ∈ B, r ≤ n) :
    pairCoeff (range M) B f g n = corr B f g n := by
  unfold pairCoeff corr
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  have hrn := hB r hr
  rw [sum_eq_single_of_mem (n-r) (mem_range.mpr (by omega))]
  · rw [if_pos (by omega : n-r+r=n)]
  · intro i hi hne
    rw [if_neg (by omega : ¬ i+r=n)]

/-- Finite no-aliasing specialization: f is the compact residual; B is a
fixed support (the frozen population), not a moving channel. -/
theorem compact_frozen_energy (hGRH : PrimitiveGRH) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ (X D : ℕ) (B S : Finset ℕ)
      (g : ℕ → ℂ) (lam : ℝ), 256 ≤ X → 1 ≤ D →
      4*(D : ℝ) ≤ Real.sqrt X → B ⊆ range (2*X+1) → S ⊆ range (2*X+1) →
      (∀ n ∈ S, ∀ r ∈ B, r ≤ n) → 0 ≤ lam →
      lam*(S.card : ℝ) ≤ ‖∑ n ∈ S, corr B (smoothedResidual D (scaledWeight X)) g n‖ →
      lam^4*(S.card : ℝ)^4 ≤ globalBudget D (2*X+1)*
        (∑ r ∈ B, ‖g r‖^2)^2*(spectralBudget C X D*K)^2*
        additiveEnergy (4*X+1) S := by
  obtain ⟨C,K,hC,hK,H⟩ := compact_finite_spectrum hGRH
  refine ⟨C,K,hC,hK,?_⟩
  intro X D B S g lam hX hD hsize hB hS horder hlam hlarge
  let P := 4*X+1
  let M := 2*X+1
  let f := smoothedResidual D (scaledWeight X)
  have hMP : M ≤ P := by dsimp [M,P]; omega
  have hab (i : ℕ) (hi : i ∈ range M) (j : ℕ) (hj : j ∈ B) : i+j < P := by
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp (hB hj)
    dsimp [M,P] at *
    omega
  have hss (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) : i+j < P := by
    have hi' := mem_range.mp (hS hi)
    have hj' := mem_range.mp (hS hj)
    dsimp [P]
    omega
  have hU : 0 ≤ spectralBudget C X D*K :=
    mul_nonneg (spectralBudget_nonneg C X D hC.le (by exact_mod_cast hX) hD) hK
  have hlarge' : lam*(S.card : ℝ) ≤ ‖∑ n ∈ S, pairCoeff (range M) B f g n‖ := by
    have he : (∑ n ∈ S, pairCoeff (range M) B f g n) = ∑ n ∈ S, corr B f g n := by
      apply sum_congr rfl
      intro n hn
      exact pairCoeff_corr M B f g n (mem_range.mp (hS hn)) (horder n hn)
    rw [he]
    exact hlarge
  have hh := convolution_energy P (range M) B S f g (by dsimp [P]; omega)
    (range_mono hMP) (hB.trans (range_mono hMP)) (hS.trans (range_mono hMP))
    hab hss _ lam hU hlam (fun v hv => H X D P v hX hD hsize) hlarge'
  have hf : (∑ i ∈ range M, ‖f i‖^2) ≤ globalBudget D M :=
    smoothed_residual_energy_le D M (scaledWeight X) hD (by dsimp [M]; omega)
      (fun n hn => scaledWeight_norm_le X n)
  have hE : 0 ≤ additiveEnergy P S := by unfold additiveEnergy; positivity
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf (sq_nonneg _)) (sq_nonneg _)) hE)

end Horizon.EnergyAssembly
