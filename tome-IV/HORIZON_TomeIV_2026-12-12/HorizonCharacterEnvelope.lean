/- SPDX-License-Identifier: Apache-2.0
T264-C2b: primitive nonprincipal twists, level change and full-frequency envelope.
Candidate. Uses public upstream lemmas. The geometric majorant follows the
method of badMass_bound in the pinned upstream source; here Chebyshev replaces
its bound on the excluded terms. See upstream/ORIGIN.txt (Apache-2.0). -/
import HorizonSmoothWindow
import HorizonUniformSpectrum
import HorizonGlobalNorm

open Complex Finset ArithmeticFunction MeasureTheory
open scoped BigOperators Classical FourierTransform
noncomputable section
namespace Horizon.CharacterEnvelope
open Horizon.Frequency Horizon.SmoothTransfer Horizon.ProgressionSmooth
open Horizon.UniformSpectrum Horizon.SmoothWindow
open GoldbachDensity GoldbachDensityCircle

def charDamp {q : ℕ} (chi : DirichletCharacter ℂ q) (Y : ℝ) (n : ℕ) : ℂ :=
  chi (n : ZMod q) * mangoldtWeight Y n

def arcZ (Y t : ℝ) : ℂ := ((Y⁻¹ : ℝ) : ℂ) + ((2*Real.pi*t/Y : ℝ) : ℂ)*I

theorem charDamp_summable {q : ℕ} (chi : DirichletCharacter ℂ q) (Y : ℝ) (hY : 1 ≤ Y) :
    Summable (fun n => ‖charDamp chi Y n‖) := by
  apply (mangoldtWeight_summable hY).of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  rw [charDamp, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (chi.norm_le_one _)

theorem twist_trivial {q : ℕ} (chi : DirichletCharacter ℂ q) (Y beta : ℝ) (hY : 1 ≤ Y) :
    ‖twistSeries (charDamp chi Y) beta‖ ≤ ∑' n : ℕ, ‖mangoldtWeight Y n‖ := by
  unfold twistSeries
  have hs : Summable (fun n => ‖charDamp chi Y n * phase ((n : ℝ)*beta)‖) := by
    simpa only [norm_mul, phase_norm, mul_one] using charDamp_summable chi Y hY
  apply (norm_tsum_le_tsum_norm hs).trans
  apply Summable.tsum_le_tsum _ hs (mangoldtWeight_summable hY)
  intro n
  rw [norm_mul, phase_norm, mul_one, charDamp, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (chi.norm_le_one _)

/-- An unconditional L1 budget, with the geometric ratio retained explicitly. -/
theorem dampedMass_le (Y : ℝ) (hY : 1 ≤ Y) :
    (∑' n : ℕ, ‖mangoldtWeight Y n‖) ≤ Horizon.Global.chebConst*(Y+1) := by
  have hy : 0 < Y := by linarith
  let r := Real.exp (-1/Y)
  have hr : 0 < r := Real.exp_pos _
  have hlt : r < 1 := Real.exp_lt_one_iff.mpr (by exact div_neg_of_neg_of_pos (by norm_num) hy)
  have hz : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hr] using hlt
  have hrpow (n : ℕ) : r^n = Real.exp (-(n : ℝ)/Y) := by
    dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  let a : ℕ → ℝ := fun n => vonMangoldt n * r^n
  have ha (n : ℕ) : a n = ‖mangoldtWeight Y n‖ := by rw [show a n = vonMangoldt n*r^n by rfl, hrpow, damped_norm]
  have hs : Summable a := (mangoldtWeight_summable hY).congr (fun n => (ha n).symm)
  have hg := hasSum_geometric_of_lt_one hr.le hlt
  have hn := hasSum_coe_mul_geometric_of_norm_lt_one hz
  have hc := hasSum_sum_range_mul_of_summable_norm (f := a) (g := fun n => r^n) hs.norm hg.summable.norm
  have hterm (n : ℕ) : (∑ k ∈ range (n+1), a k * r^(n-k)) ≤
      Horizon.Global.chebConst*((n : ℝ)*r^n+r^n) := by
    have he : (∑ k ∈ range (n+1), a k*r^(n-k)) = (∑ k ∈ range (n+1), vonMangoldt k)*r^n := by
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro k hk
      dsimp [a]
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by simpa [Nat.lt_succ_iff] using mem_range.mp hk)]
    rw [he]
    have h := mul_le_mul_of_nonneg_right (Chebyshev.sum_range_vonMangoldt_le (n+1)) (pow_nonneg hr.le n)
    unfold Horizon.Global.chebConst
    push_cast at h
    apply h.trans_eq
    ring
  have hsum := hasSum_le hterm hc ((hn.add hg).mul_left Horizon.Global.chebConst)
  rw [tsum_geometric_of_lt_one hr.le hlt] at hsum
  have hden : 0 < 1-r := sub_pos.mpr hlt
  have hratio : r/(1-r) ≤ Y := by
    apply (div_le_iff₀ hden).2
    have he := Real.add_one_le_exp (1/Y)
    have heq : r*Real.exp (1/Y) = 1 := by
      dsimp [r]; rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
    have h := mul_le_mul_of_nonneg_left he hr.le
    rw [heq] at h
    field_simp at h
    nlinarith
  have hh := mul_le_mul_of_nonneg_right hsum hden.le
  rw [show (∑' n : ℕ, ‖mangoldtWeight Y n‖) = ∑' n, a n by simp only [ha]]
  calc
    _ = ((∑' n, a n)*(1-r)⁻¹)*(1-r) := by field_simp
    _ ≤ _ := hh
    _ = Horizon.Global.chebConst*(r/(1-r)+1) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hratio le_rfl) Horizon.Global.chebConst_nonneg

theorem arcZ_re (Y t : ℝ) : (arcZ Y t).re = Y⁻¹ := by
  unfold arcZ
  simp [Complex.mul_re, Complex.mul_im]

theorem arcZ_norm_le (Y t : ℝ) (hy : 0 < Y) :
    ‖arcZ Y t‖ ≤ (1+2*Real.pi*|t|)/Y := by
  unfold arcZ
  apply (norm_add_le _ _).trans_eq
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one, abs_inv, abs_div, abs_mul, abs_of_pos hy, abs_of_pos Real.pi_pos,
    abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  ring

theorem twist_arc_eq {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) (Y t : ℝ) :
    twistSeries (charDamp chi Y) (-t/Y) = smoothedTwist chi (arcZ Y t) := by
  unfold twistSeries smoothedTwist
  apply tsum_congr
  intro n
  unfold charDamp mangoldtWeight phase
  simp only [Complex.ofReal_mul, Complex.ofReal_exp]
  rw [show ∀ (x y e₁ e₂ : ℂ), x*(y*e₁)*e₂ = x*y*(e₁*e₂) from fun x y e₁ e₂ => by ring,
    ← Complex.exp_add]
  congr 2
  unfold arcZ
  push_cast
  ring

/-- Keep the exact Mellin factor: the nonprincipal character has no pole term. -/
theorem nonprincipal_arc_bound (hGRH : PrimitiveGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q), chi ≠ 1 →
      ∀ Y t : ℝ, 1 ≤ Y → ‖arcZ Y t‖ ≤ 1 →
      ‖twistSeries (charDamp chi Y) (-t/Y)‖ ≤ badMass q Y +
        C*(‖arcZ Y t‖^(-(1/2):ℝ)*(‖arcZ Y t‖/(arcZ Y t).re))*
          (Real.log ((q : ℝ)*(2+‖arcZ Y t‖/(arcZ Y t).re))+2) := by
  obtain ⟨C,hC,hp⟩ := primitive_smoothedTwist_bound
  refine ⟨C,hC,?_⟩
  intro q _ chi hchi Y t hY hz
  let z := arcZ Y t
  let T := ‖z‖/z.re
  let U := ‖z‖^(-(1/2):ℝ)*T
  let L := Real.log ((q : ℝ)*(2+T))+2
  have hy : 0 < Y := by linarith
  have hzr : z.re = Y⁻¹ := arcZ_re Y t
  have hzp : 0 < z.re := hzr ▸ inv_pos.mpr hy
  have hU : 0 ≤ U := by dsimp [U,T]; positivity
  let w : ℕ → ℂ := fun n => (vonMangoldt n : ℂ)*Complex.exp (-(z*n))
  have hw (n : ℕ) : ‖w n‖ = ‖mangoldtWeight Y n‖ := by
    simp only [w,norm_mul,Complex.norm_exp,damped_norm,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg vonMangoldt_nonneg,Complex.neg_re]
    rw [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero,hzr]
    congr 2; ring
  have hprim (d : ℕ) [NeZero d] (hd : d ∣ q) (psi : DirichletCharacter ℂ d)
      (hpsi : psi.IsPrimitive) (hnp : psi ≠ 1) : ‖sequenceTwist psi w‖ ≤ C*U*L := by
    have heq : sequenceTwist psi w = smoothedTwist psi z := by simp only [sequenceTwist,smoothedTwist,w,mul_assoc]
    rw [heq]
    have hh := hp d psi hpsi (fun s hs ht hzero => hGRH d psi s hpsi hs ht hzero) z hzp hz
    rw [if_neg hnp, sub_zero] at hh
    have hdl : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
    have hdq : (d : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) hd
    apply hh.trans
    exact mul_le_mul_of_nonneg_left (add_le_add (Real.log_le_log (mul_pos hdl (by positivity))
      (mul_le_mul_of_nonneg_right hdq (by positivity))) (le_refl 2)) (mul_nonneg hC.le hU)
  rw [twist_arc_eq]
  have H := nonprincipal_sequence_bound q hY w hw (C*U*L) hprim chi hchi
  simpa only [sequenceTwist, smoothedTwist, w, mul_assoc, U, L, T, z] using H

/-- Linear global envelope, retaining an explicit log factor. The bound for
large frequency follows from Chebyshev, not from an unproved extension of the
Mellin estimate beyond its unit disk. -/
theorem nonprincipal_linear_bound (hGRH : PrimitiveGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q), chi ≠ 1 →
      ∀ Y t : ℝ, 1 ≤ Y →
      ‖twistSeries (charDamp chi Y) (-t/Y)‖ ≤
        (badMass q Y + C*Real.sqrt Y*(Real.log ((q : ℝ)*(2+Y))+2))*(1+|t|) := by
  obtain ⟨C,hC,h⟩ := nonprincipal_arc_bound hGRH
  let J := 1+2*Real.pi
  let K := J*(C+2*Horizon.Global.chebConst)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hK : 0 < K := mul_pos hJ (by linarith [Horizon.Global.chebConst_nonneg])
  refine ⟨K,hK,?_⟩
  intro q _ chi hchi Y t hY
  have hy : 0 < Y := by linarith
  let z := arcZ Y t
  let L := Real.log ((q : ℝ)*(2+Y))+2
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le (n := q)
  have hL : 1 ≤ L := by
    dsimp [L]
    have h0 := Real.log_nonneg (show (1 : ℝ) ≤ (q : ℝ)*(2+Y) by nlinarith)
    linarith
  have hbad : 0 ≤ badMass q Y := tsum_nonneg fun n => by split_ifs <;> positivity [vonMangoldt_nonneg (n := n)]
  have hroot : 1 ≤ Real.sqrt Y := (Real.le_sqrt (by norm_num) hy.le).2 (by simpa using hY)
  have hzre : z.re = Y⁻¹ := arcZ_re Y t
  have hzpos : 0 < z.re := hzre ▸ inv_pos.mpr hy
  have hzn := arcZ_norm_le Y t hy
  change ‖z‖ ≤ (1+2*Real.pi*|t|)/Y at hzn
  have hlin : 1+2*Real.pi*|t| ≤ J*(1+|t|) := by dsimp [J]; nlinarith [Real.pi_pos, abs_nonneg t]
  have hT : ‖z‖/z.re ≤ J*(1+|t|) := by
    rw [hzre, div_inv_eq_mul]
    exact ((le_div_iff₀ hy).1 hzn).trans hlin
  by_cases hz : ‖z‖ ≤ 1
  · have htY : ‖z‖/z.re ≤ Y := by rw [hzre, div_inv_eq_mul]; simpa using mul_le_mul_of_nonneg_right hz hy.le
    have hlog : Real.log ((q : ℝ)*(2+‖z‖/z.re))+2 ≤ L := by
      apply add_le_add _ le_rfl
      apply Real.log_le_log (by positivity)
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl htY) (by positivity)
    have hzlow : Y⁻¹ ≤ ‖z‖ := by rw [← hzre]; exact Complex.re_le_norm z
    have hinv : ‖z‖^(-(1/2):ℝ) ≤ Real.sqrt Y := by
      rw [Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow]
      have H := Real.sqrt_le_sqrt hzlow
      rw [Real.sqrt_inv] at H
      exact (inv_le_comm₀ (Real.sqrt_pos.2 (hzpos.trans_le (Complex.re_le_norm z))) (Real.sqrt_pos.2 hy)).2 H
    have hB := h q chi hchi Y t hY hz
    change ‖twistSeries (charDamp chi Y) (-t/Y)‖ ≤ badMass q Y+C*(‖z‖^(-(1/2):ℝ)*(‖z‖/z.re))*(Real.log ((q : ℝ)*(2+‖z‖/z.re))+2) at hB
    apply hB.trans
    have hT0 : 0 ≤ ‖z‖/z.re := by positivity
    have hA : C*(‖z‖^(-(1/2):ℝ)*(‖z‖/z.re)) ≤ C*(Real.sqrt Y*(J*(1+|t|))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hinv hT hT0 (Real.sqrt_nonneg _)) hC.le
    have hlog0 : 0 ≤ Real.log ((q : ℝ)*(2+‖z‖/z.re))+2 := by
      have h1 := Real.log_nonneg (show (1 : ℝ) ≤ (q : ℝ)*(2+‖z‖/z.re) by nlinarith)
      linarith
    have hh := mul_le_mul hA hlog hlog0 (by positivity : 0 ≤ C*(Real.sqrt Y*(J*(1+|t|))))
    have hCK : C*J ≤ K := by dsimp [K]; nlinarith [mul_nonneg hJ.le Horizon.Global.chebConst_nonneg]
    have hmul := mul_le_mul_of_nonneg_right hCK (show 0 ≤ Real.sqrt Y*L*(1+|t|) by positivity)
    have hbase := mul_le_mul_of_nonneg_left (show 1 ≤ 1+|t| by linarith [abs_nonneg t]) hbad
    change badMass q Y + _ ≤ (badMass q Y+K*Real.sqrt Y*L)*(1+|t|)
    linarith only [hh,hmul,hbase]
  · have hYt : Y ≤ J*(1+|t|) := by
      have hh := (le_div_iff₀ hy).1 hzn
      have hmul := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hz)) hy.le
      linarith [hlin]
    have hmass := (twist_trivial chi Y (-t/Y) hY).trans (dampedMass_le Y hY)
    apply hmass.trans
    have hc := mul_le_mul_of_nonneg_left (show Y+1 ≤ 2*(J*(1+|t|)) by linarith) Horizon.Global.chebConst_nonneg
    have hCK : 2*Horizon.Global.chebConst*J ≤ K := by dsimp [K]; nlinarith [mul_nonneg hC.le hJ.le]
    have h1 := mul_le_mul_of_nonneg_right hCK (show 0 ≤ 1+|t| by positivity)
    have h2 : 1 ≤ Real.sqrt Y*L := one_le_mul_of_one_le_of_one_le hroot hL
    have hK0 : 0 ≤ K := hK.le
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ K*(1+|t|) by positivity)
    have h4 := mul_nonneg hbad (show 0 ≤ 1+|t| by positivity)
    change Horizon.Global.chebConst*(Y+1) ≤ (badMass q Y+K*Real.sqrt Y*L)*(1+|t|)
    linarith only [hc,h1,h3,h4]

/-- Character estimate for any smooth compact window with its derivative budget.
The uniform dependence of this budget on the transition width is a separate
obligation, not an analytic assumption on primes. -/
theorem smooth_character_window (hGRH : PrimitiveGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q), chi ≠ 1 →
      ∀ (Y a b delta : ℝ), 1 ≤ Y → 0 < delta →
      ‖∑' n : ℕ, chi (n : ZMod q)*(vonMangoldt n : ℂ)*
        (window a b delta ((n : ℝ)/Y) : ℂ)‖ ≤
      4*(badMass q Y+C*Real.sqrt Y*(Real.log ((q : ℝ)*(2+Y))+2))*
        ((∫ u : ℝ, ‖windowMultiplier a b delta u‖) +
          ((2*Real.pi)^3)⁻¹ * ∫ u : ℝ, ‖iteratedDeriv 3 (windowMultiplier a b delta) u‖) *
        ∫ t : ℝ, decayKernel t := by
  obtain ⟨C,hC,h⟩ := nonprincipal_linear_bound hGRH
  refine ⟨C,hC,?_⟩
  intro q _ chi hchi Y a b delta hY hd
  let g := windowMultiplier a b delta
  let M := (∫ u : ℝ, ‖g u‖) + ((2*Real.pi)^3)⁻¹ * ∫ u : ℝ, ‖iteratedDeriv 3 g u‖
  let A := badMass q Y+C*Real.sqrt Y*(Real.log ((q : ℝ)*(2+Y))+2)
  have hM : 0 ≤ M := by dsimp [M]; positivity [integral_nonneg (μ := volume) (fun u : ℝ => norm_nonneg (g u)), integral_nonneg (μ := volume) (fun u : ℝ => norm_nonneg (iteratedDeriv 3 g u))]
  have hbad : 0 ≤ badMass q Y := tsum_nonneg fun n => by split_ifs <;> positivity [vonMangoldt_nonneg (n := n)]
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le (n := q)
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ (q : ℝ)*(2+Y) by nlinarith)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨psi,hpsi,hdecay⟩ := inverse_cubic_decay g (windowMultiplier_compact a b delta hd)
    (windowMultiplier_smooth a b delta) (fun k _ => compact_derivatives_integrable g
      (windowMultiplier_compact a b delta hd) (windowMultiplier_smooth a b delta) k)
  have ht (t : ℝ) : ‖twistSeries (charDamp chi Y) (0-t/Y)‖ ≤ A*(1+|t|) := by
    simpa only [zero_sub, neg_div, A] using h q chi hchi Y t hY
  have H := linear_envelope_transfer (charDamp chi Y) (charDamp_summable chi Y hY) psi Y 0 A M hA hM ht hdecay
  have hzero : phase 0 = 1 := by simp [phase]
  simp only [mul_zero,hzero,mul_one,hpsi] at H
  have he : (∑' n : ℕ, charDamp chi Y n * g ((n : ℝ)/Y)) =
    ∑' n : ℕ, chi (n : ZMod q)*(vonMangoldt n : ℂ)*(window a b delta ((n : ℝ)/Y) : ℂ) := by
    apply tsum_congr
    intro n
    unfold charDamp mangoldtWeight
    simp only [Complex.ofReal_mul, neg_div]
    rw [← mul_assoc, window_cancel]
  rw [he] at H
  exact H

end Horizon.CharacterEnvelope
