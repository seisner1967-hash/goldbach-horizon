/- SPDX-License-Identifier: Apache-2.0
T265-A3a: sharp-window budgets and two-channel aggregation.
Candidate; no Lean kernel check in the delivery environment. -/
import HorizonGlobalConversion

open Finset Filter MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Horizon.MainConversion
open Horizon.GlobalConversion Horizon.ChannelDistribution Horizon.SharpPrime
open Horizon.SmoothWindow Horizon.SemiAggregation Horizon.TwoChannels Horizon.RowBudget

/-- Width chosen at each row scale; the max also handles short intervals. -/
def rowWidth (L : ℝ) (k Y : ℕ) : ℕ := max 1 ⌊(Y:ℝ)/L^k⌋₊

def rowConstant (C U : ℝ) : ℝ :=
  192*U*(∫ t : ℝ, decayKernel t)*(1/Real.log 2+4*C)+12/Real.log 2+72

theorem rowWidth_bounds (L : ℝ) (k Y : ℕ) (hL : 1 ≤ L) (hY : 1 ≤ Y) :
    0 < rowWidth L k Y ∧ rowWidth L k Y ≤ Y ∧
    (Y:ℝ)/(2*L^k) ≤ (rowWidth L k Y:ℝ) ∧
    (rowWidth L k Y:ℝ) ≤ (Y:ℝ)/L^k+1 := by
  have hLp : 0 < L := by linarith
  have hy : (1:ℝ) ≤ Y := by exact_mod_cast hY
  have hp : 1 ≤ L^k := one_le_pow₀ hL
  have hy0 : 0 ≤ (Y:ℝ)/L^k := by positivity
  have hf := Nat.floor_le hy0
  have hh : ⌊(Y:ℝ)/L^k⌋₊ ≤ Y := by
    have hh' : (⌊(Y:ℝ)/L^k⌋₊:ℝ) ≤ (Y:ℝ) := hf.trans (div_le_self (Nat.cast_nonneg Y) hp)
    exact_mod_cast hh'
  have ha : (Y:ℝ)/L^k < (⌊(Y:ℝ)/L^k⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  have hb : (1:ℝ) ≤ (rowWidth L k Y:ℝ) := by
    exact_mod_cast (le_max_left 1 ⌊(Y:ℝ)/L^k⌋₊)
  have hc : (⌊(Y:ℝ)/L^k⌋₊:ℝ) ≤ (rowWidth L k Y:ℝ) := by
    exact_mod_cast (le_max_right 1 ⌊(Y:ℝ)/L^k⌋₊)
  refine ⟨lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), max_le hY hh, ?_, ?_⟩
  · calc
      _ = ((Y:ℝ)/L^k)/2 := by ring
      _ ≤ _ := by linarith
  · unfold rowWidth
    rw [Nat.cast_max]
    exact max_le (by linarith) (by linarith)

theorem rowConstant_nonneg (C U : ℝ) (hC : 0 ≤ C) (hU : 0 ≤ U) :
    0 ≤ rowConstant C U := by
  have hi : 0 ≤ ∫ t : ℝ, decayKernel t := integral_nonneg (by intro t; unfold decayKernel; positivity)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold rowConstant
  positivity

/-- Individual row bound with the three logarithmic comparisons explicit. -/
theorem prime_error_conversion (C U L : ℝ) (d Y l k : ℕ) [NeZero d]
    (hC : 0 ≤ C) (hU : 0 ≤ U) (hL : 1 ≤ L) (hY : 1 ≤ Y)
    (hdlog : Real.log (d:ℝ) ≤ L) (hylog : 1+Real.log (Y:ℝ) ≤ L)
    (hprod : Real.log ((d:ℝ)*(2+(Y:ℝ)))+2 ≤ 4*L)
    (htwo : Real.log ((2*Y:ℕ):ℝ) ≤ L) (hl : L/6 ≤ Real.log (l:ℝ)) :
    primeAPError C U d Y (rowWidth L k Y) l ≤
      rowConstant C U*Real.sqrt (Y:ℝ)*L^(k+1)+24*(Y:ℝ)/(L^k*(d:ℝ)) := by
  let H := rowWidth L k Y
  have hy : (1:ℝ) ≤ Y := by exact_mod_cast hY
  have hd : (1:ℝ) ≤ d := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
  have hdp : 0 < (d:ℝ) := by linarith
  have hdlog0 := Real.log_nonneg hd
  have hLp : 0 < L := by linarith
  have hpow : 1 ≤ L^k := one_le_pow₀ hL
  have hpowp : 0 < L^k := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hylog0 : 0 ≤ Real.log (Y:ℝ) := Real.log_nonneg hy
  have hs : 1 ≤ Real.sqrt (Y:ℝ) := by simpa using Real.sqrt_le_sqrt hy
  have hs0 := Real.sqrt_nonneg (Y:ℝ)
  have hi : 0 ≤ ∫ t : ℝ, decayKernel t := integral_nonneg (by intro t; unfold decayKernel; positivity)
  obtain ⟨hH,_,hHlow,hHup⟩ := rowWidth_bounds L k Y hL hY
  have hHp : 0 < (H:ℝ) := by exact_mod_cast hH
  have hinv : ((H:ℝ)/(Y:ℝ))⁻¹ ≤ 2*L^k := by
    rw [inv_div]
    apply (div_le_iff₀ hHp).2
    have hh := (div_le_iff₀ (by positivity : 0 < 2*L^k)).1 hHlow
    simpa [mul_comm] using hh
  have hbad : GoldbachDensity.badMass d (Y:ℝ) ≤ Real.sqrt (Y:ℝ)*L^2/Real.log 2 := by
    calc
      _ ≤ Real.log (d:ℝ)/Real.log 2*(Real.log (Y:ℝ)+1) := GoldbachDensity.badMass_bound d hy
      _ ≤ L/Real.log 2*L := by gcongr <;> first | positivity | linarith
      _ ≤ _ := by
        rw [show L/Real.log 2*L = L^2/Real.log 2 by ring]
        gcongr
        nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg L)]
  have hterm : GoldbachDensity.badMass d (Y:ℝ)+C*Real.sqrt (Y:ℝ)*(Real.log ((d:ℝ)*(2+(Y:ℝ)))+2) ≤
      (1/Real.log 2+4*C)*Real.sqrt (Y:ℝ)*L^2 := by
    calc
      _ ≤ Real.sqrt (Y:ℝ)*L^2/Real.log 2+C*Real.sqrt (Y:ℝ)*(4*L) := by gcongr
      _ ≤ Real.sqrt (Y:ℝ)*L^2/Real.log 2+C*Real.sqrt (Y:ℝ)*(4*L^2) := by
        gcongr
        nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ L by linarith)]
      _ = _ := by ring
  have hbad0 : 0 ≤ GoldbachDensity.badMass d (Y:ℝ) := by
    unfold GoldbachDensity.badMass
    apply tsum_nonneg
    intro n; have hh := ArithmeticFunction.vonMangoldt_nonneg (n:=n); split_ifs <;> positivity
  have hprod0 : 0 ≤ Real.log ((d:ℝ)*(2+(Y:ℝ)))+2 := by
    have hh : 1 ≤ (d:ℝ)*(2+(Y:ℝ)) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 2+(Y:ℝ) by positivity), hy]
    linarith [Real.log_nonneg hh]
  have hterm0 : 0 ≤ GoldbachDensity.badMass d (Y:ℝ)+C*Real.sqrt (Y:ℝ)*(Real.log ((d:ℝ)*(2+(Y:ℝ)))+2) :=
    add_nonneg hbad0 (mul_nonneg (mul_nonneg hC hs0) hprod0)
  have hcore : 16*(GoldbachDensity.badMass d (Y:ℝ)+C*Real.sqrt (Y:ℝ)*(Real.log ((d:ℝ)*(2+(Y:ℝ)))+2))*U*((H:ℝ)/(Y:ℝ))⁻¹*(∫ t : ℝ, decayKernel t) ≤
      32*U*(∫ t : ℝ, decayKernel t)*(1/Real.log 2+4*C)*Real.sqrt (Y:ℝ)*L^(k+2) := by
    calc
      _ ≤ 16*((1/Real.log 2+4*C)*Real.sqrt (Y:ℝ)*L^2)*U*(2*L^k)*(∫ t : ℝ, decayKernel t) := by gcongr
      _ = _ := by rw [pow_add]; ring
  have hband : 4*Real.log ((2*Y:ℕ):ℝ)*((H:ℝ)/(d:ℝ)+2) ≤ 4*L*((Y:ℝ)/(L^k*(d:ℝ))+3) := by
    have h1 : (1:ℝ)/(d:ℝ) ≤ 1 := by simpa using div_le_self (by norm_num : (0:ℝ) ≤ 1) hd
    have h2 : (H:ℝ)/(d:ℝ) ≤ ((Y:ℝ)/L^k+1)/(d:ℝ) := div_le_div_of_nonneg_right hHup hdp.le
    rw [add_div,div_div] at h2
    have h3 : (H:ℝ)/(d:ℝ)+2 ≤ (Y:ℝ)/(L^k*(d:ℝ))+3 := by linarith
    have h4 : 0 ≤ (H:ℝ)/(d:ℝ)+2 := by positivity
    calc 4*Real.log ((2*Y:ℕ):ℝ)*((H:ℝ)/(d:ℝ)+2) ≤ 4*L*((H:ℝ)/(d:ℝ)+2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htwo (by norm_num)) h4
      _ ≤ 4*L*((Y:ℝ)/(L^k*(d:ℝ))+3) := mul_le_mul_of_nonneg_left h3 (by linarith)
  have hroot : (Nat.sqrt Y:ℝ) ≤ Real.sqrt (Y:ℝ) := by
    have hsq : (Nat.sqrt Y:ℝ)^2 ≤ (Y:ℝ) := by exact_mod_cast Nat.sqrt_le' Y
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (Nat.cast_nonneg Y)]
    exact hsq
  have hlog : (Nat.log 2 Y:ℝ) ≤ L/Real.log 2 := by
    have hh := Real.natLog_le_logb Y 2
    rw [Real.logb] at hh
    exact hh.trans (div_le_div_of_nonneg_right (by linarith) hlog2.le)
  have hpower : primePowerBudget Y ≤ Real.sqrt (Y:ℝ)*L^2/Real.log 2 := by
    unfold primePowerBudget
    calc
      _ ≤ L*Real.sqrt (Y:ℝ)*(L/Real.log 2) := by gcongr <;> linarith
      _ = _ := by ring
  have hLp6 : 0 < L/6 := by positivity
  have hlogl : 0 < Real.log (l:ℝ) := hLp6.trans_le hl
  have hnum : 0 ≤ 32*U*(∫ t : ℝ, decayKernel t)*(1/Real.log 2+4*C)*Real.sqrt (Y:ℝ)*L^(k+2)+4*L*((Y:ℝ)/(L^k*(d:ℝ))+3)+2*(Real.sqrt (Y:ℝ)*L^2/Real.log 2) := by positivity
  have hlarge : L ≤ L^(k+1) := by
    rw [pow_succ]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hpow) (show 0 ≤ L by linarith)]
  have hlarge2 : 1 ≤ Real.sqrt (Y:ℝ)*L^(k+1) := by
    exact one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ hL)
  unfold primeAPError sharpAPBudget
  change _ ≤ _
  calc
    _ ≤ (32*U*(∫ t : ℝ, decayKernel t)*(1/Real.log 2+4*C)*Real.sqrt (Y:ℝ)*L^(k+2)+4*L*((Y:ℝ)/(L^k*(d:ℝ))+3)+2*(Real.sqrt (Y:ℝ)*L^2/Real.log 2))/Real.log (l:ℝ) :=
      div_le_div_of_nonneg_right (add_le_add (add_le_add hcore hband) (mul_le_mul_of_nonneg_left hpower (by norm_num))) hlogl.le
    _ ≤ _/(L/6) := div_le_div_of_nonneg_left hnum hLp6 hl
    _ = 192*U*(∫ t : ℝ, decayKernel t)*(1/Real.log 2+4*C)*Real.sqrt (Y:ℝ)*L^(k+1)+24*(Y:ℝ)/(L^k*(d:ℝ))+72+12*Real.sqrt (Y:ℝ)*L/Real.log 2 := by
      simp only [show k+2 = (k+1)+1 by omega,pow_succ]
      field_simp [hLp.ne', hpowp.ne', hdp.ne',hlog2.ne'] <;> ring
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left hlarge (show 0 ≤ 12*Real.sqrt (Y:ℝ)/Real.log 2 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hlarge2 (show (0:ℝ) ≤ 72 by norm_num)
      have hexp : rowConstant C U*Real.sqrt (Y:ℝ)*L^(k+1) =
          192*U*(∫ t : ℝ, decayKernel t)*(1/Real.log 2+4*C)*Real.sqrt (Y:ℝ)*L^(k+1) +
          12*Real.sqrt (Y:ℝ)/Real.log 2*L^(k+1) + 72*(Real.sqrt (Y:ℝ)*L^(k+1)) := by
        unfold rowConstant; ring
      have h5 : 12*Real.sqrt (Y:ℝ)*L/Real.log 2 = 12*Real.sqrt (Y:ℝ)/Real.log 2*L := by ring
      linarith only [h1, h2, hexp, h5]

/-- All numerator logarithms are controlled by the common dyadic scale. -/
theorem row_logs (X Y d : ℕ) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hYX : Y ≤ 2*X)
    (hd : 1 ≤ d) (hdX : d ≤ X) :
    Real.log (d:ℝ) ≤ logScale X ∧ 1+Real.log (Y:ℝ) ≤ logScale X ∧
    Real.log ((d:ℝ)*(2+(Y:ℝ)))+2 ≤ 4*logScale X ∧
    Real.log ((2*Y:ℕ):ℝ) ≤ logScale X := by
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hy : (1:ℝ) ≤ Y := by exact_mod_cast hY
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hyx : (Y:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hYX
  have hdx : (d:ℝ) ≤ X := by exact_mod_cast hdX
  have ha := Real.log_le_log (show 0 < (d:ℝ) by linarith) (show (d:ℝ) ≤ 6*(X:ℝ) by linarith)
  have hb := Real.log_le_log (show 0 < (Y:ℝ) by linarith) (show (Y:ℝ) ≤ 6*(X:ℝ) by linarith)
  have hc := Real.log_le_log (show 0 < 2+(Y:ℝ) by positivity) (show 2+(Y:ℝ) ≤ 6*(X:ℝ) by linarith)
  have he := Real.log_le_log (show 0 < 2*(Y:ℝ) by positivity) (show 2*(Y:ℝ) ≤ 6*(X:ℝ) by linarith)
  have hlog := Real.log_nonneg (show 1 ≤ 6*(X:ℝ) by linarith)
  unfold logScale
  push_cast
  rw [Real.log_mul (by linarith : (d:ℝ) ≠ 0) (by positivity : 2+(Y:ℝ) ≠ 0)]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem semiOuter_subset_sqrt (N : ℕ) : semiOuter N ⊆ Icc 1 (Nat.sqrt N) := by
  intro p hp
  have h := (mem_filter.mp hp).2
  have hpp : p ≤ (2*N/3)/p := (le_max_left _ _).trans h.2.2
  have hp2 : p*p ≤ 2*N/3 := (Nat.le_div_iff_mul_le h.1.pos).mp hpp
  refine mem_Icc.mpr ⟨h.1.one_le,Nat.le_sqrt'.2 ?_⟩
  rw [pow_two]
  exact hp2.trans (by omega)

theorem semi_sum_scale (X N : ℕ) (Z L : ℝ) (hN : 1 ≤ N) (hNX : N ≤ 2*X)
    (hZ : 1 ≤ Z) (hz4 : Z^4 = (X:ℝ)) (hL : 1 ≤ L)
    (hlog : 1+Real.log (N:ℝ) ≤ L) :
    (∑ p ∈ semiOuter N, ((N/p:ℕ):ℝ)) ≤ 2*(X:ℝ)*L ∧
    (∑ p ∈ semiOuter N, Real.sqrt ((N/p:ℕ):ℝ)) ≤ 2*Z^3*L := by
  let S := semiOuter N
  have hsub : S ⊆ Icc 1 N := by
    intro p hp
    exact mem_Icc.mpr ⟨(mem_Icc.mp (semiOuter_subset_sqrt N hp)).1, (mem_Icc.mp (semiOuter_subset_sqrt N hp)).2.trans (Nat.sqrt_le_self N)⟩
  have hn : (N:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hNX
  have hsum : (∑ p ∈ S, ((N/p:ℕ):ℝ)) ≤ 2*(X:ℝ)*L := by
    calc
      _ ≤ ∑ p ∈ S, (N:ℝ)*(1/(p:ℝ)) := by
        apply sum_le_sum
        intro p hp
        have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p from (mem_Icc.mp (hsub hp)).1)
        rw [mul_one_div]
        exact (le_div_iff₀ hp0).2 (by exact_mod_cast Nat.div_mul_le_self N p)
      _ = (N:ℝ)*∑ p ∈ S, 1/(p:ℝ) := by rw [mul_sum]
      _ ≤ (N:ℝ)*(1+Real.log (N:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (harmonic_budget N hN)
      _ ≤ _ := by gcongr
  have hcard : (S.card:ℝ) ≤ 2*Z^2 := by
    have hc : S.card ≤ Nat.sqrt N := by
      simpa using card_le_card (semiOuter_subset_sqrt N)
    have hc' : (S.card:ℝ) ≤ Nat.sqrt N := by exact_mod_cast hc
    have hsq : (Nat.sqrt N:ℝ)^2 ≤ (N:ℝ) := by exact_mod_cast Nat.sqrt_le' N
    have hh : (Nat.sqrt N:ℝ)^2 ≤ (2*Z^2)^2 := by
      calc
        _ ≤ (N:ℝ) := hsq
        _ ≤ 2*(X:ℝ) := hn
        _ ≤ (2*Z^2)^2 := by rw [← hz4]; nlinarith only [sq_nonneg (Z^2)]
    exact hc'.trans (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hh)
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun p => Real.sqrt ((N/p:ℕ):ℝ)) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul] at hcs
  have hsum_sq : (∑ p ∈ S, (Real.sqrt ((N/p:ℕ):ℝ))^2) = ∑ p ∈ S, ((N/p:ℕ):ℝ) := by
    apply sum_congr rfl
    intro p hp
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  rw [hsum_sq] at hcs
  have hsq : (∑ p ∈ S, Real.sqrt ((N/p:ℕ):ℝ))^2 ≤ (2*Z^3*L)^2 := by
    calc
      _ ≤ (∑ p ∈ S, ((N/p:ℕ):ℝ))*(S.card:ℝ) := hcs
      _ ≤ (2*(X:ℝ)*L)*(2*Z^2) := by gcongr
      _ ≤ _ := by
        rw [← hz4]
        have hh := mul_nonneg (show 0 ≤ 4*Z^6*L by positivity) (sub_nonneg.mpr hL)
        nlinarith only [hh]
  exact ⟨hsum,le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq⟩

theorem channel_error_conversion (C U Z : ℝ) (X N d k : ℕ) [NeZero d]
    (c : Channel) (hC : 0 ≤ C) (hU : 0 ≤ U) (hX : 4 ≤ X) (hN : X ≤ N) (hNX : N ≤ 2*X)
    (hdX : d ≤ X) (hZ : 1 ≤ Z) (hz4 : Z^4 = (X:ℝ))
    (hL : 1 ≤ logScale X) (hcompare : logScale X ≤ 2*Real.log (X:ℝ)) :
    channelAPError C U c N d (rowWidth (logScale X) k N) (fun p => rowWidth (logScale X) k (N/p)) ≤
      2*rowConstant C U*Z^3*(logScale X)^(k+2) +
        (48*(X:ℝ)*logScale X/(logScale X)^k)/(d:ℝ) := by
  let L := logScale X
  have hd : 1 ≤ d := NeZero.one_le
  have hn : 1 ≤ N := by omega
  have hlogN := Real.log_le_log (show 0 < (X:ℝ) by exact_mod_cast (show 0 < X by omega)) (show (X:ℝ) ≤ N by exact_mod_cast hN)
  have hLp : 0 < L := by linarith
  have hLk : 0 < L^k := by positivity
  have hC0 := rowConstant_nonneg C U hC hU
  have hnreal : (N:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hNX
  have hdreal : 0 < (d:ℝ) := by exact_mod_cast (NeZero.pos d)
  have hrow (Y l : ℕ) (hy : 1 ≤ Y) (hyx : Y ≤ 2*X) (hl : L/6 ≤ Real.log (l:ℝ)) :
      primeAPError C U d Y (rowWidth L k Y) l ≤ rowConstant C U*Real.sqrt (Y:ℝ)*L^(k+1)+24*(Y:ℝ)/(L^k*(d:ℝ)) := by
    obtain ⟨ha,hb,hc,he⟩ := row_logs X Y d (by omega) hy hyx hd hdX
    exact prime_error_conversion C U L d Y l k hC hU hL hy ha hb hc he hl
  have hrootN : Real.sqrt (N:ℝ) ≤ 2*Z^3 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [Real.sq_sqrt (Nat.cast_nonneg N)]
    have hh : Z^4 ≤ Z^6 := pow_le_pow_right₀ hZ (by norm_num)
    rw [hz4] at hh
    nlinarith only [hh,hnreal,show (2*Z^3)^2 = 4*Z^6 by ring,show 0 ≤ Z^6 by positivity]
  have hlogL : L^(k+1) ≤ L^(k+2) := pow_le_pow_right₀ hL (by omega)
  cases c with
  | prime =>
    let l := (N+2)/3
    have hl2 : 2 ≤ l := by dsimp [l]; omega
    have hNl : N ≤ l^3 := by
      have hh : N ≤ 3*l := by dsimp [l]; omega
      have hll : 3*l ≤ l^3 := by
        have h1 : 3 ≤ l*l := by
          have hh := Nat.mul_le_mul hl2 hl2
          omega
        calc
          _ ≤ (l*l)*l := Nat.mul_le_mul_right l h1
          _ = _ := by ring
      exact hh.trans hll
    have hl := Real.log_le_log (show 0 < (N:ℝ) by exact_mod_cast (show 0 < N by omega)) (show (N:ℝ) ≤ (l:ℝ)^3 by exact_mod_cast hNl)
    rw [Real.log_pow] at hl
    push_cast at hl
    have hlow : L/6 ≤ Real.log (l:ℝ) := by linarith
    unfold channelAPError
    apply (hrow N l hn hNX hlow).trans
    calc
      _ ≤ rowConstant C U*(2*Z^3)*L^(k+2)+24*(2*(X:ℝ))/(L^k*(d:ℝ)) := by gcongr
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hL (show 0 ≤ 48*(X:ℝ)/(L^k*(d:ℝ)) by positivity)
        have hh' : 24*(2*(X:ℝ))/(L^k*(d:ℝ)) ≤ (48*(X:ℝ)*L/L^k)/(d:ℝ) := by
          convert hh using 1 <;> ring
        calc
          _ ≤ rowConstant C U*(2*Z^3)*L^(k+2)+(48*(X:ℝ)*L/L^k)/(d:ℝ) := add_le_add le_rfl hh'
          _ = _ := by ring
  | semi =>
    obtain ⟨hs,hr⟩ := semi_sum_scale X N Z L hn hNX hZ hz4 hL (row_logs X N d (by omega) hn hNX hd hdX).2.1
    unfold channelAPError
    calc
      _ ≤ ∑ p ∈ semiOuter N, (rowConstant C U*Real.sqrt ((N/p:ℕ):ℝ)*L^(k+1)+24*((N/p:ℕ):ℝ)/(L^k*(d:ℝ))) := by
        apply sum_le_sum
        intro p hp
        have hb := semiOuter_bounds N p hp
        have hY : 1 ≤ N/p := by omega
        have hh := (mem_filter.mp hp).2
        have hlogp := Horizon.Global.rough_factor_log N p hn hh.1 hh.2.1
        have hlogl := Real.log_le_log (show 0 < (p:ℝ) by exact_mod_cast hh.1.pos) (show (p:ℝ) ≤ semiLower N p by exact_mod_cast le_max_left p (((N+2)/3-1)/p+1))
        exact hrow (N/p) (semiLower N p) hY ((Nat.div_le_self N p).trans hNX) (by linarith)
      _ = rowConstant C U*(∑ p ∈ semiOuter N, Real.sqrt ((N/p:ℕ):ℝ))*L^(k+1)+24*(∑ p ∈ semiOuter N, ((N/p:ℕ):ℝ))/(L^k*(d:ℝ)) := by
        rw [sum_add_distrib]
        apply congrArg₂ (· + ·)
        · rw [← sum_mul, ← mul_sum]
        · rw [mul_sum, sum_div]
      _ ≤ rowConstant C U*(2*Z^3*L)*L^(k+1)+24*(2*(X:ℝ)*L)/(L^k*(d:ℝ)) := by gcongr
      _ = _ := by simp only [show k+2 = (k+1)+1 by omega,pow_succ]; ring

end Horizon.MainConversion
