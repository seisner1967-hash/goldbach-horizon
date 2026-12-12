/- SPDX-License-Identifier: Apache-2.0
T265-A3a: scalar main-term assembly and GRH interface.
Candidate; not kernel checked here. -/
import HorizonMainConversion

open Finset Filter
open scoped BigOperators Classical
noncomputable section
namespace Horizon.MainThreshold
open Horizon.GlobalConversion Horizon.MainConversion Horizon.CompleteMain
open Horizon.ChannelDistribution Horizon.SemiAggregation Horizon.TwoChannels

def mainConstant (C U : ℝ) : ℝ := Real.exp 6*(2*rowConstant C U+48)

/-- After multiplying by the threshold logarithm, both AP contributions
have at least one spare inverse logarithm. -/
theorem log_budget_conversion (X D A B k : ℕ) (Z L C U : ℝ)
    (hZ : 1 ≤ Z) (hz4 : Z^4 = (X:ℝ)) (hL : 1 ≤ L)
    (hC : 0 ≤ C) (hU : 0 ≤ U) (hD : 1 ≤ D)
    (hcut : (D:ℝ)*L^B ≤ Z) (hlog : 1+Real.log (D:ℝ) ≤ L)
    (hk : A+5 ≤ k) (hb : A+k+5 ≤ B) :
    logBudget D (2*rowConstant C U*Z^3*L^(k+2)) (48*(X:ℝ)*L/L^k) ≤
      mainConstant C U*(X:ℝ)/L^(A+1) := by
  have hLp : 0 < L := by linarith
  have hr := rowConstant_nonneg C U hC hU
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hdlog : 0 ≤ 1+Real.log (D:ℝ) := by linarith [Real.log_nonneg hd]
  have hdcut : (D:ℝ) ≤ Z/L^B := (le_div_iff₀ (by positivity : 0 < L^B)).2 hcut
  have hp1 : L^(A+1+(k+4)) ≤ L^B := by gcongr <;> omega
  have hp2 : L^(A+1+4) ≤ L^k := by gcongr <;> omega
  have h1 : L^(k+4)/L^B ≤ 1/L^(A+1) := by
    apply (div_le_div_iff₀ (by positivity : 0 < L^B) (by positivity : 0 < L^(A+1))).2
    rw [one_mul,← pow_add]
    simpa [Nat.add_comm] using hp1
  have h2 : L^4/L^k ≤ 1/L^(A+1) := by
    apply (div_le_div_iff₀ (by positivity : 0 < L^k) (by positivity : 0 < L^(A+1))).2
    rw [one_mul,← pow_add]
    simpa [Nat.add_comm] using hp2
  unfold logBudget mainConstant
  calc
    _ ≤ (2*rowConstant C U*Z^3*L^(k+2))*(Real.exp 6*(Z/L^B)*L^2) +
        (48*(X:ℝ)*L/L^k)*(Real.exp 6*L^3) := by gcongr
    _ = (Real.exp 6*2*rowConstant C U*(X:ℝ))*(L^(k+4)/L^B)+
        (Real.exp 6*48*(X:ℝ))*(L^4/L^k) := by
      rw [← hz4]
      simp only [show k+4 = (k+2)+2 by omega,pow_add]
      ring
    _ ≤ (Real.exp 6*2*rowConstant C U*(X:ℝ))*(1/L^(A+1))+
        (Real.exp 6*48*(X:ℝ))*(1/L^(A+1)) := by gcongr
    _ = _ := by ring

/-- Proper prime powers with the exact historical defect budget. -/
theorem defect_conversion (X N : ℕ) (Z L : ℝ) (hN : 1 ≤ N) (hNX : N ≤ 2*X)
    (hZ : 1 ≤ Z) (hz4 : Z^4 = (X:ℝ)) (hL : 1 ≤ L)
    (hlog : Real.log (N:ℝ) ≤ L) :
    defectBudget N ≤ (2/Real.log 2)*Z^2*L^2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hnn := Real.log_nonneg hn
  have hs : (Nat.sqrt N:ℝ) ≤ 2*Z^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    have hh : (Nat.sqrt N:ℝ)^2 ≤ (N:ℝ) := by exact_mod_cast Nat.sqrt_le' N
    calc
      _ ≤ (N:ℝ) := hh
      _ ≤ 2*(X:ℝ) := by exact_mod_cast hNX
      _ ≤ _ := by rw [← hz4]; nlinarith only [sq_nonneg (Z^2)]
  have hl : (Nat.log 2 N:ℝ) ≤ L/Real.log 2 := by
    have hh := Real.natLog_le_logb N 2
    rw [Real.logb] at hh
    exact hh.trans (div_le_div_of_nonneg_right hlog hlog2.le)
  unfold defectBudget
  calc
    _ ≤ 2*Z^2*(L/Real.log 2)*L := by gcongr
    _ = _ := by ring

/-- The three error budgets can be made separately at most lambda/12.
The conclusion is exactly the hmain input required by D3. -/
theorem main_threshold_numeric (X N D A : ℕ) (L Z C U K M : ℝ)
    (hX : 0 < (X:ℝ)) (hL : 1 ≤ L) (hZ : 1 ≤ Z) (hz4 : Z^4 = (X:ℝ))
    (c : Channel) (hmain : 0 ≤ mainConstant C U) (hm : 0 ≤ M) (hk : 0 ≤ K)
    (hlarge : 12*mainConstant C U ≤ L)
    (hmass : mass c N ≤ M*(X:ℝ)/L)
    (htail : M*(X:ℝ)/L*(K*(N:ℝ)^(1/16:ℝ)/Real.sqrt D) ≤ ((X:ℝ)/L^A)/12)
    (hdef : defectBudget N ≤ ((X:ℝ)/L^A)/12)
    (E : ℝ) (hE : E ≤ mainConstant C U*(X:ℝ)/L^(A+1)) :
    E+mass c N*(K*(N:ℝ)^(1/16:ℝ)/Real.sqrt D)+defectBudget N ≤ ((X:ℝ)/L^A)/4 := by
  have hLp : 0 < L := by linarith
  have hmain' : mainConstant C U*(X:ℝ)/L^(A+1) ≤ ((X:ℝ)/L^A)/12 := by
    rw [pow_succ]
    calc
      _ ≤ (L/12)*(X:ℝ)/(L^A*L) := by gcongr <;> linarith
      _ = _ := by field_simp [hLp.ne'] <;> ring
  have htail' := (mul_le_mul_of_nonneg_right hmass (show 0 ≤ K*(N:ℝ)^(1/16:ℝ)/Real.sqrt D by positivity)).trans htail
  linarith only [hE,hmain',htail',hdef]

/-- Uniform main-term bound with the AP hypothesis discharged. Only the
numerical singular-tail/defect thresholds and the scale hypotheses remain. -/
theorem channel_main_converted (hGRH : Horizon.UniformSpectrum.PrimitiveGRH) :
    ∃ C U K : ℝ, 0 < C ∧ 0 < U ∧ 0 < K ∧
      ∀ (c : Channel) (X N D A B k : ℕ) (Z : ℝ),
      4 ≤ X → X ≤ N → N ≤ 2*X → Even N → 1 ≤ D → D^3 ≤ N → D < (N+2)/3 → D ≤ X →
      1 ≤ Z → Z^4 = (X:ℝ) → 1 ≤ logScale X → logScale X ≤ 2*Real.log (X:ℝ) →
      (D:ℝ)*(logScale X)^B ≤ Z → 1+Real.log (D:ℝ) ≤ logScale X →
      A+5 ≤ k → A+k+5 ≤ B →
      ‖((Horizon.TwoChannels.residual singularSeries c N : ℝ):ℂ)-channelCorrelation c X N D‖ ≤
      mainConstant C U*(X:ℝ)/(logScale X)^(A+1)+mass c N*(K*(N:ℝ)^(1/16:ℝ)/Real.sqrt D)+defectBudget N := by
  obtain ⟨C,U,K,hC,hU,hK,hmain⟩ := channel_complete_log_of_grh hGRH (show (0:ℝ)<1/16 by norm_num)
  refine ⟨C,U,K,hC,hU,hK,?_⟩
  intro c X N D A B k Z hx hn hn' he hd hc hcentral hdX hz hz4 hL hcompare hcut hlog hk hb
  let L := logScale X
  let a := 2*rowConstant C U*Z^3*L^(k+2)
  let b := 48*(X:ℝ)*L/L^k
  have hr := rowConstant_nonneg C U hC.le hU.le
  obtain ⟨hH,hHN,_,_⟩ := rowWidth_bounds L k N hL (by omega)
  have hw : ∀ p ∈ semiOuter N, 0 < rowWidth L k (N/p) ∧ rowWidth L k (N/p) ≤ N/p := by
    intro p hp
    have hh := semiOuter_bounds N p hp
    have hy : 1 ≤ N/p := by omega
    exact ⟨(rowWidth_bounds L k (N/p) hL hy).1,(rowWidth_bounds L k (N/p) hL hy).2.1⟩
  have h := hmain c X N D (rowWidth L k N) (fun p => rowWidth L k (N/p)) a b
    (by omega) hn hn' he (by omega) (by omega) hc hcentral hH hHN hw
    (by dsimp [a]; positivity) (by dsimp [b]; positivity) (by
      intro d hd'
      haveI : NeZero d := ⟨by have hh := (mem_Icc.mp hd').1; omega⟩
      exact channel_error_conversion C U Z X N d k c hC.le hU.le hx hn hn'
        ((mem_Icc.mp hd').2.trans hdX) hz hz4 hL hcompare)
  exact h.trans (add_le_add (add_le_add (log_budget_conversion X D A B k Z L C U hz hz4 hL hC.le hU.le hd hcut hlog hk hb) le_rfl) le_rfl)

/-- A deliberately loose power bound for the singular tail. All constants
are fixed before X; the criterion is subsequently supplied by log little-o. -/
theorem tail_threshold (X N D A B : ℕ) (Z L M K : ℝ)
    (hX : 1 ≤ X) (hN : 1 ≤ N) (hNX : N ≤ 2*X) (hD : 1 ≤ D)
    (hZ : 1 ≤ Z) (hz4 : Z^4 = (X:ℝ)) (hL : 1 ≤ L)
    (hm : 0 ≤ M) (hk : 0 ≤ K) (hcut : Z ≤ 2*(D:ℝ)*L^B)
    (hsmall : (48*M*K)^16*L^(16*(A+B)) ≤ (X:ℝ)) :
    M*(X:ℝ)/L*(K*(N:ℝ)^(1/16:ℝ)/Real.sqrt D) ≤ ((X:ℝ)/L^A)/12 := by
  let W := (X:ℝ)^(1/16:ℝ)
  let v := (N:ℝ)^(1/16:ℝ)
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : 0 ≤ (X:ℝ) := by positivity
  have hn0 : 0 ≤ (N:ℝ) := by positivity
  have hw0 : 0 ≤ W := Real.rpow_nonneg hx0 _
  have hv0 : 0 ≤ v := Real.rpow_nonneg hn0 _
  have hw16 : W^16 = (X:ℝ) := by
    dsimp only [W]
    rw [← Real.rpow_mul_natCast hx0]
    norm_num
  have hv16 : v^16 = (N:ℝ) := by
    dsimp only [v]
    rw [← Real.rpow_mul_natCast hn0]
    norm_num
  have hw : 1 ≤ W := by
    apply le_of_pow_le_pow_left₀ (by decide : 16 ≠ 0) hw0
    rw [hw16,one_pow]
    exact hx
  have hw4 : W^4 = Z := by
    apply le_antisymm
    · apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
      rw [← pow_mul,hz4]
      norm_num <;> exact hw16.le
    · apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
      rw [← pow_mul,hz4]
      norm_num <;> exact hw16.ge
  have hv : v ≤ 2*W := by
    apply le_of_pow_le_pow_left₀ (by decide : 16 ≠ 0) (by positivity)
    rw [hv16,mul_pow,hw16]
    have hh : (N:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hNX
    norm_num <;> linarith
  have hLp : 0 < L := by linarith
  have hpow : 1 ≤ L^B := one_le_pow₀ hL
  have hD0 : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hDs := Real.sqrt_pos.2 hD0
  have hsq : W^2 ≤ 2*Real.sqrt (D:ℝ)*L^B := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    have he : (W^2)^2 = Z := by rw [← pow_mul]; norm_num <;> exact hw4
    rw [he,mul_pow,mul_pow,Real.sq_sqrt hD0.le]
    have hh : L^B ≤ (L^B)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hpow) (show 0 ≤ L^B by positivity)]
    calc
      _ ≤ 2*(D:ℝ)*L^B := hcut
      _ ≤ 4*(D:ℝ)*(L^B)^2 := by
        have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(D:ℝ) by positivity)
        nlinarith only [hh',show 0 ≤ (D:ℝ)*(L^B)^2 by positivity]
      _ = _ := by ring
  have hW : 48*M*K*L^(A+B) ≤ W := by
    apply le_of_pow_le_pow_left₀ (by decide : 16 ≠ 0) hw0
    rw [mul_pow,← pow_mul,hw16]
    simpa [Nat.mul_comm] using hsmall
  have hW0 : 0 < W := by linarith
  have hrat : K*v/Real.sqrt D ≤ 4*K*L^B/W := by
    apply (div_le_div_iff₀ hDs hW0).2
    calc
      _ ≤ K*(2*W)*W := by gcongr
      _ = 2*K*W^2 := by ring
      _ ≤ 2*K*(2*Real.sqrt (D:ℝ)*L^B) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by ring
  have hfinal : 48*M*K*L^B*L^A ≤ L*W := by
    calc
      _ = 48*M*K*L^(A+B) := by rw [pow_add]; ring
      _ ≤ W := hW
      _ ≤ L*W := by nlinarith only [mul_nonneg (sub_nonneg.mpr hL) hw0]
  calc
    _ ≤ M*(X:ℝ)/L*(4*K*L^B/W) := mul_le_mul_of_nonneg_left hrat (by positivity)
    _ = (X:ℝ)*(4*M*K*L^B)/(L*W) := by ring
    _ ≤ _ := by
      rw [div_div]
      apply (div_le_div_iff₀ (by positivity : 0 < L*W) (by positivity : 0 < L^A*12)).2
      have hh := mul_le_mul_of_nonneg_right hfinal hx0
      nlinarith only [hh]

theorem defect_threshold (X N A : ℕ) (Z L : ℝ) (hN : 1 ≤ N) (hNX : N ≤ 2*X)
    (hZ : 1 ≤ Z) (hz4 : Z^4 = (X:ℝ)) (hL : 1 ≤ L) (hlog : Real.log (N:ℝ) ≤ L)
    (hsmall : (24/Real.log 2)^2*L^(2*(A+2)) ≤ (X:ℝ)) :
    defectBudget N ≤ ((X:ℝ)/L^A)/12 := by
  have hl : 0 < L := by linarith
  have hs : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh : (24/Real.log 2)*L^(A+2) ≤ Z^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow,← pow_mul,← pow_mul]
    norm_num <;> simpa [Nat.mul_comm,hz4] using hsmall
  apply (defect_conversion X N Z L hN hNX hZ hz4 hL hlog).trans
  rw [div_div]
  apply (le_div_iff₀ (by positivity : 0 < L^A*12)).2
  have he := mul_le_mul_of_nonneg_right hh (show 0 ≤ Z^2 by positivity)
  rw [pow_add] at he
  rw [← hz4]
  calc
    _ = 24/Real.log 2*(L^A*L^2)*Z^2 := by ring
    _ ≤ Z^2*Z^2 := he
    _ = Z^4 := by ring

/-- The last two numerical criteria are eventually true, uniformly in N,D.
The caller retains the rounded fourth-root scale from A2. -/
theorem eventually_tail_defect (A B : ℕ) (M K : ℝ) (hm : 0 ≤ M) (hk : 0 ≤ K) :
    ∀ᶠ X : ℕ in atTop, ∀ (N D : ℕ) (Z : ℝ),
      1 ≤ N → N ≤ 2*X → 1 ≤ D → 1 ≤ Z → Z^4 = (X:ℝ) →
      1 ≤ logScale X → Z ≤ 2*(D:ℝ)*(logScale X)^B →
      M*(X:ℝ)/logScale X*(K*(N:ℝ)^(1/16:ℝ)/Real.sqrt D) ≤ ((X:ℝ)/(logScale X)^A)/12 ∧
      defectBudget N ≤ ((X:ℝ)/(logScale X)^A)/12 := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    eventually_logScale ((48*M*K)^16) (16*(A+B)),
    eventually_logScale ((24/Real.log 2)^2) (2*(A+2))] with X hX ht hd
  intro N D Z hN hNX hD hZ hz4 hL hcut
  have hlog : Real.log (N:ℝ) ≤ logScale X := by
    have hh := (row_logs X N 1 hX hN hNX (by decide) hX).2.1
    linarith
  exact ⟨tail_threshold X N D A B Z (logScale X) M K hX hN hNX hD hZ hz4 hL hm hk hcut ht,
    defect_threshold X N A Z (logScale X) hN hNX hZ hz4 hL hlog hd⟩

/-- Eventual hmain, uniform in both channels and in every admissible
fourth-root cutoff. The same D can therefore be used by the local and global
branches. No structural theorem or Prachar input is needed here. -/
theorem eventually_main (hGRH : Horizon.UniformSpectrum.PrimitiveGRH) (A B k : ℕ)
    (hk : A+5 ≤ k) (hb : A+k+5 ≤ B) :
    ∀ᶠ X : ℕ in atTop, ∀ (D : ℕ) (Z : ℝ),
      1 ≤ D → D^4 ≤ X → 1 ≤ Z → Z^4 = (X:ℝ) →
      (D:ℝ)*(logScale X)^B ≤ Z → Z ≤ 2*(D:ℝ)*(logScale X)^B →
      4*(D:ℝ) ≤ Real.sqrt X →
      ∀ (c : Channel) (N : ℕ), X ≤ N → N ≤ 2*X → Even N →
      ‖((Horizon.TwoChannels.residual singularSeries c N : ℝ):ℂ)-channelCorrelation c X N D‖ ≤
        ((X:ℝ)/(logScale X)^A)/4 := by
  obtain ⟨C,U,K,hC,hU,hK,hmain⟩ := channel_main_converted hGRH
  have hr := rowConstant_nonneg C U hC.le hU.le
  have hmain0 : 0 ≤ mainConstant C U := by unfold mainConstant; positivity
  have hm : 0 ≤ massConstant := by
    unfold massConstant
    have hcheb := Horizon.Global.chebConst_nonneg
    have hlog := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
    positivity
  have hlarge : ∀ᶠ X : ℕ in atTop, 6*Real.exp 1 ≤ (X:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  have hbig : ∀ᶠ X : ℕ in atTop, Real.exp (12*mainConstant C U) ≤ (X:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (4:ℕ), hlarge, hbig,
    eventually_mass .prime, eventually_mass .semi,
    eventually_tail_defect A B massConstant K hm hK.le] with X hX hlarge hbig hp hq ht
  intro D Z hD hD4 hz hz4 hcut hcut' hsq c N hN hNX he
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hL : 1 ≤ logScale X := by
    unfold logScale
    linarith [Real.log_nonneg (show 1 ≤ 6*(X:ℝ) by linarith)]
  have hcompare : logScale X ≤ 2*Real.log (X:ℝ) := by
    have hh := Real.log_le_log (show 0 < 6*Real.exp 1 by positivity) hlarge
    rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne',Real.log_exp] at hh
    unfold logScale
    rw [Real.log_mul (by norm_num) hx.ne']
    linarith
  have hmainlarge : 12*mainConstant C U ≤ logScale X := by
    have hh := Real.log_le_log (Real.exp_pos (12*mainConstant C U)) hbig
    rw [Real.log_exp] at hh
    have hh' := Real.log_le_log hx (show (X:ℝ) ≤ 6*(X:ℝ) by linarith)
    unfold logScale
    linarith
  have hD3 : D^3 ≤ N := by
    have hh : D^3 ≤ D^4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact hh.trans (hD4.trans hN)
  have hdX : D ≤ X := by
    have hh : D^1 ≤ D^4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    simpa using hh.trans hD4
  have hsX : Real.sqrt (X:ℝ) ≤ (X:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hx.le
    rw [Real.sq_sqrt hx.le]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx1) hx.le]
  have h4D : 4*D ≤ X := by
    have hh : 4*(D:ℝ) ≤ (X:ℝ) := hsq.trans hsX
    exact_mod_cast hh
  have hcentral : D < (N+2)/3 := by omega
  have hdlog : 1+Real.log (D:ℝ) ≤ logScale X := (row_logs X D 1 (by omega) hD (by omega) (by decide) (by omega)).2.1
  have hmass : mass c N ≤ massConstant*(X:ℝ)/logScale X := by
    cases c with
    | prime => exact hp N (mem_Icc.mpr ⟨hN,hNX⟩)
    | semi => exact hq N (mem_Icc.mpr ⟨hN,hNX⟩)
  obtain ⟨hta,hde⟩ := ht N D Z (by omega) hNX hD hz hz4 hL hcut'
  have h := hmain c X N D A B k Z hX hN hNX he hD hD3 hcentral hdX hz hz4 hL hcompare hcut hdlog hk hb
  exact h.trans (main_threshold_numeric X N D A (logScale X) Z C U K massConstant
    hx hL hz hz4 c hmain0 hm hK.le hmainlarge hmass hta hde _ le_rfl)

end Horizon.MainThreshold
