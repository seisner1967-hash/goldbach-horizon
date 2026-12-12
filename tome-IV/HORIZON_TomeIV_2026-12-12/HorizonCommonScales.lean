/- SPDX-License-Identifier: Apache-2.0
T265-A4. Common dyadic scales. Candidate, not compiled in authoring environment. -/
import T265A3Audit

open Filter Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.CommonScales
open Horizon.GlobalConversion Horizon.LocalConversion Horizon.MainThreshold
open Horizon.Global Horizon.GridFreeze Horizon.TwoChannels Horizon.CompleteMain
open Horizon.UniformSpectrum

/-- The complete common scale, retaining both lower and upper rounding bounds. -/
structure Scales (A B k J X : ℕ) where
  D : ℕ
  Z : ℝ
  T : ℕ
  H : ℕ
  V : ℕ
  Hmax : ℕ
  xlarge : 256 ≤ X
  log_one : 1 ≤ logScale X
  k_margin : A+5 ≤ k
  b_margin : A+k+5 ≤ B
  j_margin : 2*A+2 ≤ J
  d_pos : 1 ≤ D
  d_fourth : D^4 ≤ X
  z_one : 1 ≤ Z
  z_fourth : Z^4 = (X:ℝ)
  d_floor : D = ⌊Z/(logScale X)^B⌋₊
  d_upper : (D:ℝ) ≤ Z
  d_product_upper : (D:ℝ)*(logScale X)^B ≤ Z
  d_lower : Z ≤ 2*(D:ℝ)*(logScale X)^B
  d_small : 4*(D:ℝ) ≤ Real.sqrt X
  tail : tailCriterion X D
  t_pos : 0 < T
  t_floor : T = ⌊(X:ℝ)^(1/3:ℝ)⌋₊
  t_cube : T^3 ≤ X
  x_cube : X ≤ 8*T^3
  t_log : (T:ℝ)^2*(logScale X)^J ≤ X
  h_pos : 0 < H
  h_floor : H = ⌊(X:ℝ)/(logScale X)^J⌋₊
  h_upper : (H:ℝ)*(logScale X)^J ≤ X
  h_lower : (X:ℝ) ≤ 2*(H:ℝ)*(logScale X)^J
  v_def : V = min H (X/200)
  v_eq : V = H
  v_small : 200*V ≤ X
  max_floor : Hmax = ⌊Z⌋₊
  max_pos : 0 < Hmax
  max_fourth : Hmax^4 ≤ X
  max_lower : Z ≤ 2*(Hmax:ℝ)
  freeze : globalBudget D (2*X+1)*(changeBudget X H T:ℝ) ≤ (((X:ℝ)/(logScale X)^A)/4)^2
  main : ∀ (c : Channel) (N : ℕ), X ≤ N → N ≤ 2*X → Even N →
    ‖((Horizon.TwoChannels.residual singularSeries c N : ℝ):ℂ)-channelCorrelation c X N D‖ ≤
      ((X:ℝ)/(logScale X)^A)/4

/-- Unbounded logarithmic scale. -/
theorem eventually_log_large (C : ℝ) : ∀ᶠ X : ℕ in atTop, C ≤ logScale X := by
  have he : ∀ᶠ X : ℕ in atTop, Real.exp C ≤ (X:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (1:ℕ), he] with X hX hlarge
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have ha := Real.log_le_log (Real.exp_pos C) hlarge
  rw [Real.log_exp] at ha
  have hb := Real.log_le_log hx (show (X:ℝ) ≤ 6*(X:ℝ) by linarith)
  unfold logScale
  linarith

/-- Cubic and grid scales with lower bounds sufficient for the later direction argument. -/
theorem auxiliary_scales (X J : ℕ) (L : ℝ) (hX : 256 ≤ X) (hJ : 1 ≤ J)
    (hL : 200 ≤ L) (hsize : 8*L^(3*J) ≤ (X:ℝ)) :
    ∃ T H : ℕ, 0 < T ∧ T = ⌊(X:ℝ)^(1/3:ℝ)⌋₊ ∧ T^3 ≤ X ∧ X ≤ 8*T^3 ∧ (T:ℝ)^2*L^J ≤ X ∧
      0 < H ∧ H = ⌊(X:ℝ)/L^J⌋₊ ∧ (H:ℝ)*L^J ≤ X ∧
      (X:ℝ) ≤ 2*(H:ℝ)*L^J ∧ 200*H ≤ X := by
  have hx : (256:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0:ℝ) ≤ X := by linarith
  have hl : 1 ≤ L := by linarith
  have hp : 0 < L^J := pow_pos (by linarith) _
  have hp1 : 1 ≤ L^J := one_le_pow₀ hl
  have hp200 : 200 ≤ L^J := by
    calc
      200 ≤ L := hL
      _ = L^1 := by simp
      _ ≤ L^J := pow_le_pow_right₀ hl hJ
  let Y := (X:ℝ)^(1/3:ℝ)
  have hy0 : 0 ≤ Y := Real.rpow_nonneg hx0 _
  have hy3 : Y^3 = (X:ℝ) := by
    dsimp only [Y]
    rw [← Real.rpow_mul_natCast hx0]
    norm_num
  have hy2 : 2 ≤ Y := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) hy0
    rw [hy3]
    norm_num <;> linarith
  have hroot : L^J ≤ Y := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) hy0
    rw [hy3, ← pow_mul, Nat.mul_comm J 3]
    have hnon := pow_nonneg (show 0 ≤ L by linarith) (3*J)
    linarith
  let T := ⌊Y⌋₊
  obtain ⟨ht,hth,htu,_⟩ := floor_half Y hy2
  change 1 ≤ T at ht
  change Y/2 ≤ (T:ℝ) at hth
  change (T:ℝ) ≤ Y at htu
  have ht3 : T^3 ≤ X := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg T) htu 3
    rw [hy3] at hh
    exact_mod_cast hh
  have hxt : X ≤ 8*T^3 := by
    have hh := pow_le_pow_left₀ hy0 (show Y ≤ 2*(T:ℝ) by linarith) 3
    rw [hy3,mul_pow] at hh
    norm_num at hh
    exact_mod_cast hh
  have htlog : (T:ℝ)^2*L^J ≤ X := by
    calc
      _ ≤ Y^2*Y := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg T) htu 2) hroot hp.le (by positivity)
      _ = _ := by rw [← hy3]; ring
  have hsize' : 2 ≤ (X:ℝ)/L^J := by
    apply (le_div_iff₀ hp).2
    have hh : (L^J)^1 ≤ (L^J)^3 := pow_le_pow_right₀ hp1 (by decide)
    rw [pow_one, ← pow_mul, Nat.mul_comm J 3] at hh
    have hnon := pow_nonneg (show 0 ≤ L by linarith) (3*J)
    linarith
  let H := ⌊(X:ℝ)/L^J⌋₊
  obtain ⟨hh,hhh,hhu,_⟩ := floor_half ((X:ℝ)/L^J) hsize'
  change 1 ≤ H at hh
  change (X:ℝ)/L^J/2 ≤ (H:ℝ) at hhh
  change (H:ℝ) ≤ (X:ℝ)/L^J at hhu
  have hupper := (le_div_iff₀ hp).1 hhu
  have hlower := (div_le_iff₀ hp).1 (show (X:ℝ)/L^J ≤ 2*(H:ℝ) by linarith)
  have hsmall : 200*H ≤ X := by
    have hh' : 200*(H:ℝ) ≤ (X:ℝ) := by
      calc 200*(H:ℝ) ≤ L^J*(H:ℝ) := mul_le_mul_of_nonneg_right hp200 (Nat.cast_nonneg H)
        _ = (H:ℝ)*L^J := by ring
        _ ≤ (X:ℝ) := hupper
    exact_mod_cast hh'
  exact ⟨T,H,by omega,rfl,ht3,hxt,htlog,by omega,rfl,hupper,hlower,hsmall⟩

/-- The original cutoff proof and main-term proof are intersected before
    choosing D, retaining the spectral rounding bounds discarded by the audit corollary. -/
theorem eventually_scales (hGRH : PrimitiveGRH) (A B k J : ℕ)
    (hk : A+5 ≤ k) (hb : A+k+5 ≤ B) (hj : 2*A+2 ≤ J) :
    ∀ᶠ X : ℕ in atTop, Nonempty (Scales A B k J X) := by
  filter_upwards [eventually_ge_atTop (256:ℕ), eventually_fourth_cutoff B,
    eventually_main hGRH A B k hk hb, eventually_log_large 200,
    eventually_log_large (16*38*energyConstant), eventually_logScale 8 (3*J)]
    with X hx hcut hmain hL hlarge hsize
  obtain ⟨D,Z,hddef,hd,hz,hz4,hd4,hdz,hzd,hsmall,htail⟩ := hcut
  have hl : 1 ≤ logScale X := by linarith
  have hp : 0 < (logScale X)^B := pow_pos (by linarith) _
  have hdu : (D:ℝ)*(logScale X)^B ≤ Z := by
    apply (le_div_iff₀ hp).1
    rw [hddef]
    exact Nat.floor_le (div_nonneg (by linarith) hp.le)
  obtain ⟨T,H,ht,htdef,ht3,hxt,htlog,hh,hhdef,hhu,hhl,hhsmall⟩ :=
    auxiliary_scales X J (logScale X) hx (by omega) hL hsize
  have hz2 : 2 ≤ Z := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (show 0 ≤ Z by linarith)
    rw [hz4]
    have hx' : (256:ℝ) ≤ X := by exact_mod_cast hx
    norm_num <;> linarith
  let Hmax := ⌊Z⌋₊
  obtain ⟨hm,hmlo,hmhi,_⟩ := floor_half Z hz2
  change 1 ≤ Hmax at hm
  change Z/2 ≤ (Hmax:ℝ) at hmlo
  change (Hmax:ℝ) ≤ Z at hmhi
  have hm4 : Hmax^4 ≤ X := by
    have hh' := pow_le_pow_left₀ (Nat.cast_nonneg Hmax) hmhi 4
    rw [hz4] at hh'
    exact_mod_cast hh'
  have hv : H ≤ X/200 := (Nat.le_div_iff_mul_le (by decide : 0 < 200)).2 (by simpa [Nat.mul_comm] using hhsmall)
  have hf := freeze_conversion X H T D A J (logScale X) (by omega) hd hd4 hl le_rfl ht hxt hhu htlog hj hlarge
  exact ⟨{ D := D, Z := Z, T := T, H := H, V := H, Hmax := Hmax,
             xlarge := hx, log_one := hl, k_margin := hk, b_margin := hb, j_margin := hj,
             d_pos := hd, d_fourth := hd4, z_one := hz, z_fourth := hz4,
             d_floor := hddef, d_upper := hdz, d_product_upper := hdu, d_lower := hzd, d_small := hsmall, tail := htail,
             t_pos := ht, t_floor := htdef, t_cube := ht3, x_cube := hxt, t_log := htlog,
             h_pos := hh, h_floor := hhdef, h_upper := hhu, h_lower := hhl,
             v_def := (min_eq_left hv).symm, v_eq := rfl, v_small := hhsmall,
             max_floor := rfl, max_pos := by omega, max_fourth := hm4, max_lower := by linarith,
             freeze := hf, main := hmain D Z hd hd4 hz hz4 hdu hzd hsmall }⟩

end Horizon.CommonScales
