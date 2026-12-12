/- SPDX-License-Identifier: Apache-2.0
T265-C. Scalar growth and finite obstruction; candidate, not kernel checked. -/
import HorizonJointBounds

open Filter Finset
open scoped BigOperators Classical Pointwise
noncomputable section
namespace Horizon.FinalGrowth
open Horizon.StructureInput Horizon.StructureRarity Horizon.FiniteEnergy
open Horizon.GlobalConversion Horizon.CommonScales

/-- A strictly forbidden integer length, rather than an exponential lower bound. -/
theorem forbidden_length (S : Finset ℕ) (A : Finset ℤ)
    (X K q M V Hmax h : ℕ) (L : ℝ) (J : ℕ) (P : ℝ)
    (hX : 0 < X) (hL : 1 ≤ L) (hV : (X:ℝ) ≤ 2*(V:ℝ)*L^J)
    (hS : S ⊆ Icc X (2*X)) (hA : A.Nonempty) (hAS : A ⊆ integerImage S)
    (hK : (A+A).card ≤ K*A.card) (hq : 0 < q) (hM : 1 ≤ M)
    (hdir : direction q M ⊆ (2:ℕ) • A - (2:ℕ) • A)
    (hlocal : LocalCap S V Hmax P) (hh : 0 < h) (hhmax : h ≤ Hmax)
    (hbad : (K:ℝ)^5*P < Real.sqrt (h:ℝ)) :
    (M:ℝ) ≤ 5*L^J*(h:ℝ) := by
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hp : 1 ≤ L^J := one_le_pow₀ hL
  by_contra hn
  have hlt : 5*L^J*(h:ℝ) < M := lt_of_not_ge hn
  have hbase : 1 ≤ L^J*(h:ℝ) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hh'),hp,hh']
  have hhm : (h:ℝ) ≤ M := by nlinarith only [hlt, mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ (h:ℝ) by positivity)]
  have hM2 : 1 < M := by exact_mod_cast (show (1:ℝ) < M by linarith)
  have hMsub : ((M-1:ℕ):ℝ) = (M:ℝ)-1 := by simp [Nat.cast_sub hM]
  have hm4 : 4*L^J*(h:ℝ) ≤ ((M-1:ℕ):ℝ) := by rw [hMsub]; linarith
  have hshort : h*(2*X) ≤ V*(M-1) := by
    have hh0 : 0 ≤ (h:ℝ) := by positivity
    have hv0 : 0 ≤ (V:ℝ) := by positivity
    have hc : (h:ℝ)*(2*(X:ℝ)) ≤ (V:ℝ)*((M-1:ℕ):ℝ) := calc
      _ ≤ (h:ℝ)*(2*(2*(V:ℝ)*L^J)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV (by norm_num)) hh0
      _ = (V:ℝ)*(4*L^J*(h:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm4 hv0
    exact_mod_cast hc
  exact (not_lt_of_ge (direction_local_obstruction S A X K q M h V Hmax P hS hA hAS hK hq hM2 hh
    (by exact_mod_cast hhm) hhmax hshort hdir hlocal)) hbad

/-- A uniform logarithmic bound on the integer BSG parameter. -/
theorem doubling_parameter (G L t : ℝ) (e : ℕ) (hG : 0 < G)
    (hL : 1 ≤ L) (ht : 1 ≤ t) (hlog : Real.log L ≤ t) :
    ∃ K : ℕ, 2 ≤ K ∧ G*L^e*Real.exp t ≤ (K:ℝ) ∧
      Real.log (K:ℝ) ≤ (G+(e:ℝ)+3)*t := by
  let y := G*L^e*Real.exp t
  have hy : 0 ≤ y := by dsimp [y]; positivity
  let K := ⌊y⌋₊+2
  have hK : 2 ≤ K := by dsimp [K]; omega
  have hk0 : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hlow : y ≤ (K:ℝ) := by
    have hf := Nat.lt_floor_add_one y
    dsimp only [K]; push_cast; linarith
  have hu : (K:ℝ) ≤ y+2 := by
    have hf := Nat.floor_le hy
    dsimp only [K]; push_cast; linarith
  have hp : 1 ≤ L^e := one_le_pow₀ hL
  have hex : 1 ≤ Real.exp t := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hprod : 1 ≤ L^e*Real.exp t := by nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hex),hp,hex]
  have hb : (K:ℝ) ≤ (G+2)*L^e*Real.exp t := by
    dsimp only [y] at hu
    nlinarith only [hu,hprod]
  have hl := Real.log_le_log hk0 hb
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp] at hl
  have hlg := Real.log_le_sub_one_of_pos (show 0 < G+2 by linarith)
  have hg' : G+2 ≤ (G+2)*t := by nlinarith only [mul_nonneg (show 0 ≤ G+2 by linarith) (sub_nonneg.mpr ht)]
  have he' := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (e:ℝ) by positivity)
  exact ⟨K,hK,hlow,by nlinarith only [hl,hlg,hg',he']⟩

/-- All power comparisons are eventual, using just 5β < 1. -/
theorem eventually_growth (β C : ℝ) (hβ : 0 < β) (hβ5 : 5*β < 1) (hC : 0 < C) :
    ∀ᶠ X : ℕ in atTop, let L := logScale X; let t := L^β
      1 ≤ L ∧ 1 ≤ t ∧ Real.log L ≤ t ∧ C*t^5 < L := by
  have htop : Tendsto (fun X : ℕ => logScale X) atTop atTop :=
    tendsto_atTop.2 (fun C => eventually_log_large C)
  have hpow := (tendsto_rpow_atTop (show 0 < 1-5*β by linarith)).comp htop
  have hlarge : ∀ᶠ X : ℕ in atTop, C+1 ≤ (logScale X)^(1-5*β) :=
    hpow.eventually (eventually_ge_atTop _)
  have hlog := htop.eventually ((isLittleO_log_rpow_atTop hβ).bound (by norm_num : (0:ℝ)<1))
  filter_upwards [eventually_log_large 1,hlarge,hlog] with X hL hbig hlg
  let L := logScale X
  let t := L^β
  change 1 ≤ L ∧ 1 ≤ t ∧ Real.log L ≤ t ∧ C*t^5 < L
  have hL0 : 0 < L := by dsimp [L]; linarith
  have ht : 1 ≤ t := by
    dsimp [t]; rw [← Real.one_rpow β]; exact Real.rpow_le_rpow zero_le_one hL hβ.le
  have he : t^5*(L^(1-5*β)) = L := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hL0.le, ← Real.rpow_add hL0]
    have he : β*((5:ℕ):ℝ)+(1-5*β) = 1 := by push_cast; ring
    rw [he,Real.rpow_one]
  have ht0 : 0 < t^5 := by positivity
  have hh := mul_lt_mul_of_pos_left (show C < L^(1-5*β) by linarith [hbig]) ht0
  rw [he] at hh
  refine ⟨hL,ht,?_,by simpa only [mul_comm] using hh⟩
  simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
    abs_of_nonneg (Real.rpow_nonneg (show (0:ℝ) ≤ logScale X by linarith) β),one_mul] using hlg

end Horizon.FinalGrowth
