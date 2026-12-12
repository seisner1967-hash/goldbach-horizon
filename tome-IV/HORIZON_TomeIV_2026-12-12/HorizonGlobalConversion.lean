/- SPDX-License-Identifier: Apache-2.0
T265-A2. Finite global conversions and eventual scales. Candidate, not compiled here. -/
import T265A1Audit

open Filter Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.GlobalConversion
open Horizon.Global Horizon.TwoChannels Horizon.GridFreeze Horizon.UniformSpectrum
open Horizon.LocalConversion Horizon.FiniteEnergy

def logScale (x : ℝ) : ℝ := 1 + Real.log (6*x)
def massConstant : ℝ := 36*chebConst + 8*Real.log 4 + 2
def energyConstant : ℝ := 6*chebConst + 8*Real.exp 6

theorem mass_dyadic (X N : ℕ) (L : ℝ) (c : Channel)
    (hX : 2 ≤ X) (hN : X ≤ N) (hN' : N ≤ 2*X)
    (hL : 1 ≤ L) (hlog : L ≤ 2*Real.log (X:ℝ))
    (hroot : L^2 ≤ (X:ℝ)) : mass c N ≤ massConstant*(X:ℝ)/L := by
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn2 : (N:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hN'
  have hln := Real.log_le_log hx (show (X:ℝ) ≤ N by exact_mod_cast hN)
  have hlogN : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hLp : 0 < L := by linarith
  have hsmall : L/2 ≤ Real.log (N:ℝ) := by linarith
  have hsr : Real.sqrt (N:ℝ) ≤ 2*(X:ℝ)/L := by
    apply (le_div_iff₀ hLp).2
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity : 0 ≤ 2*(X:ℝ))
    rw [mul_pow, Real.sq_sqrt hn.le]
    calc
      _ ≤ (2*(X:ℝ))*(X:ℝ) := by gcongr
      _ ≤ (2*(X:ℝ))^2 := by nlinarith only [sq_nonneg (X:ℝ)]
  have hcheb := chebConst_nonneg
  have hlog4 := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
  cases c with
  | prime =>
    have hslog : Real.log (Real.sqrt (N:ℝ)) = Real.log (N:ℝ)/2 := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow hn]; ring
    have hden : L/4 ≤ Real.log (Real.sqrt (N:ℝ)) := by rw [hslog]; linarith
    have hdenp : 0 < Real.log (Real.sqrt (N:ℝ)) := by linarith
    have hp : Real.log 4*(N:ℝ)/Real.log (Real.sqrt (N:ℝ)) ≤ 8*Real.log 4*(X:ℝ)/L := by
      calc
        _ ≤ Real.log 4*(2*(X:ℝ))/(L/4) := by gcongr <;> positivity
        _ = _ := by ring
    have h := prime_mass_le N (by omega)
    calc
      _ ≤ 8*Real.log 4*(X:ℝ)/L + 2*(X:ℝ)/L := h.trans (add_le_add hp hsr)
      _ = (8*Real.log 4+2)*(X:ℝ)/L := by ring
      _ ≤ _ := by
        unfold massConstant
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hx.le) hLp.le
  | semi =>
    have hp : 9*chebConst*(N:ℝ)/Real.log (N:ℝ) ≤ 36*chebConst*(X:ℝ)/L := by
      calc
        _ ≤ 9*chebConst*(2*(X:ℝ))/(L/2) := by gcongr <;> positivity
        _ = _ := by ring
    apply (semi_mass_le N (by omega)).trans (hp.trans ?_)
    unfold massConstant
    apply div_le_div_of_nonneg_right _ hLp.le
    nlinarith only [mul_nonneg hlog4 hx.le, hx.le]

theorem global_conversion (X D : ℕ) (L : ℝ) (hX : 1 ≤ X) (hD : 1 ≤ D)
    (hD4 : D^4 ≤ X) (hL : 1 ≤ L) (hlog : logScale X ≤ L) :
    globalBudget D (2*X+1) ≤ energyConstant*(X:ℝ)*L := by
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hd : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hd4 : (D:ℝ)^4 ≤ (X:ℝ) := by exact_mod_cast hD4
  have hdx : D ≤ X := by
    have ht : D^1 ≤ D^4 := Nat.pow_le_pow_right (show 0 < D by omega) (by decide)
    simpa using ht.trans hD4
  have hm : ((2*X+1:ℕ):ℝ) ≤ 3*(X:ℝ) := by push_cast; linarith
  have hlogM : Real.log ((2*X+1:ℕ):ℝ) ≤ L := by
    have h := Real.log_le_log (show (0:ℝ) < ((2*X+1:ℕ):ℝ) by positivity)
      (show ((2*X+1:ℕ):ℝ) ≤ 6*(X:ℝ) by linarith)
    unfold logScale at hlog
    linarith
  have hlogM0 : 0 ≤ Real.log ((2*X+1:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*X+1 by omega))
  have hlogD0 : 0 ≤ Real.log (D:ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  have hlogD : 1+Real.log (D:ℝ) ≤ L := by
    have h := Real.log_le_log hd (show (D:ℝ) ≤ 6*(X:ℝ) by
      have hh : (D:ℝ) ≤ X := by exact_mod_cast hdx
      linarith)
    unfold logScale at hlog
    linarith
  unfold globalBudget energyConstant
  calc
    _ ≤ 2*chebConst*(3*(X:ℝ))*L + 2*(4*(X:ℝ))*(Real.exp 6*L) := by
      have hc := chebConst_nonneg
      have hm' : ((2*X+1:ℕ):ℝ)+(D:ℝ)^4 ≤ 4*(X:ℝ) := by linarith
      gcongr <;> positivity
    _ = _ := by ring

/-- A real fourth root is used only for spectral scaling, not for the integer cutoff. -/
theorem spectral_conversion (X D B : ℕ) (C L Z : ℝ)
    (hX : 1 ≤ X) (hD : 1 ≤ D) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hZ : 1 ≤ Z) (hZ4 : Z^4 = (X:ℝ)) (hupper : (D:ℝ) ≤ Z)
    (hlower : Z ≤ 2*(D:ℝ)*L^B) (hlog : logScale X ≤ L) :
    spectralBudget C X D ≤ (C+7+2*Real.exp 6)*Z^3*L^(B+1) := by
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hd : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hz : 0 < Z := by linarith
  have hsq : Real.sqrt (X:ℝ) = Z^2 := by rw [← hZ4, show Z^4 = (Z^2)^2 by ring, Real.sqrt_sq (by positivity)]
  have hcube : (X:ℝ)^(3/4:ℝ) = Z^3 := by
    rw [← hZ4, ← Real.rpow_natCast Z 4, ← Real.rpow_mul hz.le]
    norm_num [Real.rpow_natCast]
  have hd2 : (D:ℝ)^2 ≤ (X:ℝ) := by
    calc
      _ ≤ Z^2 := by gcongr
      _ ≤ Z^4 := by
        have hh : 1 ≤ Z^2 := one_le_pow₀ hZ
        nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg Z)]
      _ = _ := hZ4
  have hlx : 1+Real.log (X:ℝ) ≤ L := by
    have hh := Real.log_le_log hx (show (X:ℝ) ≤ 6*(X:ℝ) by linarith)
    unfold logScale at hlog
    linarith
  have hld : 1+Real.log ((D:ℝ)^2) ≤ L := (add_le_add le_rfl (Real.log_le_log (by positivity) hd2)).trans hlx
  have hratio : (X:ℝ)/(D:ℝ) ≤ 2*Z^3*L^B := by
    apply (div_le_iff₀ hd).2
    rw [← hZ4]
    calc
      Z^4 = Z^3*Z := by ring
      _ ≤ Z^3*(2*(D:ℝ)*L^B) := by gcongr
      _ = _ := by ring
  have hz3 : 1 ≤ Z^3 := one_le_pow₀ hZ
  have hz23 : Z^2 ≤ Z^3 := by
    calc
      _ = Z^2*1 := by ring
      _ ≤ Z^2*Z := by gcongr
      _ = _ := by ring
  have hlB : 1 ≤ L^B := one_le_pow₀ hL
  have hlpow : L ≤ L^(B+1) := by rw [pow_succ]; nlinarith only [mul_nonneg (sub_nonneg.mpr hlB) (show 0 ≤ L by linarith)]
  have hunit : 1 ≤ L^(B+1) := hL.trans hlpow
  unfold spectralBudget
  rw [hsq,hcube]
  calc
    _ ≤ C*(Z^3*L) + 2*Z*Z^2 + Z^2*L + 3 + Real.exp 6*L*(2*Z^3*L^B) := by
      gcongr <;> first
        | positivity
        | exact add_nonneg zero_le_one (Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hD)))
        | exact mul_nonneg (Real.exp_pos 6).le (by linarith)
    _ ≤ C*(Z^3*L^(B+1)) + 2*Z^3*L^(B+1) + Z^3*L^(B+1) + 3*(Z^3*L^(B+1)) + Real.exp 6*L*(2*Z^3*L^B) := by
      have h1 : 2*Z*Z^2 ≤ 2*Z^3*L^(B+1) := by
        calc
          _ = 2*Z^3*1 := by ring
          _ ≤ _ := by gcongr
      have h2 : 3 ≤ 3*(Z^3*L^(B+1)) := by
        have hh := one_le_mul_of_one_le_of_one_le hz3 hunit
        linarith
      have h3 : C*(Z^3*L) ≤ C*(Z^3*L^(B+1)) := by gcongr
      have h4 : Z^2*L ≤ Z^3*L^(B+1) := by gcongr
      exact add_le_add (add_le_add (add_le_add (add_le_add h3 h1) h4) h2) le_rfl
    _ ≤ (C+7+2*Real.exp 6)*Z^3*L^(B+1) := by
      rw [pow_succ L B]
      have he : 0 ≤ Z^3*(L^B*L) := by positivity
      nlinarith only [he]

/-- Scalar freeze bound using a cube-scale integer T with X <= 8 T^3. -/
theorem change_conversion (X H T : ℕ) (hT : 0 < T) (hXT : X ≤ 8*T^3) :
    (changeBudget X H T:ℝ) ≤ 19*(H:ℝ)+17*(T:ℝ)^2+2 := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have htpos : (0:ℝ) < T := by linarith
  have hxt : (X:ℝ) ≤ 8*(T:ℝ)^3 := by exact_mod_cast hXT
  have ha : ((H/T^2:ℕ):ℝ) ≤ (H:ℝ)/(T:ℝ)^2 := by
    apply (le_div_iff₀ (by positivity : 0 < (T:ℝ)^2)).2
    exact_mod_cast Nat.div_mul_le_self H (T^2)
  have hb : ((2*X/T:ℕ):ℝ) ≤ 16*(T:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ htpos
    calc
      _ ≤ 2*(X:ℝ) := by exact_mod_cast Nat.div_mul_le_self (2*X) T
      _ ≤ _ := by linarith
  have ht2 : 1 ≤ (T:ℝ)^2 := one_le_pow₀ ht
  have hc : ((2*X/T:ℕ):ℝ)+1 ≤ 17*(T:ℝ)^2 := by linarith
  unfold changeBudget
  push_cast
  calc
    _ ≤ 2*((H:ℝ)+1)+((H:ℝ)/(T:ℝ)^2+1)*(17*(T:ℝ)^2) := by gcongr
    _ = _ := by field_simp <;> ring

theorem freeze_conversion (X H T D A J : ℕ) (L : ℝ)
    (hX : 1 ≤ X) (hD : 1 ≤ D) (hD4 : D^4 ≤ X) (hL : 1 ≤ L)
    (hlog : logScale X ≤ L) (hT : 0 < T) (hXT : X ≤ 8*T^3)
    (hH : (H:ℝ)*L^J ≤ X) (hT2 : (T:ℝ)^2*L^J ≤ X)
    (hJ : 2*A+2 ≤ J) (hlarge : 16*38*energyConstant ≤ L) :
    globalBudget D (2*X+1)*(changeBudget X H T:ℝ) ≤ (((X:ℝ)/L^A)/4)^2 := by
  have hLp : 0 < L := by linarith
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have ht2 : 1 ≤ (T:ℝ)^2 := one_le_pow₀ ht
  have hLj : 0 < L^J := by positivity
  have hsmall : L^J ≤ (X:ℝ) := by
    calc
      _ = 1*L^J := by ring
      _ ≤ (T:ℝ)^2*L^J := by gcongr
      _ ≤ _ := hT2
  have hchange : (changeBudget X H T:ℝ)*L^J ≤ 38*(X:ℝ) := by
    calc
      _ ≤ (19*(H:ℝ)+17*(T:ℝ)^2+2)*L^J :=
      mul_le_mul_of_nonneg_right (change_conversion X H T hT hXT) hLj.le
      _ ≤ _ := by nlinarith only [show (19*(H:ℝ)+17*(T:ℝ)^2+2)*L^J = 19*((H:ℝ)*L^J)+17*((T:ℝ)^2*L^J)+2*L^J by ring, hH,hT2,hsmall]
  have hE : 0 ≤ energyConstant := by unfold energyConstant; positivity [chebConst_nonneg]
  have hp : L^(2*A+2) ≤ L^J := by gcongr
  have hp' : (L^A)^2*L^2 ≤ L^J := by rw [← pow_mul, ← pow_add]; simpa [Nat.mul_comm] using hp
  have hbud := global_conversion X D L hX hD hD4 hL hlog
  have hprod : globalBudget D (2*X+1)*(changeBudget X H T:ℝ) ≤ energyConstant*(X:ℝ)*L*(38*(X:ℝ)/L^J) := by
    exact mul_le_mul hbud ((le_div_iff₀ hLj).2 hchange) (by positivity) (by positivity)
  have hp'' : (16*38*energyConstant)*L*(L^A)^2 ≤ L^J := by
    calc
      _ ≤ L*L*(L^A)^2 := by gcongr
      _ = (L^A)^2*L^2 := by ring
      _ ≤ _ := hp'
  apply hprod.trans
  calc
    _ = (38*energyConstant*(X:ℝ)^2*L)/L^J := by ring
    _ ≤ (X:ℝ)^2/(16*(L^A)^2) := by
      apply (div_le_div_iff₀ hLj (by positivity : 0 < 16*(L^A)^2)).2
      have h := mul_le_mul_of_nonneg_right hp'' (sq_nonneg (X:ℝ))
      nlinarith only [h]
    _ = _ := by ring

/-- Integer part bounds, with no asymptotic constants hidden. -/
theorem floor_half (y : ℝ) (hy : 2 ≤ y) :
    1 ≤ ⌊y⌋₊ ∧ y/2 ≤ (⌊y⌋₊:ℝ) ∧ (⌊y⌋₊:ℝ) ≤ y ∧ y < (⌊y⌋₊:ℝ)+1 := by
  have hf := Nat.floor_le (show 0 ≤ y by linarith)
  have hs := Nat.lt_floor_add_one y
  exact ⟨(Nat.one_le_floor_iff y).2 (by linarith), by linarith, hf, hs⟩

/-- Generic eventually large logarithmic scales, pulled back to natural X. -/
theorem eventually_logScale (C : ℝ) (n : ℕ) :
    ∀ᶠ X : ℕ in atTop, C*(logScale X)^n ≤ (X:ℝ) := by
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Horizon.LocalConversion.Audit.eventually_logpow_le C n)

theorem eventually_mass (c : Channel) :
    ∀ᶠ X : ℕ in atTop, ∀ N ∈ Icc X (2*X), mass c N ≤ massConstant*(X:ℝ)/logScale X := by
  have hlarge : ∀ᶠ X : ℕ in atTop, 6*Real.exp 1 ≤ (X:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (2:ℕ), hlarge, eventually_logScale 1 2] with X hX hbig hs
  intro N hN
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlog := Real.log_le_log (show 0 < 6*Real.exp 1 by positivity) hbig
  rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne',Real.log_exp] at hlog
  have hL : 1 ≤ logScale X := by
    unfold logScale
    have hh := Real.log_nonneg (show 1 ≤ 6*(X:ℝ) by
      have : (2:ℝ) ≤ X := by exact_mod_cast hX
      linarith)
    linarith
  have hcompare : logScale X ≤ 2*Real.log (X:ℝ) := by
    unfold logScale
    rw [Real.log_mul (by norm_num) hx.ne']
    linarith
  exact mass_dyadic X N (logScale X) c hX (mem_Icc.mp hN).1 (mem_Icc.mp hN).2
    hL hcompare (by simpa using hs)

/-- D+1 rather than D is essential here: no factor 2^72 in the tail criterion. -/
theorem tail_from_rounding (X D B : ℕ) (L Z : ℝ) (hX : 1 ≤ X)
    (hL : 1 ≤ L) (hZ : 0 ≤ Z) (hZ4 : Z^4 = (X:ℝ))
    (hround : Z ≤ ((D:ℝ)+1)*L^B)
    (hlog : (Horizon.Ramanujan.divisorGrowthConstant 18:ℝ)^8*L^(72*B) ≤ (X:ℝ)) :
    tailCriterion X D := by
  have hLp : 0 < L := by linarith
  have hpow := pow_le_pow_left₀ hZ hround 72
  have h18 : Z^72 = (X:ℝ)^18 := by rw [show (72:ℕ) = 4*18 by decide, pow_mul,hZ4]
  rw [h18,mul_pow,← pow_mul] at hpow
  have hpow' : (X:ℝ)^18 ≤ ((D:ℝ)+1)^72 * L^(72*B) := by simpa [Nat.mul_comm] using hpow
  unfold tailCriterion
  apply le_of_mul_le_mul_right _ (show 0 < L^(72*B) by positivity)
  calc
    _ = ((Horizon.Ramanujan.divisorGrowthConstant 18:ℝ)^8*L^(72*B))*(X:ℝ)^17 := by ring
    _ ≤ (X:ℝ)*(X:ℝ)^17 := by gcongr
    _ = (X:ℝ)^18 := by ring
    _ ≤ _ := hpow'

/-- Bound the number of grid cells using the rounded width. -/
theorem grid_count_conversion (X H J : ℕ) (L : ℝ) (hH : 0 < H)
    (hL : 1 ≤ L) (hwidth : (X:ℝ) ≤ 2*(H:ℝ)*L^J) :
    ((X/H+1:ℕ):ℝ) ≤ 3*L^J := by
  have hh : (0:ℝ) < H := by exact_mod_cast hH
  have hdiv : ((X/H:ℕ):ℝ) ≤ 2*L^J := by
    apply le_of_mul_le_mul_right _ hh
    calc
      _ ≤ (X:ℝ) := by exact_mod_cast Nat.div_mul_le_self X H
      _ ≤ _ := by nlinarith only [hwidth]
  have hp : 1 ≤ L^J := one_le_pow₀ hL
  push_cast
  linarith

/-- Pure scalar version of the final global exponent; all factors are nonnegative. -/
theorem global_energy_numeric (X D H A B J : ℕ) (L Z G M U C K : ℝ)
    (S : Finset ℕ) (hx : 0 < (X:ℝ)) (hL : 1 ≤ L)
    (hz : 0 ≤ Z) (hz4 : Z^4 = (X:ℝ)) (hG : 0 ≤ G) (hM : 0 ≤ M) (hU : 0 ≤ U)
    (hK : 0 ≤ K) (hg0 : 0 ≤ globalBudget D (2*X+1))
    (hs0 : 0 ≤ spectralBudget C X D*K)
    (hg : globalBudget D (2*X+1) ≤ G*(X:ℝ)*L)
    (hspec : spectralBudget C X D*K ≤ U*Z^3*L^(B+1))
    (hw : ((X/H+1:ℕ):ℝ) ≤ 3*L^J)
    (he : (((X:ℝ)/L^A)/2)^4*(S.card:ℝ)^4 ≤ ((X/H+1:ℕ):ℝ)^3*
      (16*(globalBudget D (2*X+1)*(M*(X:ℝ)/L)^2*(spectralBudget C X D*K)^2))*
      additiveEnergy (4*X+1) S) :
    (S.card:ℝ)^4 ≤ (6912*G*M^2*U^2)*Real.sqrt (X:ℝ)*L^(4*A+2*B+1+3*J)*
      additiveEnergy (4*X+1) S := by
  have hlp : 0 < L := by linarith
  have hlne : L ≠ 0 := hlp.ne'
  have hE : 0 ≤ additiveEnergy (4*X+1) S := by unfold additiveEnergy; positivity
  have hsqrt : Real.sqrt (X:ℝ) = Z^2 := by rw [← hz4,show Z^4 = (Z^2)^2 by ring,Real.sqrt_sq (by positivity)]
  have hf : 0 < (((X:ℝ)/L^A)/2)^4 := by positivity
  apply le_of_mul_le_mul_left _ hf
  apply he.trans
  calc
    _ ≤ (3*L^J)^3*(16*(G*(X:ℝ)*L*(M*(X:ℝ)/L)^2*(U*Z^3*L^(B+1))^2))*
        additiveEnergy (4*X+1) S := by gcongr
    _ = (((X:ℝ)/L^A)/2)^4*((6912*G*M^2*U^2)*Real.sqrt (X:ℝ)*L^(4*A+2*B+1+3*J)*
        additiveEnergy (4*X+1) S) := by
      rw [hsqrt]
      rw [show 4*A+2*B+1+3*J = A*4+B*2+J*3+1 by omega]
      simp only [pow_add,pow_mul,pow_one]
      -- All logarithmic factors cancel without inequalities.
      field_simp [hlne] <;> rw [← hz4] <;> ring

/-- Eventual availability of the rounded fourth-root scale, including Rankin's
criterion. This is a scale statement, not a bound on the main-term error. -/
theorem eventually_fourth_cutoff (B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ D : ℕ, ∃ Z : ℝ,
      D = ⌊Z/(logScale X)^B⌋₊ ∧ 1 ≤ D ∧ 1 ≤ Z ∧ Z^4 = (X:ℝ) ∧
      D^4 ≤ X ∧ (D:ℝ) ≤ Z ∧ Z ≤ 2*(D:ℝ)*(logScale X)^B ∧
      4*(D:ℝ) ≤ Real.sqrt X ∧ tailCriterion X D := by
  filter_upwards [eventually_ge_atTop (256:ℕ), eventually_logScale 16 (B*4),
    eventually_logScale ((Horizon.Ramanujan.divisorGrowthConstant 18:ℝ)^8) (72*B)] with X hX hsize htail
  let L := logScale X
  let Z := (X:ℝ)^(1/4:ℝ)
  have hx : (256:ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0:ℝ) ≤ X := by linarith
  have hL : 1 ≤ L := by
    unfold L logScale
    have hh := Real.log_nonneg (show 1 ≤ 6*(X:ℝ) by linarith)
    linarith
  have hLp : 0 < L := by linarith
  have hz0 : 0 ≤ Z := Real.rpow_nonneg hx0 _
  have hz4 : Z^4 = (X:ℝ) := by
    dsimp only [Z]
    rw [← Real.rpow_mul_natCast hx0]
    norm_num
  have hz : 4 ≤ Z := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hz0
    rw [hz4]
    norm_num <;> exact_mod_cast hx
  have hpow : (2*L^B)^4 ≤ Z^4 := by
    rw [hz4,mul_pow,← pow_mul]
    norm_num <;> exact hsize
  have hsize' : 2 ≤ Z/L^B := by
    apply (le_div_iff₀ (by positivity : 0 < L^B)).2
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hz0 hpow
  let D := ⌊Z/L^B⌋₊
  obtain ⟨hd,hhalf,hupper,hround⟩ := floor_half (Z/L^B) hsize'
  change 1 ≤ D at hd
  change Z/L^B/2 ≤ (D:ℝ) at hhalf
  change (D:ℝ) ≤ Z/L^B at hupper
  change Z/L^B < (D:ℝ)+1 at hround
  have hdZ : (D:ℝ) ≤ Z := hupper.trans (div_le_self hz0 (one_le_pow₀ hL))
  have hlow : Z ≤ 2*(D:ℝ)*L^B := by
    have hh : Z/L^B ≤ 2*(D:ℝ) := by linarith
    exact (div_le_iff₀ (by positivity : 0 < L^B)).1 hh
  have hD4 : D^4 ≤ X := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg D) hdZ 4
    rw [hz4] at hh
    exact_mod_cast hh
  have hsq : Real.sqrt (X:ℝ) = Z^2 := by rw [← hz4,show Z^4 = (Z^2)^2 by ring,Real.sqrt_sq (by positivity)]
  have hcut : 4*(D:ℝ) ≤ Real.sqrt X := by
    rw [hsq]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz) hz0, hdZ]
  refine ⟨D,Z,rfl,hd,by linarith,hz4,hD4,hdZ,hlow,hcut,?_⟩
  apply tail_from_rounding X D B L Z (by omega) hL hz0 hz4 _ htail
  exact (div_le_iff₀ (by positivity : 0 < L^B)).1 hround.le

end Horizon.GlobalConversion
