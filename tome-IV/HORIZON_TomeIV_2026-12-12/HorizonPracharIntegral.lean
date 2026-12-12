/- SPDX-License-Identifier: Apache-2.0
T265-D1: exact step-integral bridge to Goldston–Yıldırım (1998), (1.4).
No analytic theorem is asserted without an explicit premise.
-/
import HorizonPracharBridge
open Finset MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Horizon.PracharBridge
open Horizon.UniformSpectrum Horizon.StructureInput Horizon.TwoChannels

/-- For integer h and real y≥0, the ordinary (y,y+h] prime-power
sum is exactly the integer window at floor y, since h is integral. -/
def integralVariance (q X h : ℕ) [NeZero q] : ℝ :=
  ∑ a : (ZMod q)ˣ, ∫ y in (X:ℝ)..(2*X:ℝ), (intervalError a ⌊y⌋₊ h)^2

/-- Prachar as quoted in Goldston–Yıldırım, CJM 50 (1998), (1.1)–(1.4),
restricted to integer scales and lengths. This is a published analytic
input, not a newly proved theorem in this file. -/
def PracharIntegralGRH : Prop := PrimitiveGRH →
  ∃ C : ℝ, 0 < C ∧ ∀ (q X h : ℕ) [NeZero q], 2 ≤ X → q ≤ X →
    1 ≤ h → h ≤ X → integralVariance q X h ≤ C*X*h*(Real.log ((q:ℝ)*X))^2

/-- Any function of a natural-valued floor is constant on a unit open interval. -/
theorem floor_step (f : ℕ → ℝ) (n : ℕ) :
    IntervalIntegrable (fun y : ℝ => f ⌊y⌋₊) volume (n:ℝ) ((n:ℝ)+1) ∧
    (∫ y in (n:ℝ)..((n:ℝ)+1), f ⌊y⌋₊) = f n := by
  have he : Set.EqOn (fun y : ℝ => f ⌊y⌋₊) (fun _ : ℝ => f n)
      (Set.Ioo (n:ℝ) ((n:ℝ)+1)) := by
    intro y hy
    have hn : 0 ≤ y := (Nat.cast_nonneg n).trans hy.1.le
    show f ⌊y⌋₊ = f n
    rw [(Nat.floor_eq_iff hn).mpr ⟨hy.1.le,hy.2⟩]
  constructor
  · apply (intervalIntegrable_congr_uIoo (by
      rw [Set.uIoo_of_le (by linarith : (n:ℝ) ≤ (n:ℝ)+1)]
      exact he)).mpr
    exact intervalIntegrable_const
  · rw [intervalIntegral.integral_congr_Ioo_of_le (by linarith : (n:ℝ) ≤ (n:ℝ)+1) he,
      intervalIntegral.integral_const,show (n:ℝ)+1-(n:ℝ)=1 by ring,one_smul]

/-- Integrating a floor step function over integer endpoints is exactly
finite summation; no continuity or asymptotic remainder is required. -/
theorem floor_integral_sum (f : ℕ → ℝ) (m n : ℕ) (hmn : m ≤ n) :
    IntervalIntegrable (fun y : ℝ => f ⌊y⌋₊) volume (m:ℝ) (n:ℝ) ∧
    (∫ y in (m:ℝ)..(n:ℝ), f ⌊y⌋₊) = ∑ y ∈ Ico m n, f y := by
  refine Nat.le_induction ?_ ?_ n hmn
  · simp
  · intro k hk ih
    obtain ⟨hi,hs⟩ := floor_step f k
    have hi' : IntervalIntegrable (fun y : ℝ => f ⌊y⌋₊) volume (k:ℝ) ((k+1:ℕ):ℝ) := by
      simpa only [Nat.cast_add,Nat.cast_one] using hi
    have hs' : (∫ y in (k:ℝ)..((k+1:ℕ):ℝ), f ⌊y⌋₊) = f k := by
      simpa only [Nat.cast_add,Nat.cast_one] using hs
    refine ⟨ih.1.trans hi',?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hi',ih.2,hs',
      Finset.sum_Ico_succ_top hk]

/-- The factor 3 from [X,4X] is exactly two adjacent dyadic intervals. -/
theorem sampled_eq_integrals (q X h : ℕ) [NeZero q] : sampledVariance q X h =
    integralVariance q X h + integralVariance q (2*X) h := by
  unfold sampledVariance integralVariance
  rw [← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  let f (y : ℕ) := (intervalError a y h)^2
  have h1 := (floor_integral_sum f X (2*X) (by omega)).2
  have h2 := (floor_integral_sum f (2*X) (4*X) (by omega)).2
  push_cast at h1 h2
  change (∑ y ∈ Ico X (4*X), f y) =
    (∫ y in (X:ℝ)..(2*X:ℝ), f ⌊y⌋₊) +
    ∫ y in ((2*X:ℕ):ℝ)..(2*((2*X:ℕ):ℝ)), f ⌊y⌋₊
  push_cast
  rw [show (2:ℝ)*(2*X)=4*X by ring,h1,h2]
  exact (Finset.sum_Ico_consecutive f (by omega : X ≤ 2*X) (by omega : 2*X ≤ 4*X)).symm

/-- Convert the exact published dyadic bound to the sampled interface. -/
theorem sampled_of_integral (hv : PracharIntegralGRH) : PracharSampledGRH := by
  intro hGRH
  obtain ⟨C,hC,h⟩ := hv hGRH
  refine ⟨27*C,by positivity,?_⟩
  intro q X J _ hX hqX hJ hJX
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from NeZero.pos q)
  have hqle : (q:ℝ) ≤ X := by exact_mod_cast hqX
  let L := 1+Real.log (X:ℝ)
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hx1]
  have hlogq := Real.log_le_log hq hqle
  have hlog2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hlog1 : 0 ≤ Real.log ((q:ℝ)*X) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq1 hx1)
  have hlog1' : Real.log ((q:ℝ)*X) ≤ 3*L := by
    rw [Real.log_mul hq.ne' hx.ne']
    dsimp [L]; linarith [Real.log_nonneg hx1]
  have hx2 : 0 < (2:ℝ)*X := by positivity
  have hlog2n : 0 ≤ Real.log ((q:ℝ)*(2*X)) := Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le hq1 (by linarith))
  have hlog2' : Real.log ((q:ℝ)*(2*X)) ≤ 3*L := by
    rw [Real.log_mul hq.ne' hx2.ne', Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hx.ne']
    dsimp [L]; linarith [Real.log_nonneg hx1]
  have hs1 : (Real.log ((q:ℝ)*X))^2 ≤ 9*L^2 := by nlinarith
  have hs2 : (Real.log ((q:ℝ)*(2*X)))^2 ≤ 9*L^2 := by nlinarith
  have hb1 := h q X J hX hqX hJ hJX
  have hb2 := h q (2*X) J (by omega) (by omega) hJ (by omega)
  push_cast at hb2
  rw [sampled_eq_integrals]
  calc
    _ ≤ C*(X:ℝ)*J*(Real.log ((q:ℝ)*X))^2 +
        C*(2*(X:ℝ))*J*(Real.log ((q:ℝ)*(2*X)))^2 := add_le_add hb1 hb2
    _ ≤ C*(X:ℝ)*J*(9*L^2) + C*(2*(X:ℝ))*J*(9*L^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hs1 (by positivity))
        (mul_le_mul_of_nonneg_left hs2 (by positivity))
    _ = _ := by dsimp [L]; ring

/-- Historical target with only the three *published* interfaces in
addition to primitive GRH. No claim that the interfaces are kernel-proved. -/
theorem quantitative_of_prachar_integral (hGRH : PrimitiveGRH)
    (hv : PracharIntegralGRH) (hbsg : BSGPolynomial) (hs : SandersDirection) :
    QuantitativeTarget singularSeries :=
  quantitative_of_published_variance hGRH (sampled_of_integral hv) hbsg hs

end Horizon.PracharBridge
