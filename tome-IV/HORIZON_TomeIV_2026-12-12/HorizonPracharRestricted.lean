/- SPDX-License-Identifier: Apache-2.0
T265-D2. Narrow the external variance premise to q <= h <= X.
No existing audited file is modified.
-/
import HorizonPublishedSanders
open Finset MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Horizon.PracharBridge
open Horizon.Prachar Horizon.UniformSpectrum Horizon.StructureInput
open Horizon.TwoChannels Horizon.PublishedStructure

def PracharSampledRestricted : Prop := PrimitiveGRH →
  ∃ C : ℝ, 0 < C ∧ ∀ (q X h : ℕ) [NeZero q], 2 ≤ X → q ≤ X →
    q ≤ h → h ≤ X → sampledVariance q X h ≤ C*X*h*(1+Real.log X)^2

def PracharIntegralRestricted : Prop := PrimitiveGRH →
  ∃ C : ℝ, 0 < C ∧ ∀ (q X h : ℕ) [NeZero q], 2 ≤ X → q ≤ X →
    q ≤ h → h ≤ X → integralVariance q X h ≤ C*X*h*(Real.log ((q:ℝ)*X))^2

theorem reduced_prefix_of_restricted (hGRH : PrimitiveGRH) (hv : PracharSampledRestricted) :
    PracharReducedPrefix := by
  obtain ⟨C,hC,h⟩ := hv hGRH
  refine ⟨C,hC,?_⟩
  intro q X J _ hJ hsize
  have hq := NeZero.pos q
  have hmul : q ≤ q*J := by simpa using Nat.mul_le_mul_left q hJ
  have hsize' : 3*(q*J) ≤ X := by simpa [Nat.mul_assoc] using hsize
  have hqX : q ≤ X := by omega
  have hX : 2 ≤ X := by omega
  have hh : 1 ≤ q*J := by omega
  have hhX : q*J ≤ X := by omega
  have hsample := (sampling_le q X J hqX).trans (h q X (q*J) hX hqX hmul hhX)
  push_cast at hsample
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have he : C*(X:ℝ)*((q:ℝ)*(J:ℝ))*(1+Real.log X)^2 =
      (q:ℝ)*(C*X*J*(1+Real.log X)^2) := by ring
  rw [he] at hsample
  have hbase := le_of_mul_le_mul_left hsample hqR
  have hL : 1 ≤ 1+Real.log (X:ℝ) := by
    have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    linarith [Real.log_nonneg hx]
  have hpow : (1+Real.log (X:ℝ))^2 ≤ (1+Real.log (X:ℝ))^4 :=
    pow_le_pow_right₀ hL (by norm_num)
  exact hbase.trans (mul_le_mul_of_nonneg_left hpow (show 0 ≤ C*(X:ℝ)*J by positivity))

theorem restricted_sampled_of_integral (hv : PracharIntegralRestricted) : PracharSampledRestricted := by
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

theorem quantitative_of_restricted_published_inputs
    (hGRH : PrimitiveGRH) (hp : PracharIntegralRestricted)
    (hb : BSGTwoSet) (hs : SandersProperGAP) :
    QuantitativeTarget singularSeries :=
  Horizon.Quantitative.quantitativeTarget_of_inputs hGRH
    (reduced_prefix_of_restricted hGRH (restricted_sampled_of_integral hp))
    (bsgPolynomial_of_twoSet hb) (sandersDirection_of_properGAP hs)

end Horizon.PracharBridge
