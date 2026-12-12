/- SPDX-License-Identifier: Apache-2.0
T265-A4. Joint global energy and local cap with shared scales.
Candidate, no kernel check in authoring environment. -/
import HorizonCommonScales

open Finset Filter
open scoped BigOperators Classical
noncomputable section
namespace Horizon.JointBounds
open Horizon.CommonScales Horizon.GlobalConversion Horizon.LocalConversion
open Horizon.Global Horizon.GridFreeze Horizon.TwoChannels Horizon.CompleteMain
open Horizon.UniformSpectrum Horizon.FiniteEnergy Horizon.StructureRarity

/-- Any subset of the exceptional set at the integer-exponent relaxed threshold. -/
def Admissible (X A : ℕ) (ch : Channel) (S : Finset ℕ) : Prop :=
  S ⊆ Icc X (2*X) ∧ (∀ n ∈ S, Even n) ∧
  (∀ n ∈ S, (X:ℝ)/(logScale X)^A ≤ |Horizon.TwoChannels.residual singularSeries ch n|)

/-- The two constants in the global conversion are nonnegative. -/
theorem conversion_constants_nonneg : 0 ≤ massConstant ∧ 0 ≤ energyConstant := by
  have hc := chebConst_nonneg
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
  constructor
  · unfold massConstant; positivity
  · unfold energyConstant; positivity

/-- Assemble the two numerical branches for every channel and subset, with
    uniform constants chosen before X and before the common scales. -/
theorem joint_on_scales (hGRH : PrimitiveGRH) (hp : Horizon.Prachar.PracharReducedPrefix) :
    ∃ G Q : ℝ, 0 < G ∧ 0 < Q ∧ ∀ (A B k J X : ℕ) (s : Scales A B k J X),
      (∀ (ch : Channel) (n : ℕ), n ∈ Icc X (2*X) → mass ch n ≤ massConstant*(X:ℝ)/logScale X) →
      ∀ (ch : Channel) (S : Finset ℕ), Admissible X A ch S →
        (S.card:ℝ)^4 ≤ G*Real.sqrt (X:ℝ)*(logScale X)^(4*A+2*B+1+3*J)*additiveEnergy (4*X+1) S ∧
        LocalCap S s.V s.Hmax (Q*(logScale X)^(2*A+3)) := by
  obtain ⟨C,K,hC,hK,hglobal⟩ := grid_moving_energy hGRH
  obtain ⟨C',c,hC',hc,hlocal⟩ := localCap_explicit hp
  obtain ⟨hm,hG⟩ := conversion_constants_nonneg
  let U := K*(C+7+2*Real.exp 6)
  let G0 := 6912*energyConstant*massConstant^2*U^2
  let Q0 := 8*reflectionConstant C' (3/Real.log 2) c*massConstant
  have hu : 0 ≤ U := by dsimp [U]; positivity
  have hg0 : 0 ≤ G0 := by dsimp [G0]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq0 : 0 ≤ Q0 := by
    dsimp [Q0,reflectionConstant,prefixConstant]
    positivity
  refine ⟨G0+1,Q0+1,by linarith,by linarith,?_⟩
  intro A B k J X s hmass ch S hS
  obtain ⟨hsub,heven,hlarge⟩ := hS
  let L := logScale X
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X from lt_of_lt_of_le (by decide : 0 < 256) s.xlarge)
  have hl : 1 ≤ L := s.log_one
  have hlp : 0 < L := by linarith
  have hM : 0 ≤ massConstant*(X:ℝ)/L := by positivity
  have hlam : 0 ≤ (X:ℝ)/L^A := by positivity
  have hmain : ∀ n ∈ S, ‖((Horizon.TwoChannels.residual singularSeries ch n : ℝ):ℂ)-channelCorrelation ch X n s.D‖ ≤ ((X:ℝ)/L^A)/4 := by
    intro n hn
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp (hsub hn)
    exact s.main ch n hn1 hn2 (heven n hn)
  have hX : 1 ≤ X := le_trans (by decide : 1 ≤ 256) s.xlarge
  have hspec0 := spectralBudget_nonneg C X s.D hC.le (by exact_mod_cast s.xlarge) s.d_pos
  have hspec := spectral_conversion X s.D B C L s.Z hX s.d_pos hC.le hl s.z_one s.z_fourth s.d_upper s.d_lower le_rfl
  have hspec' : spectralBudget C X s.D*K ≤ U*s.Z^3*L^(B+1) := by
    calc
      _ ≤ ((C+7+2*Real.exp 6)*s.Z^3*L^(B+1))*K := mul_le_mul_of_nonneg_right hspec hK
      _ = _ := by dsimp [U]; ring
  have hbudget := global_conversion X s.D L hX s.d_pos s.d_fourth hl le_rfl
  have hw := grid_count_conversion X s.H J L s.h_pos hl s.h_lower
  have hfin := hglobal X s.D s.H s.T ch S ((X:ℝ)/L^A) (massConstant*(X:ℝ)/L)
    s.xlarge s.d_pos s.d_small s.h_pos s.t_pos s.t_cube hlam hM hsub (hmass ch) hlarge hmain s.freeze
  have henergy := global_energy_numeric X s.D s.H A B J L s.Z energyConstant massConstant U C K S
    hx hl (by linarith [s.z_one]) s.z_fourth hG hm hu hK (globalBudget_nonneg X s.D s.d_pos)
    (mul_nonneg hspec0 hK) hbudget hspec' hw hfin
  have hfreeze : globalBudget s.D (2*X+1)*(changeBudget X s.V s.T:ℝ) ≤ (((X:ℝ)/L^A)/4)^2 := by
    rw [s.v_eq]
    exact s.freeze
  have hcap := hlocal S X s.D s.T s.V s.Hmax A ch L massConstant hX s.d_pos s.d_fourth
    s.t_pos s.t_cube s.v_small s.max_fourth s.tail hl le_rfl hm hsub (hmass ch) hlarge hmain hfreeze
  constructor
  · apply henergy.trans
    change G0*Real.sqrt (X:ℝ)*L^(4*A+2*B+1+3*J)*additiveEnergy (4*X+1) S ≤ _
    have hE : 0 ≤ additiveEnergy (4*X+1) S := by unfold additiveEnergy; positivity
    have hGG : G0 ≤ G0+1 := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hGG (Real.sqrt_nonneg _)) (pow_nonneg hlp.le _)) hE
  · intro a q h B' ha hq hh hmax hspan hsub' hhit
    apply (hcap a q h B' ha hq hh hmax hspan hsub' hhit).trans
    change Q0*L^(2*A+3)*Real.sqrt (h:ℝ) ≤ _
    have hQQ : Q0 ≤ Q0+1 := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQQ (pow_nonneg hlp.le _)) (Real.sqrt_nonneg _)

/-- A single eventual package for the combinatorial contradiction. It preserves
    the actual finite scales instead of quantifying over arbitrary V and Hmax. -/
theorem eventually_joint_bounds (hGRH : PrimitiveGRH) (hp : Horizon.Prachar.PracharReducedPrefix)
    (A B k J : ℕ) (hk : A+5 ≤ k) (hb : A+k+5 ≤ B) (hj : 2*A+2 ≤ J) :
    ∃ G Q : ℝ, 0 < G ∧ 0 < Q ∧ ∀ᶠ X : ℕ in atTop,
      ∃ s : Scales A B k J X, ∀ (ch : Channel) (S : Finset ℕ), Admissible X A ch S →
        (S.card:ℝ)^4 ≤ G*Real.sqrt (X:ℝ)*(logScale X)^(4*A+2*B+1+3*J)*additiveEnergy (4*X+1) S ∧
        LocalCap S s.V s.Hmax (Q*(logScale X)^(2*A+3)) := by
  obtain ⟨G,Q,hG,hQ,hjoint⟩ := joint_on_scales hGRH hp
  refine ⟨G,Q,hG,hQ,?_⟩
  filter_upwards [eventually_scales hGRH A B k J hk hb hj,
    eventually_mass Channel.prime, eventually_mass Channel.semi] with X hs hmp hmq
  obtain ⟨s⟩ := hs
  refine ⟨s,hjoint A B k J X s ?_⟩
  intro ch n hn
  cases ch with
  | prime => exact hmp n hn
  | semi => exact hmq n hn

/-- The historical exceptional set has a real exponent and log X, whereas
    the analytic package uses an integer exponent and 1 + log(6X). -/
theorem bad_admissible (X a : ℕ) (A : ℝ) (ch : Channel)
    (hX : 1 ≤ X) (hlog : 1 ≤ Real.log (X:ℝ)) (hA : 0 ≤ A) (ha : A ≤ (a:ℝ)) :
    Admissible X a ch (bad singularSeries A ch X) := by
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hl : Real.log (X:ℝ) ≤ logScale X := by
    have hh := Real.log_le_log hx (show (X:ℝ) ≤ 6*(X:ℝ) by linarith)
    unfold logScale
    linarith
  have hL : 1 ≤ logScale X := hlog.trans hl
  have hd : (Real.log (X:ℝ))^A ≤ (logScale X)^a := by
    calc
      _ ≤ (logScale X)^A := Real.rpow_le_rpow (by linarith) hl hA
      _ ≤ (logScale X)^(a:ℝ) := Real.rpow_le_rpow_of_exponent_le hL ha
      _ = _ := Real.rpow_natCast _ _
  have hdpos : 0 < (Real.log (X:ℝ))^A := Real.rpow_pos_of_pos (by linarith) _
  have hth : (X:ℝ)/(logScale X)^a ≤ (X:ℝ)/(Real.log (X:ℝ))^A :=
    div_le_div_of_nonneg_left hx.le hdpos hd
  have hmem : ∀ n ∈ bad singularSeries A ch X, n ∈ Ioc X (2*X) ∧ Even n ∧
      (X:ℝ)/(Real.log (X:ℝ))^A < |Horizon.TwoChannels.residual singularSeries ch n| := by
    intro n hn
    unfold bad at hn
    obtain ⟨hn1,hn2⟩ := mem_filter.mp hn
    exact ⟨hn1,hn2.1,hn2.2⟩
  refine ⟨?_,?_,?_⟩
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (hmem n hn).1
    exact mem_Icc.mpr ⟨h1.le,h2⟩
  · intro n hn
    exact (hmem n hn).2.1
  · intro n hn
    exact hth.trans (hmem n hn).2.2.le

/-- Direct eventual bounds for both historical bad sets, including the
    real-exponent threshold. No structural theorem has yet been invoked. -/
theorem eventually_historical_bounds (hGRH : PrimitiveGRH) (hp : Horizon.Prachar.PracharReducedPrefix)
    (A : ℝ) (a B k J : ℕ) (hA : 0 ≤ A) (ha : A ≤ (a:ℝ))
    (hk : a+5 ≤ k) (hb : a+k+5 ≤ B) (hj : 2*a+2 ≤ J) :
    ∃ G Q : ℝ, 0 < G ∧ 0 < Q ∧ ∀ᶠ X : ℕ in atTop,
      ∃ s : Scales a B k J X, ∀ ch : Channel,
        ((bad singularSeries A ch X).card:ℝ)^4 ≤ G*Real.sqrt (X:ℝ)*(logScale X)^(4*a+2*B+1+3*J)*
          additiveEnergy (4*X+1) (bad singularSeries A ch X) ∧
        LocalCap (bad singularSeries A ch X) s.V s.Hmax (Q*(logScale X)^(2*a+3)) := by
  obtain ⟨G,Q,hG,hQ,hjoint⟩ := eventually_joint_bounds hGRH hp a B k J hk hb hj
  refine ⟨G,Q,hG,hQ,?_⟩
  have he : ∀ᶠ X : ℕ in atTop, Real.exp 1 ≤ (X:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [hjoint,he] with X hJ hbig
  obtain ⟨s,hs⟩ := hJ
  have hl := Real.log_le_log (Real.exp_pos 1) hbig
  rw [Real.log_exp] at hl
  exact ⟨s,fun ch => hs ch (bad singularSeries A ch X) (bad_admissible X a A ch
    (le_trans (by decide : 1 ≤ 256) s.xlarge) hl hA ha)⟩

end Horizon.JointBounds
