/- SPDX-License-Identifier: Apache-2.0
T265-C: candidate final conditional target, not kernel checked.
The structural propositions are explicit arguments, not new Lean axioms. -/
import HorizonFinalGrowth

open Filter Finset
open scoped BigOperators Classical Pointwise
noncomputable section
namespace Horizon.Quantitative
open Horizon.StructureInput Horizon.StructureRarity Horizon.FiniteEnergy
open Horizon.GlobalConversion Horizon.CommonScales Horizon.JointBounds Horizon.FinalGrowth
open Horizon.TwoChannels Horizon.UniformSpectrum

/-- Fixed constants in the logarithmic contradiction. -/
def kConst (G : ℝ) (e : ℕ) : ℝ := G+(e:ℝ)+3
def hConst (G Q : ℝ) (b e f : ℕ) : ℝ := 2+10*(b:ℝ)*kConst G e+2*max 1 Q+2*(f:ℝ)
def ellConst (G : ℝ) (b e : ℕ) : ℝ := 2+(b:ℝ)*kConst G e
def mConst (G Q : ℝ) (b e f J : ℕ) : ℝ := 5+(J:ℝ)+hConst G Q b e f

def growthConst (G Q C : ℝ) (b e f J : ℕ) : ℝ :=
  1+4*(1+Real.log 6+1+(b:ℝ)*kConst G e)+
    4*(hConst G Q b e f+1+Real.log 6+2)+
    4*C*(ellConst G b e)^4*(mConst G Q b e f J+2*ellConst G b e)

/-- Scalar consequences needed from the single large-log condition. -/
theorem growth_const_bounds (G Q C L t : ℝ) (b e f J : ℕ)
    (hG : 0 < G) (hC : 0 < C) (ht : 1 ≤ t)
    (hlarge : growthConst G Q C b e f J*t^5 < L) :
    4*(1+Real.log 6+1+(b:ℝ)*kConst G e)*t < L ∧
    4*(hConst G Q b e f+1+Real.log 6+2)*t < L ∧
    4*C*(ellConst G b e)^4*(mConst G Q b e f J+2*ellConst G b e)*t^5 < L := by
  have hl6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hq : 1 ≤ max 1 Q := le_max_left _ _
  have hk : 0 < kConst G e := by unfold kConst; positivity
  have hh : 0 < hConst G Q b e f := by unfold hConst; positivity
  have he : 0 < ellConst G b e := by unfold ellConst; positivity
  have hm : 0 < mConst G Q b e f J := by unfold mConst; positivity
  let u := 4*(1+Real.log 6+1+(b:ℝ)*kConst G e)
  let v := 4*(hConst G Q b e f+1+Real.log 6+2)
  let w := 4*C*(ellConst G b e)^4*(mConst G Q b e f J+2*ellConst G b e)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have ht5 : t ≤ t^5 := by
    calc
      t = t^1 := by ring
      _ ≤ t^5 := pow_le_pow_right₀ ht (by decide)
  have h5 : 0 ≤ t^5 := by positivity
  change (1+u+v+w)*t^5 < L at hlarge
  change u*t < L ∧ v*t < L ∧ w*t^5 < L
  refine ⟨?_,?_,?_⟩
  · exact ((mul_le_mul_of_nonneg_left ht5 hu).trans (mul_le_mul_of_nonneg_right (by linarith : u ≤ 1+u+v+w) h5)).trans_lt hlarge
  · exact ((mul_le_mul_of_nonneg_left ht5 hv).trans (mul_le_mul_of_nonneg_right (by linarith : v ≤ 1+u+v+w) h5)).trans_lt hlarge
  · exact (mul_le_mul_of_nonneg_right (by linarith : w ≤ 1+u+v+w) h5).trans_lt hlarge

/-- Finite contradiction from structural direction and analytic bounds, at a
single X. The only asymptotic condition is the scalar hlarge. -/
theorem exclude_large_set (S : Finset ℕ) (X a B k J b : ℕ) (s : Scales a B k J X)
    (G Q C t : ℝ) (hG : 0 < G) (hQ : 0 < Q) (hC : 0 < C) (hb : 1 ≤ b)
    (hstruct : ∀ (S : Finset ℕ) (P K : ℕ), S.Nonempty → 2 ≤ K →
      (∀ i ∈ S, ∀ j ∈ S, i+j < P) →
      (S.card:ℝ)^3 ≤ (K:ℝ)*additiveEnergy P S →
      ∃ (A : Finset ℤ) (q M : ℕ), A.Nonempty ∧ A ⊆ integerImage S ∧
        S.card ≤ K^b*A.card ∧ (A+A).card ≤ K^b*A.card ∧
        0 < q ∧ 1 ≤ M ∧ direction q M ⊆ (2:ℕ) • A - (2:ℕ) • A ∧
        Real.log (A.card:ℝ) ≤ C*(Real.log (2*((K^b:ℕ):ℝ)))^4*
          (Real.log (M:ℝ)+Real.log (2*Real.log (2*((K^b:ℕ):ℝ)))))
    (hS : S ⊆ Icc X (2*X))
    (he : (S.card:ℝ)^4 ≤ G*Real.sqrt (X:ℝ)*(logScale X)^(4*a+2*B+1+3*J)*additiveEnergy (4*X+1) S)
    (hloc : LocalCap S s.V s.Hmax (Q*(logScale X)^(2*a+3)))
    (ht : 1 ≤ t) (hlog : Real.log (logScale X) ≤ t)
    (hlarge : growthConst G Q C b (4*a+2*B+1+3*J) (2*a+3) J*t^5 < logScale X) :
    (S.card:ℝ) ≤ Real.sqrt (X:ℝ)*Real.exp (-t) := by
  let L := logScale X
  let e := 4*a+2*B+1+3*J
  let f := 2*a+3
  let cK := kConst G e
  let cH := hConst G Q b e f
  let cE := ellConst G b e
  let cM := mConst G Q b e f J
  let c0 := 1+Real.log 6
  let Q0 := max 1 Q
  have hL : 1 ≤ L := s.log_one
  have hL0 : 0 < L := by linarith
  have hX : 0 < X := by have := s.xlarge; omega
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  have hsq : 0 < Real.sqrt (X:ℝ) := Real.sqrt_pos.2 hx
  have hc0 : 0 ≤ c0 := by dsimp [c0]; have := Real.log_nonneg (show (1:ℝ) ≤ 6 by norm_num); linarith
  have hQ0 : 1 ≤ Q0 := le_max_left _ _
  have hQ0' : Q ≤ Q0 := le_max_right _ _
  have hQpos : 0 < Q0 := by linarith
  have hLx : L = Real.log (X:ℝ)+c0 := by
    dsimp [L,logScale,c0]; rw [Real.log_mul (by norm_num) hx.ne']; ring
  obtain ⟨hu,hv,hw⟩ := growth_const_bounds G Q C L t b e f J hG hC ht hlarge
  change 4*(c0+1+(b:ℝ)*cK)*t < L at hu
  replace hv : 4*(cH+c0+2)*t < L := by
    have hEq : (4*(hConst G Q b e f+1+Real.log 6+2)*t : ℝ) = 4*(hConst G Q b e f+(1+Real.log 6)+2)*t := by ring
    rw [hEq] at hv
    exact hv
  change 4*C*cE^4*(cM+2*cE)*t^5 < L at hw
  by_contra hn
  have hsize : Real.sqrt (X:ℝ)*Real.exp (-t) < (S.card:ℝ) := lt_of_not_ge hn
  have hs : (0:ℝ) < S.card := lt_trans (mul_pos hsq (Real.exp_pos _)) hsize
  have hne : S.Nonempty := card_pos.mp (by exact_mod_cast hs)
  obtain ⟨K,hK,hKlow,hKlog⟩ := doubling_parameter G L t e hG hL ht hlog
  change Real.log (K:ℝ) ≤ cK*t at hKlog
  have hk : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hk1 : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hKlog0 : 0 ≤ Real.log (K:ℝ) := Real.log_nonneg hk1
  have hsize' : Real.sqrt (X:ℝ) ≤ (S.card:ℝ)*Real.exp t := by
    have h := mul_le_mul_of_nonneg_right hsize.le (Real.exp_pos t).le
    rw [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] at h
    exact h
  have hG' : G*Real.sqrt (X:ℝ)*L^e ≤ (K:ℝ)*(S.card:ℝ) := calc
    _ = (G*L^e)*Real.sqrt (X:ℝ) := by ring
    _ ≤ (G*L^e)*((S.card:ℝ)*Real.exp t) := mul_le_mul_of_nonneg_left hsize' (by positivity)
    _ = (G*L^e*Real.exp t)*(S.card:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hKlow hs.le
  have hBSG := energy_to_BSG_input S (4*X+1) K (G*Real.sqrt (X:ℝ)*L^e) hne he hG'
  have hspan : ∀ i ∈ S, ∀ j ∈ S, i+j < 4*X+1 := by
    intro i hi j hj
    have hi' := (mem_Icc.mp (hS hi)).2
    have hj' := (mem_Icc.mp (hS hj)).2
    omega
  obtain ⟨A,q,M,hA,hAS,hAsize,hsmall,hq,hM,hdir,hSand⟩ := hstruct S (4*X+1) K hne hK hspan hBSG
  have ha : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have ha1 : (1:ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card from hA.card_pos)
  let Kb := K^b
  have hkb : (0:ℝ) < Kb := by dsimp [Kb]; positivity
  have hkb1 : (1:ℝ) ≤ Kb := by dsimp [Kb]; push_cast; exact one_le_pow₀ hk1
  have hkblog : Real.log (Kb:ℝ) = (b:ℝ)*Real.log (K:ℝ) := by dsimp [Kb]; push_cast; rw [Real.log_pow]
  have hkbLogUpper : Real.log (Kb:ℝ) ≤ (b:ℝ)*cK*t := by
    rw [hkblog,mul_assoc]; exact mul_le_mul_of_nonneg_left hKlog (by positivity)
  have hAsize' : (S.card:ℝ) ≤ (Kb:ℝ)*(A.card:ℝ) := by exact_mod_cast hAsize
  have hAlow := Real.log_le_log hs hAsize'
  rw [Real.log_mul hkb.ne' ha.ne'] at hAlow
  have hslog := Real.log_le_log (mul_pos hsq (Real.exp_pos _)) hsize.le
  rw [Real.log_mul hsq.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_sqrt hx.le] at hslog
  have hc0t : c0 ≤ c0*t := by nlinarith only [mul_nonneg hc0 (sub_nonneg.mpr ht)]
  have hAlarge : L/4 < Real.log (A.card:ℝ) := by
    nlinarith only [hAlow,hslog,hkbLogUpper,hu,hc0t,hLx,hc0]
  -- Choose the first integer beyond the forbidden local square threshold.
  let Θ := (Kb:ℝ)^10*(Q0*L^f)^2
  let h := ⌊Θ⌋₊+1
  have hΘ : 1 ≤ Θ := by
    have hp : 1 ≤ (Kb:ℝ)^10 := one_le_pow₀ hkb1
    have hlp : 1 ≤ L^f := one_le_pow₀ hL
    have hqL : 1 ≤ Q0*L^f := by nlinarith only [mul_nonneg (sub_nonneg.mpr hQ0) (sub_nonneg.mpr hlp),hQ0,hlp]
    have hq2 : 1 ≤ (Q0*L^f)^2 := one_le_pow₀ hqL
    dsimp [Θ]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq2),hp,hq2]
  have hh : 0 < h := by dsimp [h]; omega
  have hh0 : (0:ℝ) < h := by exact_mod_cast hh
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hfloor : Θ < (h:ℝ) := by dsimp [h]; push_cast; exact Nat.lt_floor_add_one Θ
  have hupper : (h:ℝ) ≤ 2*Θ := by
    have hf := Nat.floor_le (show 0 ≤ Θ by linarith)
    dsimp only [h]; push_cast; linarith
  have hbad : (Kb:ℝ)^5*(Q*L^f) < Real.sqrt (h:ℝ) := by
    have hP : (Kb:ℝ)^5*(Q*L^f) ≤ (Kb:ℝ)^5*(Q0*L^f) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ0' (by positivity)) (by positivity)
    apply hP.trans_lt
    have hsq' := Real.sq_sqrt hh0.le
    have hpos : 0 ≤ (Kb:ℝ)^5*(Q0*L^f) := by positivity
    by_contra hno
    have hn' := pow_le_pow_left₀ (Real.sqrt_nonneg (h:ℝ)) (le_of_not_gt hno) 2
    have heq : ((Kb:ℝ)^5*(Q0*L^f))^2 = Θ := by dsimp [Θ]; ring
    rw [hsq',heq] at hn'
    exact (not_le_of_gt hfloor) hn'
  have hlogh := Real.log_le_log hh0 hupper
  dsimp only [Θ] at hlogh
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_pow,Real.log_mul hQpos.ne' (by positivity),Real.log_pow] at hlogh
  push_cast at hlogh
  have hqlog := Real.log_le_sub_one_of_pos hQpos
  have h2log := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hflog := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (f:ℝ) by positivity)
  have hqt : Q0 ≤ Q0*t := by nlinarith only [mul_nonneg hQpos.le (sub_nonneg.mpr ht)]
  have hHlog : Real.log (h:ℝ) ≤ cH*t := by
    change Real.log (h:ℝ) ≤ (2+10*(b:ℝ)*cK+2*Q0+2*(f:ℝ))*t
    nlinarith only [hlogh,hqlog,h2log,hflog,hqt,hkbLogUpper,ht]
  -- Hmax is at least Z/2, Z^4 = X. Compare logarithms.
  have hz : 0 < s.Z := lt_of_lt_of_le zero_lt_one s.z_one
  have hm0 : (0:ℝ) < s.Hmax := by exact_mod_cast s.max_pos
  have hzlog := Real.log_le_log hz s.max_lower
  rw [Real.log_mul (by norm_num) hm0.ne'] at hzlog
  have hz4 := congrArg Real.log s.z_fourth
  rw [Real.log_pow] at hz4
  push_cast at hz4
  have hc0t' : c0+2 ≤ (c0+2)*t := by nlinarith only [mul_nonneg (show 0 ≤ c0+2 by linarith) (sub_nonneg.mpr ht)]
  have hhlogmax : Real.log (h:ℝ) ≤ Real.log (s.Hmax:ℝ) := by
    nlinarith only [hzlog,hz4,hLx,hHlog,hv,hc0t',h2log,hc0]
  have hhmax : h ≤ s.Hmax := by
    by_contra hn'
    have hh' : (s.Hmax:ℝ) < h := by exact_mod_cast (Nat.lt_of_not_ge hn')
    exact (not_lt_of_ge hhlogmax) (Real.log_lt_log hm0 hh')
  have hV : (X:ℝ) ≤ 2*(s.V:ℝ)*L^J := by rw [s.v_eq]; exact s.h_lower
  have hMbound := forbidden_length S A X Kb q M s.V s.Hmax h L J (Q*L^f)
    hX hL hV hS hA hAS hsmall hq hM hdir hloc hh hhmax hbad
  have hm : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hMlog := Real.log_le_log hm hMbound
  rw [Real.log_mul (by positivity) hh0.ne',Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hMlog
  have h5log := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)
  have hjlog := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (J:ℝ) by positivity)
  have hMlog' : Real.log (M:ℝ) ≤ cM*t := by
    change Real.log (M:ℝ) ≤ (5+(J:ℝ)+cH)*t
    nlinarith only [hMlog,h5log,hjlog,hHlog,ht]
  let ell := Real.log (2*(Kb:ℝ))
  have hell : 0 < ell := Real.log_pos (by nlinarith only [hkb1])
  have hellEq : ell = Real.log 2+Real.log (Kb:ℝ) := Real.log_mul (by norm_num) hkb.ne'
  have hellU : ell ≤ cE*t := by
    rw [hellEq]
    change Real.log 2+Real.log (Kb:ℝ) ≤ (2+(b:ℝ)*cK)*t
    nlinarith only [h2log,hkbLogUpper,ht]
  have he2 := Real.log_le_sub_one_of_pos (show 0 < 2*ell by positivity)
  have hsum : Real.log (M:ℝ)+Real.log (2*ell) ≤ (cM+2*cE)*t := by
    nlinarith only [hMlog',hellU,he2]
  have hcE : 0 < cE := by dsimp [cE,ellConst,kConst]; positivity
  have hcM : 0 < cM := by dsimp [cM,mConst,hConst,kConst]; positivity
  have hp4 : ell^4 ≤ (cE*t)^4 := pow_le_pow_left₀ hell.le hellU 4
  change Real.log (A.card:ℝ) ≤ C*ell^4*(Real.log (M:ℝ)+Real.log (2*ell)) at hSand
  have hfinal : Real.log (A.card:ℝ) ≤ C*cE^4*(cM+2*cE)*t^5 := calc
    _ ≤ _ := hSand
    _ ≤ C*ell^4*((cM+2*cE)*t) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ C*(cE*t)^4*((cM+2*cE)*t) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp4 hC.le) (by positivity)
    _ = _ := by ring
  linarith only [hAlarge,hfinal,hw]

/-- The original T144-R3 target, not a redefined exceptional set. -/
theorem quantitativeTarget_of_inputs (hGRH : PrimitiveGRH)
    (hp : Horizon.Prachar.PracharReducedPrefix) (hbsg : BSGPolynomial) (hsanders : SandersDirection) :
    QuantitativeTarget singularSeries := by
  intro A β hA hβ hβupper
  let a := ⌈A⌉₊
  let k := a+5
  let B := 2*a+10
  let J := 2*a+2
  have ha : A ≤ (a:ℝ) := Nat.le_ceil A
  have hk : a+5 ≤ k := le_rfl
  have hb : a+k+5 ≤ B := by dsimp [k,B]; omega
  have hj : 2*a+2 ≤ J := le_rfl
  obtain ⟨G,Q,hG,hQ,hjoint⟩ := eventually_historical_bounds hGRH hp A a B k J hA.le ha hk hb hj
  obtain ⟨b,hb',C,hC,hstruct⟩ := structural_direction hbsg hsanders
  let e := 4*a+2*B+1+3*J
  let f := 2*a+3
  have hc : 0 < growthConst G Q C b e f J := by
    have hl : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    have hq : 1 ≤ max 1 Q := le_max_left _ _
    unfold growthConst mConst hConst ellConst kConst
    positivity
  have hgrowth := eventually_growth β (growthConst G Q C b e f J) hβ (by linarith) hc
  have hres : ∀ᶠ X : ℕ in atTop,
      ∀ ch : Channel, ((bad singularSeries A ch X).card:ℝ) ≤
        Real.sqrt (X:ℝ)*Real.exp (-(Real.log (X:ℝ))^β) := by
    filter_upwards [hjoint,hgrowth] with X hjoint' hg
    obtain ⟨s,hs⟩ := hjoint'
    obtain ⟨hL,ht,hlog,hlarge⟩ := hg
    intro ch
    have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by have := s.xlarge; omega)
    have hX : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by have := s.xlarge; omega)
    have hl0 : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg hX
    have hcomp : Real.log (X:ℝ) ≤ logScale X := by
      unfold logScale
      have hh := Real.log_le_log hx (show (X:ℝ) ≤ 6*(X:ℝ) by linarith)
      linarith
    have hs' : bad singularSeries A ch X ⊆ Icc X (2*X) := by
      intro n hn
      unfold bad at hn
      have hm := mem_Ioc.mp (mem_filter.mp hn).1
      exact mem_Icc.mpr ⟨hm.1.le,hm.2⟩
    have hbound := exclude_large_set (bad singularSeries A ch X) X a B k J b s G Q C ((logScale X)^β)
      hG hQ hC hb' hstruct hs' (hs ch).1 (hs ch).2 ht hlog hlarge
    have hr := Real.rpow_le_rpow hl0 hcomp hβ.le
    exact hbound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hr)) (Real.sqrt_nonneg _))
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp hres
  refine ⟨2,by norm_num,X₀,?_⟩
  intro X hX
  have h1 := hX₀ X hX Channel.prime
  have h2 := hX₀ X hX Channel.semi
  have hu : ((badBoth singularSeries A X).card:ℝ) ≤
      ((bad singularSeries A Channel.prime X).card:ℝ)+((bad singularSeries A Channel.semi X).card:ℝ) := by
    exact_mod_cast badBoth_card_le singularSeries A X
  linarith only [h1,h2,hu]

end Horizon.Quantitative
