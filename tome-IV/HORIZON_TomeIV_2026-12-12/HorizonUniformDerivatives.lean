/- SPDX-License-Identifier: Apache-2.0
T264-C2d: uniform derivative budgets for the fixed smooth transition.
Candidate proofs; not locally compiled. -/
import HorizonTransitionBudget
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

open Complex MeasureTheory Set ArithmeticFunction
open scoped ContDiff BigOperators Classical
noncomputable section
namespace Horizon.UniformDerivatives
open Horizon.SmoothWindow Horizon.MixedDecay Horizon.TransitionBudget
open Horizon.CharacterEnvelope Horizon.UniformSpectrum

/-- All positive derivatives vanish off the transition interval. -/
theorem transition_deriv_zero (k : ℕ) (hk : k ≠ 0) (u : ℝ)
    (hu : u < 0 ∨ 1 < u) :
    iteratedDeriv k (Real.smoothTransition : ℝ → ℝ) u = 0 := by
  rcases hu with hu | hu
  · have he : Set.EqOn (Real.smoothTransition : ℝ → ℝ) (fun _ => (0 : ℝ)) (Iio 0) := by
      intro x hx
      exact Real.smoothTransition.zero_of_nonpos (mem_Iio.mp hx).le
    have hh := (he.iteratedDeriv_of_isOpen isOpen_Iio k) hu
    simpa [iteratedDeriv_const, hk] using hh
  · have he : Set.EqOn (Real.smoothTransition : ℝ → ℝ) (fun _ => (1 : ℝ)) (Ioi 1) := by
      intro x hx
      exact Real.smoothTransition.one_of_one_le (mem_Ioi.mp hx).le
    have hh := (he.iteratedDeriv_of_isOpen isOpen_Ioi k) hu
    simpa [iteratedDeriv_const, hk] using hh

theorem transition_deriv_bound (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℝ, ‖iteratedDeriv k (Real.smoothTransition : ℝ → ℝ) u‖ ≤ C := by
  by_cases hk : k = 0
  · subst k
    refine ⟨1, le_rfl, fun u => ?_⟩
    rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg u)]
    exact Real.smoothTransition.le_one u
  · have hs : ContDiff ℝ ∞ (Real.smoothTransition : ℝ → ℝ) := Real.smoothTransition.contDiff
    have hc := ContDiff.continuous_iteratedDeriv k hs (by simp)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max 1 C, le_max_left _ _, fun u => ?_⟩
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · exact (hC u hu).trans (le_max_right _ _)
    · have hz : u < 0 ∨ 1 < u := by
        simp only [mem_Icc, not_and_or, not_le] at hu
        exact hu
      rw [transition_deriv_zero k hk u hz, norm_zero]
      exact (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)

theorem transition_bound_three : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (k : ℕ), k ≤ 3 → ∀ u : ℝ,
      ‖iteratedDeriv k (Real.smoothTransition : ℝ → ℝ) u‖ ≤ C := by
  choose c hc hb using transition_deriv_bound
  let C := 1 + ∑ j ∈ Finset.range 4, c j
  have hnn : ∀ j, 0 ≤ c j := fun j => zero_le_one.trans (hc j)
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    have hsum : 0 ≤ ∑ j ∈ Finset.range 4, c j := Finset.sum_nonneg (fun j _ => hnn j)
    linarith
  · intro k hk u
    have hmem : k ∈ Finset.range 4 := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := c) (fun j _ => hnn j) hmem
    exact (hb k u).trans (show c k ≤ C by dsimp [C]; linarith)

/-- Affine composition in one dimension, with the slope separated. -/
theorem affine_deriv (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (k : ℕ) (m c u : ℝ) :
    iteratedDeriv k (fun x => f (m * x + c)) u =
      m^k * iteratedDeriv k f (m * u + c) := by
  have hgi : ContDiff ℝ ∞ (fun x => f (x + c)) := hf.comp (by fun_prop)
  have hg : ContDiff ℝ k (fun x => f (x + c)) := hgi.of_le (by simp)
  rw [iteratedDeriv_comp_const_mul hg m, iteratedDeriv_comp_add_const]

theorem affine_transition_bound (C R m c u : ℝ) (k : ℕ) (hR : 0 ≤ R)
    (hC : 0 ≤ C) (hm : ‖m‖ ≤ R)
    (hs : ∀ v : ℝ, ‖iteratedDeriv k (Real.smoothTransition : ℝ → ℝ) v‖ ≤ C) :
    ‖iteratedDeriv k (fun x => Real.smoothTransition (m * x + c)) u‖ ≤ C * R^k := by
  rw [affine_deriv _ Real.smoothTransition.contDiff, norm_mul, norm_pow]
  calc
    _ ≤ R^k * C := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hm _) (hs _)
      (norm_nonneg _) (pow_nonneg hR _)
    _ = _ := mul_comm _ _

/-- A reusable, finite Leibniz bound (orders zero through three). -/
theorem product_deriv_bound (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (A B R u : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (k : ℕ) (hk : k ≤ 3)
    (h1 : ∀ j ≤ k, ‖iteratedDeriv j f u‖ ≤ A * R^j)
    (h2 : ∀ j ≤ k, ‖iteratedDeriv j g u‖ ≤ B * R^j) :
    ‖iteratedDeriv k (fun x => f x * g x) u‖ ≤ 8 * A * B * R^k := by
  have H := norm_iteratedFDeriv_mul_le hf hg u (n := k) (by simp)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at H
  have Hc : (∑ j ∈ Finset.range (k+1), (k.choose j : ℝ)) ≤ 8 := by
    interval_cases k <;> norm_num [Finset.sum_range_succ, Nat.choose]
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) *
        ‖iteratedDeriv j f u‖ * ‖iteratedDeriv (k-j) g u‖ := H
    _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * (A * B * R^k) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
      have hj' : j+(k-j) = k := by omega
      calc
        _ ≤ (k.choose j : ℝ) * (A * R^j) * (B * R^(k-j)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (h1 j hjk) (by positivity)
          · exact h2 (k-j) (Nat.sub_le _ _)
          · exact norm_nonneg _
          · positivity
        _ = _ := by
          have hp : R^j * R^(k-j) = R^k := by rw [← pow_add, hj']
          calc
            _ = (k.choose j : ℝ) * (A * B * (R^j * R^(k-j))) := by ring
            _ = _ := by rw [hp]
    _ = (∑ j ∈ Finset.range (k+1), (k.choose j : ℝ)) * (A * B * R^k) := by rw [Finset.sum_mul]
    _ ≤ 8 * (A * B * R^k) := mul_le_mul_of_nonneg_right Hc (by positivity)
    _ = _ := by ring

theorem ofReal_iteratedDeriv (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun x => (f x : ℂ)) u = ((iteratedDeriv k f u : ℝ) : ℂ) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have he : iteratedDeriv k (fun x => (f x : ℂ)) =
        fun x => ((iteratedDeriv k f x : ℝ) : ℂ) := by
      funext x
      exact ih x
    rw [iteratedDeriv_succ, iteratedDeriv_succ, he]
    exact ((hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top k)) u).hasDerivAt.ofReal_comp).deriv

/-- Uniform pointwise estimate, only needed on the compact support. -/
theorem multiplier_deriv_bound (C : ℝ) (hC : 1 ≤ C)
    (hc : ∀ k : ℕ, k ≤ 3 → ∀ u : ℝ,
      ‖iteratedDeriv k (Real.smoothTransition : ℝ → ℝ) u‖ ≤ C)
    (a b delta u : ℝ) (hd : 0 < delta) (hd1 : delta ≤ 1) (hu : u ≤ 2)
    (k : ℕ) (hk : k ≤ 3) :
    ‖iteratedDeriv k (windowMultiplier a b delta) u‖ ≤
      (64 * Real.exp 2 * C^2) / delta^k := by
  let R := delta⁻¹
  have hR : 1 ≤ R := by
    dsimp [R]; rw [← one_div]; exact (le_div_iff₀ hd).2 (by simpa using hd1)
  have hRn : 0 ≤ R := zero_le_one.trans hR
  have hCn : 0 ≤ C := zero_le_one.trans hC
  let f : ℝ → ℝ := fun x => Real.smoothTransition (R*x+(delta-a)/delta)
  let g : ℝ → ℝ := fun x => Real.smoothTransition ((-R)*x+(b+delta)/delta)
  have hf : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hg : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp (by fun_prop)
  have he : window a b delta = fun x => f x * g x := by
    funext x
    unfold window f g R
    rw [show delta⁻¹ * x + (delta-a)/delta = (x-a+delta)/delta by field_simp [hd.ne'] <;> ring,
      show (-delta⁻¹)*x+(b+delta)/delta = (b+delta-x)/delta by field_simp [hd.ne'] <;> ring]
  have h1 : ∀ j ≤ 3, ‖iteratedDeriv j f u‖ ≤ C * R^j := by
    intro j hj
    exact affine_transition_bound C R R _ u j hRn hCn (by rw [Real.norm_eq_abs, abs_of_nonneg hRn]) (hc j hj)
  have h2 : ∀ j ≤ 3, ‖iteratedDeriv j g u‖ ≤ C * R^j := by
    intro j hj
    exact affine_transition_bound C R (-R) _ u j hRn hCn (by rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg hRn]) (hc j hj)
  have hw : ∀ j ≤ 3, ‖iteratedDeriv j (window a b delta) u‖ ≤ (8*C*C)*R^j := by
    intro j hj
    rw [he]
    exact product_deriv_bound f g hf hg C C R u hCn hCn hRn j hj
      (fun i hi => h1 i (hi.trans hj)) (fun i hi => h2 i (hi.trans hj))
  have hex : ∀ j ≤ 3, ‖iteratedDeriv j Real.exp u‖ ≤ Real.exp 2 * R^j := by
    intro j hj
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
    calc
      _ ≤ Real.exp 2 := Real.exp_le_exp.mpr hu
      _ = Real.exp 2 * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ hR) (Real.exp_nonneg _)
  have hreal : ContDiff ℝ ∞ (fun x => Real.exp x * window a b delta x) :=
    Real.contDiff_exp.mul (window_smooth a b delta)
  unfold windowMultiplier
  rw [ofReal_iteratedDeriv _ hreal, Complex.norm_real]
  have H := product_deriv_bound Real.exp (window a b delta) Real.contDiff_exp
    (window_smooth a b delta) (Real.exp 2) (8*C*C) R u (Real.exp_nonneg _) (by positivity) hRn k hk
    (fun j hj => hex j (hj.trans hk)) (fun j hj => hw j (hj.trans hk))
  calc
    _ ≤ _ := H
    _ = _ := by dsimp [R]; rw [inv_pow, div_eq_mul_inv]; ring

/-- All derivatives on the open plateau equal those of exp. -/
theorem multiplier_plateau_deriv (a b delta u : ℝ) (hd : 0 < delta)
    (ha : a < u) (hb : u < b) (k : ℕ) :
    ‖iteratedDeriv k (windowMultiplier a b delta) u‖ = Real.exp u := by
  have he : Set.EqOn (windowMultiplier a b delta) (fun x : ℝ => (Real.exp x : ℂ)) (Ioo a b) := by
    intro x hx
    simp [windowMultiplier, window_plateau a b delta x hd hx.1.le hx.2.le]
  rw [(he.iteratedDeriv_of_isOpen isOpen_Ioo k) (show u ∈ Ioo a b from ⟨ha,hb⟩),
    ofReal_iteratedDeriv _ Real.contDiff_exp, Complex.norm_real, iteratedDeriv_eq_iterate,
    Real.iter_deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]

/-- The band integration lemma now has a fully explicit pointwise majorant. -/
theorem multiplier_deriv_l1 (C : ℝ) (hC : 1 ≤ C)
    (hc : ∀ k : ℕ, k ≤ 3 → ∀ u : ℝ,
      ‖iteratedDeriv k (Real.smoothTransition : ℝ → ℝ) u‖ ≤ C)
    (a b delta : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hd : 0 < delta) (hd1 : delta ≤ 1) (k : ℕ) (hk : k ≤ 3) :
    (∫ u : ℝ, ‖iteratedDeriv k (windowMultiplier a b delta) u‖) ≤
      (b-a)*Real.exp 2 + 2*delta*((64*Real.exp 2*C^2)/delta^k) := by
  let P := Real.exp 2
  let Q := 64*Real.exp 2*C^2
  have hP : 0 ≤ P := Real.exp_nonneg _
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  apply derivative_band_l1 _ (windowMultiplier_compact a b delta hd)
    (windowMultiplier_smooth a b delta) k a b delta P Q hab hd hP hQ
  intro u
  have hn (s : Set ℝ) (c : ℝ) (hc : 0 ≤ c) : 0 ≤ s.indicator (fun _ => c) u := by
    by_cases h : u ∈ s <;> simp [Set.indicator, h, hc]
  by_cases hleft : u ∈ Icc (a-delta) a
  · rw [Set.indicator_of_mem hleft]
    have h := multiplier_deriv_bound C hC hc a b delta u hd hd1 (by have := hleft.2; linarith) k hk
    change ‖iteratedDeriv k (windowMultiplier a b delta) u‖ ≤ Q/delta^k at h
    linarith [hn (Icc a b) P hP, hn (Icc b (b+delta)) (Q/delta^k) (by positivity)]
  by_cases hright : u ∈ Icc b (b+delta)
  · rw [Set.indicator_of_mem hright]
    have h := multiplier_deriv_bound C hC hc a b delta u hd hd1 (by have := hright.2; linarith) k hk
    change ‖iteratedDeriv k (windowMultiplier a b delta) u‖ ≤ Q/delta^k at h
    linarith [hn (Icc a b) P hP, hn (Icc (a-delta) a) (Q/delta^k) (by positivity)]
  by_cases hmid : u ∈ Icc a b
  · have hua : a < u := by
      by_contra hn; exact hleft ⟨by linarith [hmid.1], le_of_not_gt hn⟩
    have hub : u < b := by
      by_contra hn; exact hright ⟨le_of_not_gt hn, by linarith [hmid.2]⟩
    rw [multiplier_plateau_deriv a b delta u hd hua hub k, Set.indicator_of_mem hmid,
      Set.indicator_of_notMem hleft, Set.indicator_of_notMem hright, add_zero, add_zero]
    exact Real.exp_le_exp.mpr (by linarith [hmid.2])
  have hout : u < a-delta ∨ b+delta < u := by
    simp only [mem_Icc, not_and_or, not_le] at hleft hright hmid
    rcases hmid with h|h
    · exact Or.inl (by rcases hleft with hh|hh <;> linarith)
    · exact Or.inr (by rcases hright with hh|hh <;> linarith)
  rw [multiplier_deriv_outside a b delta u hd hout k, norm_zero,
    Set.indicator_of_notMem hmid, Set.indicator_of_notMem hleft, Set.indicator_of_notMem hright]
  simp

/-- Uniform budgets, with both constants quantified before all window parameters. -/
theorem uniform_window_budgets : ∃ U : ℝ, 0 < U ∧
    ∀ a b delta : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → 0 < delta → delta ≤ 1 →
      derivBudget (windowMultiplier a b delta) 1 ≤ U ∧
      derivBudget (windowMultiplier a b delta) 3 ≤ U*(delta⁻¹)^2 := by
  obtain ⟨C,hC,hc⟩ := transition_bound_three
  let P := Real.exp 2
  let Q := 64*Real.exp 2*C^2
  let U := 2*(P+2*Q)
  have hP : 0 < P := Real.exp_pos _
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨U, by dsimp [U]; linarith, ?_⟩
  intro a b delta ha hab hb hd hd1
  let g := windowMultiplier a b delta
  have h0 := multiplier_deriv_l1 C hC hc a b delta ha hab hb hd hd1 0 (by norm_num)
  have h1 := multiplier_deriv_l1 C hC hc a b delta ha hab hb hd hd1 1 (by norm_num)
  have h3 := multiplier_deriv_l1 C hC hc a b delta ha hab hb hd hd1 3 (by norm_num)
  change (∫ u : ℝ, ‖iteratedDeriv 0 g u‖) ≤ (b-a)*P+2*delta*(Q/delta^0) at h0
  change (∫ u : ℝ, ‖iteratedDeriv 1 g u‖) ≤ (b-a)*P+2*delta*(Q/delta^1) at h1
  change (∫ u : ℝ, ‖iteratedDeriv 3 g u‖) ≤ (b-a)*P+2*delta*(Q/delta^3) at h3
  have hbulk : (b-a)*P ≤ P := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show b-a ≤ 1 by linarith) hP.le
  have hzero : (∫ u : ℝ, ‖g u‖) ≤ P+2*Q := by
    simp only [iteratedDeriv_zero, pow_zero, div_one] at h0
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1) hQ]
  have hone : (∫ u : ℝ, ‖iteratedDeriv 1 g u‖) ≤ P+2*Q := by
    rw [pow_one, show 2*delta*(Q/delta) = 2*Q by field_simp [hd.ne'] <;> ring] at h1
    linarith
  have hscale : 1 ≤ (delta⁻¹)^2 := by
    have h : 1 ≤ delta⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hd).2 (by simpa using hd1)
    exact one_le_pow₀ h
  have hthree : (∫ u : ℝ, ‖iteratedDeriv 3 g u‖) ≤ (P+2*Q)*(delta⁻¹)^2 := by
    rw [show 2*delta*(Q/delta^3) = 2*Q*(delta⁻¹)^2 by field_simp [hd.ne'] <;> ring] at h3
    nlinarith [mul_nonneg hP.le (sub_nonneg.mpr hscale)]
  have hpi : (1 : ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hcoeff (k : ℕ) : ((2*Real.pi)^k)⁻¹ ≤ 1 := by
    have hp : (1 : ℝ) ≤ (2*Real.pi)^k := one_le_pow₀ hpi
    rw [← one_div]
    exact (div_le_iff₀ (by positivity : 0 < (2*Real.pi)^k)).2 (by simpa using hp)
  have hbnd (k : ℕ) : derivBudget g k ≤ (∫ u : ℝ, ‖g u‖) + ∫ u : ℝ, ‖iteratedDeriv k g u‖ := by
    unfold derivBudget
    apply add_le_add le_rfl
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hcoeff k)
      (integral_nonneg (fun u => norm_nonneg (iteratedDeriv k g u)))
  constructor
  · change derivBudget g 1 ≤ U
    have h := hbnd 1
    dsimp [U]
    linarith
  · change derivBudget g 3 ≤ U*(delta⁻¹)^2
    have h := hbnd 3
    have h0s : (∫ u : ℝ, ‖g u‖) ≤ (P+2*Q)*(delta⁻¹)^2 := by
      exact hzero.trans (by nlinarith [mul_nonneg (show 0 ≤ P+2*Q by linarith) (sub_nonneg.mpr hscale)])
    dsimp [U]
    linarith

/-- The two derivative budget hypotheses have been removed. Constants precede q, Y and all windows. -/
theorem smooth_character_window_uniform (hGRH : PrimitiveGRH) :
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ ∀ (q : ℕ) [NeZero q]
      (chi : DirichletCharacter ℂ q), chi ≠ 1 →
      ∀ (Y a b delta : ℝ), 1 ≤ Y → 0 ≤ a → a ≤ b → b ≤ 1 → 0 < delta → delta ≤ 1 →
      ‖∑' n : ℕ, chi (n : ZMod q)*(vonMangoldt n : ℂ)*
        (window a b delta ((n : ℝ)/Y) : ℂ)‖ ≤
      16*(GoldbachDensity.badMass q Y+C*Real.sqrt Y*(Real.log ((q : ℝ)*(2+Y))+2))*U*delta⁻¹ *
        ∫ t : ℝ, decayKernel t := by
  obtain ⟨C,hC,h⟩ := smooth_character_window_mixed hGRH
  obtain ⟨U,hU,hu⟩ := uniform_window_budgets
  refine ⟨C,U,hC,hU,?_⟩
  intro q _ chi hchi Y a b delta hY ha hab hb hd hd1
  obtain ⟨h1,h3⟩ := hu a b delta ha hab hb hd hd1
  have hR : 1 ≤ delta⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hd).2 (by simpa using hd1)
  exact h q chi hchi Y a b delta U delta⁻¹ hY hd hU.le hR h1 h3

end Horizon.UniformDerivatives
