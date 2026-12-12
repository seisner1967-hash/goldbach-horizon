/- SPDX-License-Identifier: Apache-2.0
T264-C2e: finite sharp windows, with the modulus retained in the edge budget.
Candidate, not compiled in the delivery environment. -/
import HorizonUniformDerivatives
import HorizonCenteredCharacters

open Finset Complex MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Horizon.SharpWindow
open Horizon.SmoothWindow Horizon.UniformDerivatives Horizon.CenteredCharacters
open Horizon.ProgressionSmooth Horizon.Ramanujan Horizon.UniformSpectrum
local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- Quotient counting, with a real length budget. -/
theorem interval_class_card_real_le (S : Finset ℕ) (d b l u H : ℕ)
    (hd : 0 < d) (hlen : u ≤ l + H)
    (hS : ∀ n ∈ S, l ≤ n ∧ n ≤ u ∧ n % d = b) :
    (S.card : ℝ) ≤ (H : ℝ) / (d : ℝ) + 2 := by
  by_cases hnil : S.card = 0
  · rw [hnil, Nat.cast_zero]
    positivity
  have h := interval_class_card_le S d b l u hd hS
  have h' : S.card + l / d ≤ u / d + 1 := by omega
  have h1 : u % d + d * (u / d) = u := Nat.mod_add_div u d
  have h2 : l % d + d * (l / d) = l := Nat.mod_add_div l d
  have h3 := Nat.mod_lt l hd
  have h4 : d * (S.card + l / d) ≤ d * (u / d + 1) := Nat.mul_le_mul_left d h'
  have hh : d * S.card ≤ H + 2*d := by
    simp only [Nat.mul_add, Nat.mul_one] at h4
    omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hhR : (d : ℝ)*(S.card : ℝ) ≤ (H : ℝ)+2*(d : ℝ) := by exact_mod_cast hh
  have he : (S.card : ℝ) ≤ ((H : ℝ)+2*(d : ℝ))/(d : ℝ) :=
    (le_div_iff₀ hdR).2 (by linarith [hhR])
  have hEq : ((H : ℝ)+2*(d : ℝ))/(d : ℝ) = (H : ℝ)/(d : ℝ)+2 := by
    field_simp [hdR.ne'] <;> ring
  exact he.trans_eq hEq

/-- A scaled version of the certified perturbation estimate, allowing log weights. -/
theorem weightedClass_boundary_scaled (S B : Finset ℕ) (d b : ℕ)
    (v w : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ n ∈ S, |v n - w n| ≤ if n ∈ B then K else 0) :
    |weightedClass S d b v - weightedClass S d b w| ≤
      K * ((B.filter (fun n => n % d = b)).card : ℝ) := by
  unfold weightedClass
  rw [← sum_sub_distrib, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑ n ∈ S.filter (fun n => n % d = b), ‖v n - w n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ S.filter (fun n => n % d = b), (if n ∈ B then K else 0) := by
      apply sum_le_sum
      intro n hn
      rw [Real.norm_eq_abs]
      exact h n (mem_filter.mp hn).1
    _ = ∑ n ∈ (S.filter (fun n => n % d = b)).filter (fun n => n ∈ B), K := by
      rw [← sum_filter]
    _ ≤ ∑ _n ∈ B.filter (fun n => n % d = b), K := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact mem_filter.mpr ⟨(mem_filter.mp hn).2, (mem_filter.mp (mem_filter.mp hn).1).2⟩
      · intro n hn hnot
        exact hK
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- The reduced total is exactly the sum of the reduced class weights. -/
theorem reducedWeight_group (S : Finset ℕ) (d : ℕ) (hd : 0 < d) (w : ℕ → ℝ) :
    reducedWeight S d w = ∑ b ∈ reducedNumerators d, weightedClass S d b w := by
  let A := S.filter (fun n => n.Coprime d)
  have hm : ∀ r ∈ A, r % d ∈ reducedNumerators d := by
    intro r hr
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
    have hc := (mem_filter.mp hr).2.symm
    have he : d.Coprime (r % d + d * (r / d)) := by rw [Nat.mod_add_div]; exact hc
    exact (Nat.coprime_add_mul_left_right d (r % d) (r / d)).1 he
  unfold reducedWeight
  change (∑ n ∈ A, w n) = _
  rw [← Finset.sum_fiberwise_of_maps_to hm w]
  apply sum_congr rfl
  intro b hb
  unfold weightedClass
  have hb' := (mem_filter.mp hb).2
  have he : A.filter (fun r => r % d = b) = S.filter (fun r => r % d = b) := by
    ext r
    simp only [A, mem_filter]
    constructor
    · rintro ⟨⟨hr, _⟩, he⟩
      exact ⟨hr, he⟩
    · rintro ⟨hr, he⟩
      have hc : d.Coprime r := by
        rw [← Nat.mod_add_div r d, he]
        exact (Nat.coprime_add_mul_left_right d b (r / d)).2 hb'
      exact ⟨⟨hr,hc.symm⟩,he⟩
  rw [he]

/-- Transfer a centered estimate while retaining the per-class boundary budget. -/
theorem centered_weight_transfer (S : Finset ℕ) (d b : ℕ) (hd : 0 < d)
    (hb : b ∈ reducedNumerators d) (v w : ℕ → ℝ) (A B : ℝ) (hB : 0 ≤ B)
    (he : ∀ c ∈ reducedNumerators d, |weightedClass S d c v - weightedClass S d c w| ≤ B)
    (hw : |weightedClass S d b w - reducedWeight S d w / (d.totient : ℝ)| ≤ A) :
    |weightedClass S d b v - reducedWeight S d v / (d.totient : ℝ)| ≤ A + 2*B := by
  rw [reducedWeight_group S d hd w, ← reducedNumerators_card d] at hw
  rw [reducedWeight_group S d hd v, ← reducedNumerators_card d]
  exact centered_perturbation (reducedNumerators d) b (weightedClass S d · v)
    (weightedClass S d · w) A B hb hB he hw

/-- Integer width of a real smooth transition, including a left edge at zero. -/
def edgeSet (l u H : ℕ) : Finset ℕ := Icc (l-H) l ∪ Icc u (u+H)

theorem edge_class_card_le (d b l u H : ℕ) (hd : 0 < d) :
    (((edgeSet l u H).filter (fun n => n % d = b)).card : ℝ) ≤
      2*((H : ℝ)/(d : ℝ)+2) := by
  let A := (Icc (l-H) l).filter (fun n => n % d = b)
  let B := (Icc u (u+H)).filter (fun n => n % d = b)
  have he : (edgeSet l u H).filter (fun n => n % d = b) = A ∪ B := by
    ext n
    simp only [edgeSet,A,B,mem_filter,mem_union]
    tauto
  have ha := interval_class_card_real_le A d b (l-H) l H hd (by omega)
    (by intro n hn; exact ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,
      (mem_Icc.mp (mem_filter.mp hn).1).2,(mem_filter.mp hn).2⟩)
  have hb := interval_class_card_real_le B d b u (u+H) H hd le_rfl
    (by intro n hn; exact ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,
      (mem_Icc.mp (mem_filter.mp hn).1).2,(mem_filter.mp hn).2⟩)
  rw [he]
  have hc : ((A ∪ B).card : ℝ) ≤ (A.card : ℝ)+(B.card : ℝ) := by
    exact_mod_cast card_union_le A B
  linarith

/-- The two weights, on the same finite universe. -/
def sharpMangoldt (l u : ℕ) (n : ℕ) : ℝ := if l ≤ n ∧ n ≤ u then Λ n else 0

def smoothMangoldt (Y l u H : ℕ) (n : ℕ) : ℝ :=
  Λ n * window ((l : ℝ)/(Y : ℝ)) ((u : ℝ)/(Y : ℝ)) ((H : ℝ)/(Y : ℝ)) ((n : ℝ)/(Y : ℝ))

theorem smoothMangoldt_zero (Y l u H n : ℕ) (hY : 0 < Y) (hH : 0 < H)
    (hn : u+H ≤ n) : smoothMangoldt Y l u H n = 0 := by
  have hYr : 0 < (Y : ℝ) := by exact_mod_cast hY
  have hHr : 0 < (H : ℝ) := by exact_mod_cast hH
  have hnR : (u : ℝ)+(H : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold smoothMangoldt
  rw [window_zero _ _ _ _ (div_pos hHr hYr) (Or.inr (by rw [← add_div]; exact div_le_div_of_nonneg_right hnR hYr.le)), mul_zero]

/-- Boundary error for von Mangoldt, with no distribution assumption. -/
theorem sharp_smooth_point (Y l u H n : ℕ) (hY : 1 ≤ Y) (hH : 0 < H)
    (hu : u ≤ Y) (hH' : H ≤ Y) (hlu : l ≤ u) (hn : n ≤ 2*Y) :
    |sharpMangoldt l u n - smoothMangoldt Y l u H n| ≤
      if n ∈ edgeSet l u H then Real.log ((2*Y : ℕ) : ℝ) else 0 := by
  have hy : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hh : 0 < (H : ℝ)/(Y : ℝ) := div_pos (by exact_mod_cast hH) hy
  let w := window ((l : ℝ)/(Y : ℝ)) ((u : ℝ)/(Y : ℝ)) ((H : ℝ)/(Y : ℝ)) ((n : ℝ)/(Y : ℝ))
  have hw : 0 ≤ w ∧ w ≤ 1 := window_bounds _ _ _ _
  have hL : 0 ≤ Real.log ((2*Y : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*Y by omega))
  have hvm : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  have hvm' : Λ n ≤ Real.log ((2*Y : ℕ) : ℝ) := by
    by_cases hn0 : n = 0
    · simpa [hn0] using hL
    · exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) (by exact_mod_cast hn))
  by_cases hi : l ≤ n ∧ n ≤ u
  · have hw1 : w = 1 := window_plateau _ _ _ _ hh
      (div_le_div_of_nonneg_right (by exact_mod_cast hi.1) hy.le)
      (div_le_div_of_nonneg_right (by exact_mod_cast hi.2) hy.le)
    change |sharpMangoldt l u n - Λ n*w| ≤ _
    rw [sharpMangoldt,if_pos hi,hw1,mul_one,sub_self,abs_zero]
    split <;> positivity
  · have hs : sharpMangoldt l u n = 0 := by simp [sharpMangoldt,hi]
    change |sharpMangoldt l u n - Λ n*w| ≤ _
    rw [hs,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg hvm hw.1)]
    by_cases he : n ∈ edgeSet l u H
    · rw [if_pos he]
      exact (mul_le_of_le_one_right hvm hw.2).trans hvm'
    · rw [if_neg he]
      have hside : n+H ≤ l ∨ u+H ≤ n := by
        simp only [edgeSet,mem_union,mem_Icc] at he
        omega
      have hz : w = 0 := by
        apply window_zero _ _ _ _ hh
        rcases hside with h|h
        · left
          rw [← sub_div]
          apply div_le_div_of_nonneg_right _ hy.le
          have hr : (n : ℝ)+(H : ℝ) ≤ (l : ℝ) := by exact_mod_cast h
          linarith
        · right
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by exact_mod_cast h) hy.le
      rw [hz,mul_zero]

/-- Exact conversion from the infinite smoothed twist to a finite one. -/
theorem smooth_finiteTwist (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
    (Y l u H : ℕ) (hY : 0 < Y) (hH : 0 < H) (hu : u ≤ Y) (hH' : H ≤ Y) :
    finiteTwist (range (2*Y+1)) (smoothMangoldt Y l u H) chi =
      ∑' n : ℕ, chi (n : ZMod q)*(Λ n : ℂ)*
        (window ((l : ℝ)/(Y : ℝ)) ((u : ℝ)/(Y : ℝ)) ((H : ℝ)/(Y : ℝ)) ((n : ℝ)/(Y : ℝ)) : ℂ) := by
  symm
  rw [tsum_eq_sum (s := range (2*Y+1)) (fun n hn => ?_)]
  · unfold finiteTwist smoothMangoldt
    apply sum_congr rfl
    intro n hn
    push_cast
    ring
  · have h : u+H ≤ n := by simp only [mem_range,not_lt] at hn; omega
    have hz := smoothMangoldt_zero Y l u H n hY hH h
    unfold smoothMangoldt at hz
    have hzC : ((Λ n * window ((l : ℝ)/(Y : ℝ)) ((u : ℝ)/(Y : ℝ)) ((H : ℝ)/(Y : ℝ)) ((n : ℝ)/(Y : ℝ)) : ℝ) : ℂ) = 0 := by rw [hz]; simp
    rw [Complex.ofReal_mul] at hzC
    rw [mul_assoc,hzC,mul_zero]

/-- The finite sharp class discrepancy under PrimitiveGRH. All constants precede the interval. -/
theorem sharp_mangoldt_centered (hGRH : PrimitiveGRH) :
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ ∀ (d : ℕ) [NeZero d] (b Y l u H : ℕ),
      b ∈ reducedNumerators d → 1 ≤ Y → l ≤ u → u ≤ Y → 0 < H → H ≤ Y →
      |weightedClass (range (2*Y+1)) d b (sharpMangoldt l u) -
       reducedWeight (range (2*Y+1)) d (sharpMangoldt l u)/(d.totient : ℝ)| ≤
      16*(GoldbachDensity.badMass d (Y : ℝ)+C*Real.sqrt (Y : ℝ)*(Real.log ((d : ℝ)*(2+(Y : ℝ)))+2))*U*((H : ℝ)/(Y : ℝ))⁻¹ *
        (∫ t : ℝ, decayKernel t) + 4*Real.log ((2*Y : ℕ) : ℝ)*((H : ℝ)/(d : ℝ)+2) := by
  obtain ⟨C,U,hC,hU,hs⟩ := smooth_character_window_uniform hGRH
  refine ⟨C,U,hC,hU,?_⟩
  intro d _ b Y l u H hb hY hlu hu hH hH'
  let S := range (2*Y+1)
  let V := sharpMangoldt l u
  let W := smoothMangoldt Y l u H
  let A := 16*(GoldbachDensity.badMass d (Y : ℝ)+C*Real.sqrt (Y : ℝ)*(Real.log ((d : ℝ)*(2+(Y : ℝ)))+2))*U*((H : ℝ)/(Y : ℝ))⁻¹ * (∫ t : ℝ, decayKernel t)
  let L := Real.log ((2*Y : ℕ) : ℝ)
  let B := 2*L*((H : ℝ)/(d : ℝ)+2)
  have hy : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hd := NeZero.pos d
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*Y by omega))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb' : b < d := mem_range.mp (mem_filter.mp hb).1
  have hbc : b.Coprime d := (mem_filter.mp hb).2.symm
  have hA : 0 ≤ A := by
    dsimp [A]
    have hbad : 0 ≤ GoldbachDensity.badMass d (Y : ℝ) := by
      unfold GoldbachDensity.badMass
      apply tsum_nonneg
      intro n
      split
      · exact le_rfl
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_nonneg _)
    have hlog : 0 ≤ Real.log ((d : ℝ)*(2+(Y : ℝ))) := Real.log_nonneg (by
      have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hyR : (1 : ℝ) ≤ Y := by exact_mod_cast hY
      nlinarith)
    have hI : 0 ≤ ∫ t : ℝ, decayKernel t := integral_nonneg (by intro t; unfold decayKernel; positivity)
    positivity
  have htw : ∀ chi : DirichletCharacter ℂ d, chi ≠ 1 → ‖finiteTwist S W chi‖ ≤ A := by
    intro chi hc
    change ‖finiteTwist (range (2*Y+1)) (smoothMangoldt Y l u H) chi‖ ≤ A
    rw [smooth_finiteTwist d chi Y l u H (by omega) hH hu hH']
    exact hs d chi hc (Y : ℝ) ((l : ℝ)/(Y : ℝ)) ((u : ℝ)/(Y : ℝ)) ((H : ℝ)/(Y : ℝ))
      (by exact_mod_cast hY) (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hlu) hy.le)
      ((div_le_iff₀ hy).2 (by simpa using (show (u : ℝ) ≤ Y by exact_mod_cast hu)))
      (by positivity) ((div_le_iff₀ hy).2 (by simpa using (show (H : ℝ) ≤ Y by exact_mod_cast hH')))
  have hw := centered_weighted_class_le d b hbc S W A hA htw
  rw [Nat.mod_eq_of_lt hb'] at hw
  have he : ∀ c ∈ reducedNumerators d, |weightedClass S d c V-weightedClass S d c W| ≤ B := by
    intro c hc
    have hpoint : ∀ n ∈ S, |V n-W n| ≤ if n ∈ edgeSet l u H then L else 0 := by
      intro n hn
      exact sharp_smooth_point Y l u H n hY hH hu hH' hlu (by have := mem_range.mp hn; omega)
    apply (weightedClass_boundary_scaled S (edgeSet l u H) d c V W L hL hpoint).trans
    dsimp [B]
    have hh := mul_le_mul_of_nonneg_left (edge_class_card_le d c l u H hd) hL
    nlinarith
  have h := centered_weight_transfer S d b hd hb V W A B hB he hw
  change _ ≤ A + 4*L*((H : ℝ)/(d : ℝ)+2)
  exact h.trans_eq (by dsimp [B]; ring)

end Horizon.SharpWindow
