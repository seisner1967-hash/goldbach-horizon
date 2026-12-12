/- SPDX-License-Identifier: Apache-2.0
T265-B2b. Sanders, Analysis & PDE 5 (2012), 627–655, Theorem 11.3,
p. 649. Specialization to Z, where every finite subgroup is trivial.
The external theorem is an explicit Prop; the direction extraction is proved.
-/
import HorizonPublishedBSG
import HorizonPracharIntegral
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
namespace Horizon.PublishedStructure
open Horizon.StructureInput Horizon.PracharBridge Horizon.UniformSpectrum Horizon.TwoChannels

abbrev Box {d : ℕ} (r : Fin d → ℕ) := (i : Fin d) → Fin (2*r i+1)

def gapValue {d : ℕ} (r : Fin d → ℕ) (v : Fin d → ℤ) (x : Box r) : ℤ :=
  ∑ i, v i*(((x i).val:ℤ)-(r i:ℤ))

def symmetricGAP {d : ℕ} (r : Fin d → ℕ) (v : Fin d → ℤ) : Finset ℤ :=
  univ.image (gapValue r v)

/-- Sanders 11.3, for two finite nonempty subsets of Z. Zero-radius
coordinates are allowed. Nonzero steps on positive-radius axes are
deduced from properness below.
The two absolute big-O constants are enlarged to a common positive C. -/
def SandersProperGAP : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (A S : Finset ℤ) (K : ℕ),
    A.Nonempty → S.Nonempty → 2 ≤ K →
    (A+S).card ≤ K*min A.card S.card →
    ∃ (d : ℕ) (r : Fin d → ℕ) (v : Fin d → ℤ),
      Function.Injective (gapValue r v) ∧
      symmetricGAP r v ⊆ (A-A)+(S-S) ∧
      (d:ℝ) ≤ C*(Real.log (2*(K:ℝ)))^4 ∧
      Real.exp (-C*(Real.log (2*(K:ℝ)))^4*
        Real.log (2*Real.log (2*(K:ℝ))))*((A+S).card:ℝ)
          ≤ ((symmetricGAP r v).card:ℝ)

theorem gap_zero {d : ℕ} (r : Fin d → ℕ) (v : Fin d → ℤ) :
    0 ∈ symmetricGAP r v := by
  let x : Box r := fun i => ⟨r i,by omega⟩
  apply mem_image.mpr
  refine ⟨x,mem_univ _,?_⟩
  unfold gapValue
  apply sum_eq_zero
  intro i hi
  simp [x]

theorem gap_card_le {d : ℕ} (r : Fin d → ℕ) (v : Fin d → ℤ)
    (M : ℕ) (hr : ∀ i, r i < M) :
    (symmetricGAP r v).card ≤ (2*M)^d := by
  have h : (symmetricGAP r v).card ≤ ∏ i : Fin d, (2*r i+1) := by
    unfold symmetricGAP
    calc
      _ ≤ (univ : Finset (Box r)).card := card_image_le
      _ = _ := by simp [Box,Fintype.card_pi]
  refine h.trans ?_
  calc
    _ ≤ ∏ _i : Fin d, (2*M) := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => by
      have hi := hr i
      omega)
    _ = _ := by simp

/-- The two signs of a coordinate are available in a symmetric box. -/
theorem gap_axis {d : ℕ} (r : Fin d → ℕ) (v : Fin d → ℤ)
    (i : Fin d) (j : ℕ) (hj : j ≤ r i) :
    v i*(j:ℤ) ∈ symmetricGAP r v ∧ -(v i*(j:ℤ)) ∈ symmetricGAP r v := by
  let xp : Box r := fun k => ⟨if k=i then r k+j else r k,by
    split_ifs with hk
    · subst k; omega
    · omega⟩
  let xm : Box r := fun k => ⟨if k=i then r k-j else r k,by
    split_ifs <;> omega⟩
  constructor
  · apply mem_image.mpr
    refine ⟨xp,mem_univ _,?_⟩
    unfold gapValue
    rw [Finset.sum_eq_single i]
    · simp only [xp,if_pos rfl]
      change v i * (((r i+j:ℕ):ℤ)-(r i:ℤ)) = v i*(j:ℤ)
      push_cast
      ring
    · intro k hk hki
      simp [xp,hki]
    · simp
  · apply mem_image.mpr
    refine ⟨xm,mem_univ _,?_⟩
    unfold gapValue
    rw [Finset.sum_eq_single i]
    · simp only [xm,if_pos rfl]
      change v i * (((r i-j:ℕ):ℤ)-(r i:ℤ)) = -(v i*(j:ℤ))
      rw [Nat.cast_sub hj]
      ring
    · intro k hk hki
      simp [xm,hki]
    · simp

theorem proper_step_nonzero {d : ℕ} (r : Fin d → ℕ) (v : Fin d → ℤ)
    (hinj : Function.Injective (gapValue r v)) (i : Fin d) (hi : 0 < r i) :
    v i ≠ 0 := by
  intro hz
  let x : Box r := fun k => ⟨r k,by omega⟩
  let y : Box r := fun k => ⟨if k=i then r k+1 else r k,by
    split_ifs with hk
    · subst k; omega
    · omega⟩
  have he : gapValue r v x = gapValue r v y := by
    unfold gapValue
    apply sum_congr rfl
    intro k hk
    by_cases hki : k=i
    · subst k
      rw [hz]
      simp
    · simp [x,y,hki]
  have hxy := congrArg (fun w : Box r => (w i).val) (hinj he)
  simp [x,y] at hxy <;> omega

theorem gap_long_direction {d : ℕ} (r : Fin d → ℕ) (v : Fin d → ℤ)
    (hv : ∀ i, 0 < r i → v i ≠ 0) :
    ∃ q M : ℕ, 0 < q ∧ 1 ≤ M ∧ direction q M ⊆ symmetricGAP r v ∧
      (symmetricGAP r v).card ≤ (2*M)^d := by
  by_cases hz : ∀ i, r i = 0
  · refine ⟨1,1,by decide,by decide,?_,gap_card_le r v 1 (fun i => by rw [hz i]; decide)⟩
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    have hj0 : j=0 := by have := mem_range.mp hj; omega
    simpa [hj0] using gap_zero r v
  · push_neg at hz
    obtain ⟨i0,hi0⟩ := hz
    obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (univ : Finset (Fin d)) r ⟨i0,mem_univ _⟩
    have hri : 0 < r i := by have := hmax i0 (mem_univ _); omega
    let q := (v i).natAbs
    have hq : 0 < q := Int.natAbs_pos.mpr (hv i hri)
    refine ⟨q,r i+1,hq,by omega,?_,gap_card_le r v (r i+1)
      (fun k => Nat.lt_succ_of_le (hmax k (mem_univ _)))⟩
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    have hj' : j ≤ r i := by have := mem_range.mp hj; omega
    have ha := gap_axis r v i j hj'
    by_cases hs : 0 ≤ v i
    · have he : (q:ℤ) = v i := Int.natAbs_of_nonneg hs
      rw [he]
      exact ha.1
    · have he : (q:ℤ) = -(v i) := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hs)
      rw [he,neg_mul]
      exact ha.2

theorem sanders_log_budget (C l m n p : ℝ) (d : ℕ)
    (hC : 0 < C) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 0 < n)
    (hp : 0 < p) (hd : (d:ℝ) ≤ C*l^4)
    (hlower : Real.exp (-C*l^4*Real.log (2*l))*n ≤ p)
    (hupper : p ≤ (2*m)^d) :
    Real.log n ≤ (2*C)*l^4*(Real.log m+Real.log (2*l)) := by
  have hl2 : 0 ≤ Real.log (2*l) := Real.log_nonneg (by linarith)
  have hm2 : 0 ≤ Real.log m := Real.log_nonneg hm
  have hlog2 : Real.log 2 ≤ Real.log (2*l) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlow := Real.log_le_log (mul_pos (Real.exp_pos _) hn) hlower
  rw [Real.log_mul (Real.exp_pos _).ne' hn.ne',Real.log_exp] at hlow
  have hu := Real.log_le_log hp hupper
  rw [Real.log_pow,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by linarith : m ≠ 0)] at hu
  have hprod : (d:ℝ)*(Real.log 2+Real.log m) ≤ C*l^4*(Real.log 2+Real.log m) :=
    mul_le_mul_of_nonneg_right hd (add_nonneg (Real.log_nonneg (by norm_num)) hm2)
  have hcoef : 0 ≤ C*l^4 := by positivity
  calc
    Real.log n ≤ C*l^4*Real.log (2*l)+(d:ℝ)*(Real.log 2+Real.log m) := by linarith
    _ ≤ C*l^4*Real.log (2*l)+C*l^4*(Real.log 2+Real.log m) := by linarith
    _ ≤ (2*C)*l^4*(Real.log m+Real.log (2*l)) := by
      have h1 := mul_le_mul_of_nonneg_left hlog2 hcoef
      have h2 := mul_nonneg hcoef hm2
      nlinarith only [h1,h2]

theorem sandersDirection_of_properGAP (h : SandersProperGAP) : SandersDirection := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨2*C,by positivity,?_⟩
  intro A K hA hK hdouble
  obtain ⟨d,r,v,hproper,hsub,hd,hsize⟩ :=
    h A A K hA hA hK (by simpa using hdouble)
  obtain ⟨q,M,hq,hM,hdir,hcard⟩ := gap_long_direction r v (proper_step_nonzero r v hproper)
  have hsub' : (A-A)+(A-A) = (2:ℕ) • A - (2:ℕ) • A := by
    simp only [two_nsmul]
    ext n
    simp only [mem_add,mem_sub]
    constructor
    · rintro ⟨x,⟨a,ha,b,hb,rfl⟩,y,⟨c,hc,e,he,rfl⟩,hn⟩
      exact ⟨a+c,⟨a,ha,c,hc,rfl⟩,b+e,⟨b,hb,e,he,rfl⟩,by linarith⟩
    · rintro ⟨x,⟨a,ha,c,hc,rfl⟩,y,⟨b,hb,e,he,rfl⟩,hn⟩
      exact ⟨a-b,⟨a,ha,b,hb,rfl⟩,c-e,⟨c,hc,e,he,rfl⟩,by linarith⟩
  rw [hsub'] at hsub
  refine ⟨q,M,hq,hM,hdir.trans hsub,?_⟩
  have hAn : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hPnNat : (symmetricGAP r v).Nonempty := ⟨0,gap_zero r v⟩
  have hPn : (0:ℝ) < (symmetricGAP r v).card := by exact_mod_cast hPnNat.card_pos
  have hAadd : A.card ≤ (A+A).card := by
    obtain ⟨a,ha⟩ := hA
    have hsub : A.image (fun b => a+b) ⊆ A+A := by
      intro n hn
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
      exact add_mem_add ha hb
    have hi : Function.Injective (fun b : ℤ => a+b) := add_right_injective a
    simpa only [card_image_of_injective _ hi] using card_le_card hsub
  let l := Real.log (2*(K:ℝ))
  have hK' : (4:ℝ) ≤ 2*(K:ℝ) := by
    have hkR : (2:ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hl : 1 ≤ l := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<4) hK'
    have h4 : (1:ℝ) ≤ Real.log 4 := by
      have h2 := Real.log_two_gt_d9
      rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact h4.trans h
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hlow : Real.exp (-C*l^4*Real.log (2*l))*(A.card:ℝ) ≤
      ((symmetricGAP r v).card:ℝ) := by
    refine le_trans ?_ hsize
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hAadd) (Real.exp_pos _).le
  exact sanders_log_budget C l M A.card (symmetricGAP r v).card d hC hl hM'
    hAn hPn hd hlow (by exact_mod_cast hcard)

theorem quantitative_of_published_inputs (hGRH : PrimitiveGRH)
    (hp : PracharIntegralGRH) (hb : BSGTwoSet) (hs : SandersProperGAP) :
    QuantitativeTarget singularSeries :=
  quantitative_of_prachar_integral hGRH hp (bsgPolynomial_of_twoSet hb)
    (sandersDirection_of_properGAP hs)

end Horizon.PublishedStructure
