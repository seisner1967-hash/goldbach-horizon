/- SPDX-License-Identifier: Apache-2.0
T265-B1. Explicit interfaces for published structural results.
These are propositions, not axioms and not proved in this file. -/
import HorizonDenseTranslate
import HorizonFiniteEnergy
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
namespace Horizon.StructureInput

/-- Ordinary integer image, with no reduction modulo a cyclic group. -/
def integerImage (S : Finset ℕ) : Finset ℤ :=
  S.map ⟨Int.ofNat, Int.ofNat_injective⟩

/-- The natural-index progression with positive integer step. -/
def direction (q h : ℕ) : Finset ℤ :=
  (range h).image (fun j : ℕ => (q : ℤ)*(j : ℤ))

/-- Polynomial BSG, in the sumset formulation, specialized to nonnegative
integers. The energy is ordinary under the stated no-truncation condition.
Constants of the usual statement are absorbed into K^b for K >= 2. -/
def BSGPolynomial : Prop :=
  ∃ b : ℕ, 1 ≤ b ∧ ∀ (S : Finset ℕ) (P K : ℕ),
    S.Nonempty → 2 ≤ K → (∀ i ∈ S, ∀ j ∈ S, i+j < P) →
    (S.card : ℝ)^3 ≤ (K : ℝ)*Horizon.FiniteEnergy.additiveEnergy P S →
    ∃ A : Finset ℤ, A.Nonempty ∧ A ⊆ integerImage S ∧
      S.card ≤ K^b*A.card ∧ (A+A).card ≤ K^b*A.card

/-- The direction-only consequence of Sanders (2012), Thm 11.3 on Z.
For K >= 2 put l=log(2K). Proper symmetric GAP of rank O(l^4)
and size >= |A| exp(-O(l^4 log(2l))) yields a direction of length M
with log |A| <= C*l^4*(log M + log(2l)).
No formal derivation of this published result is asserted here. -/
def SandersDirection : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset ℤ) (K : ℕ),
    A.Nonempty → 2 ≤ K → (A+A).card ≤ K*A.card →
    ∃ q M : ℕ, 0 < q ∧ 1 ≤ M ∧ direction q M ⊆ (2:ℕ) • A - (2:ℕ) • A ∧
      Real.log (A.card : ℝ) ≤ C*(Real.log (2*(K:ℝ)))^4 *
        (Real.log (M:ℝ) + Real.log (2*Real.log (2*(K:ℝ))))

theorem integerImage_card (S : Finset ℕ) : (integerImage S).card = S.card := by
  simp [integerImage]

theorem mem_integerImage (S : Finset ℕ) (z : ℤ) :
    z ∈ integerImage S ↔ ∃ n ∈ S, z = (n:ℤ) := by
  unfold integerImage
  constructor
  · intro hz
    obtain ⟨n,hn,he⟩ := mem_map.mp hz
    exact ⟨n,hn,he.symm⟩
  · rintro ⟨n,hn,rfl⟩
    exact mem_map.mpr ⟨n,hn,rfl⟩

theorem direction_injective (q : ℕ) (hq : 0 < q) :
    Function.Injective (fun j : ℕ => (q:ℤ)*(j:ℤ)) := by
  intro i j he
  have he' : (q:ℤ)*(i:ℤ) = (q:ℤ)*(j:ℤ) := he
  have hq' : (q:ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hij : (i:ℤ) = (j:ℤ) := mul_left_cancel₀ hq' he'
  exact_mod_cast hij

theorem direction_card (q h : ℕ) (hq : 0 < q) : (direction q h).card = h := by
  unfold direction
  rw [card_image_of_injOn (direction_injective q hq).injOn, card_range]

theorem direction_mono (q h M : ℕ) (hh : h ≤ M) : direction q h ⊆ direction q M := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨j,mem_range.mpr ((mem_range.mp hj).trans_le hh),rfl⟩

/-- Direct specialization of the Mathlib theorem at m=3,n=2. -/
theorem triple_double_card (A : Finset ℤ) (K : ℕ) (hA : A.Nonempty)
    (hK : (A+A).card ≤ K*A.card) :
    ((3:ℕ) • A - (2:ℕ) • A).card ≤ K^5*A.card := by
  have hc : (0:ℚ≥0) < (A.card:ℚ≥0) := by exact_mod_cast hA.card_pos
  have hK' : ((A+A).card:ℚ≥0) ≤ (K:ℚ≥0)*(A.card:ℚ≥0) := by exact_mod_cast hK
  have hr : ((A+A).card:ℚ≥0)/(A.card:ℚ≥0) ≤ (K:ℚ≥0) :=
    (div_le_iff₀ hc).2 hK'
  have hp := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA A 3 2
  have hfin : (((3:ℕ) • A - (2:ℕ) • A).card:ℚ≥0) ≤ (K:ℚ≥0)^5*(A.card:ℚ≥0) := by
    calc
      _ ≤ (((A+A).card:ℚ≥0)/(A.card:ℚ≥0))^5*(A.card:ℚ≥0) := by simpa only using hp
      _ ≤ _ := by gcongr
  exact_mod_cast hfin

/-- Pointwise set operations, not scalar multiplication of individual elements. -/
theorem translateSupport_subset (A Q : Finset ℤ)
    (hQ : Q ⊆ (2:ℕ) • A - (2:ℕ) • A) :
    Horizon.DenseTranslate.translateSupport A Q ⊆ (3:ℕ) • A - (2:ℕ) • A := by
  intro t ht
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp ht
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨u,hu,v,hv,he⟩ := mem_sub.mp (hQ hb)
  have hthree : (3:ℕ) • A = A + (2:ℕ) • A := by
    rw [show (3:ℕ) = 1+2 by decide, add_nsmul, one_nsmul]
  have hau : a+v ∈ (3:ℕ) • A := by
    rw [hthree]
    exact add_mem_add ha hv
  have hmem := sub_mem_sub hau hu
  have heq : a+v-u = a-b := by linarith only [he]
  simpa only [heq] using hmem

/-- The translation is selected only after shortening the direction. -/
theorem dense_translate_small_doubling (A Q : Finset ℤ) (K : ℕ)
    (hA : A.Nonempty) (hQne : Q.Nonempty)
    (hK : (A+A).card ≤ K*A.card)
    (hQ : Q ⊆ (2:ℕ) • A - (2:ℕ) • A) :
    ∃ t : ℤ, Q.card ≤ K^5*(Horizon.DenseTranslate.hitIndices A Q t).card := by
  let T := (3:ℕ) • A - (2:ℕ) • A
  have hs : Horizon.DenseTranslate.translateSupport A Q ⊆ T := translateSupport_subset A Q hQ
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hQne
  have ht : T.Nonempty := ⟨a-b,hs (Horizon.DenseTranslate.translate_mem A Q ha hb)⟩
  obtain ⟨t,ht',hbound⟩ := Horizon.DenseTranslate.dense_translate A Q T hs ht
  refine ⟨t,?_⟩
  have hA' : A.Nonempty := ⟨a,ha⟩
  have hT : T.card ≤ K^5*A.card := triple_double_card A K hA' hK
  have hmul := hbound.trans (Nat.mul_le_mul_right _ hT)
  have hcancel : A.card*Q.card ≤ A.card*(K^5*(Horizon.DenseTranslate.hitIndices A Q t).card) := by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hmul
  exact Nat.le_of_mul_le_mul_left hcancel hA'.card_pos

end Horizon.StructureInput
