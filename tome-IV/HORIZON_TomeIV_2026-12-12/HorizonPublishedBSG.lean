/- SPDX-License-Identifier: Apache-2.0
T265-B2a. Zhao, Graph Theory and Additive Combinatorics, §7.13,
Theorem 7.13.7, p. 265 (two-set BSG). Integer specialization,
K >= 2; constants absorbed in one universal integer exponent.
The external theorem remains a Prop, not an axiom.
-/
import HorizonStructureInput
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
namespace Horizon.PublishedStructure
open Horizon.StructureInput

def intPairCount (A B : Finset ℤ) (n : ℤ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ B, if i+j=n then 1 else 0

def intEnergy (A B : Finset ℤ) : ℝ :=
  ∑ n ∈ A+B, (intPairCount A B n)^2

def BSGTwoSet : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ (A B : Finset ℤ) (n K : ℕ),
    0 < n → 2 ≤ K → A.card ≤ n → B.card ≤ n →
    (n:ℝ)^3 ≤ (K:ℝ)*intEnergy A B →
    ∃ U V : Finset ℤ, U ⊆ A ∧ V ⊆ B ∧
      n ≤ K^c*U.card ∧ n ≤ K^c*V.card ∧ (U+V).card ≤ K^c*n

theorem intPairCount_cast (S : Finset ℕ) (n : ℕ) :
    intPairCount (integerImage S) (integerImage S) (n:ℤ) =
      (Horizon.FiniteEnergy.pairCount S n : ℝ) := by
  unfold intPairCount integerImage Horizon.FiniteEnergy.pairCount
  simp only [Finset.sum_map]
  push_cast
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have he : (i:ℤ)+(j:ℤ)=(n:ℤ) ↔ i+j=n := by
    constructor <;> intro h <;> exact_mod_cast h
  split_ifs <;> simp_all

theorem intPairCount_zero (A B : Finset ℤ) (n : ℤ) (hn : n ∉ A+B) :
    intPairCount A B n = 0 := by
  unfold intPairCount
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  rw [if_neg (fun he : i+j=n => hn (he ▸ add_mem_add hi hj))]

theorem intEnergy_eq (S : Finset ℕ) (P : ℕ)
    (hspan : ∀ i ∈ S, ∀ j ∈ S, i+j < P) :
    intEnergy (integerImage S) (integerImage S) =
      Horizon.FiniteEnergy.additiveEnergy P S := by
  have hs : integerImage S + integerImage S ⊆ integerImage (range P) := by
    intro n hn
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_add.mp hn
    obtain ⟨a,ha,rfl⟩ := (mem_integerImage S i).mp hi
    obtain ⟨b,hb,rfl⟩ := (mem_integerImage S j).mp hj
    exact (mem_integerImage (range P) _).mpr
      ⟨a+b,mem_range.mpr (hspan a ha b hb),(Nat.cast_add a b).symm⟩
  unfold intEnergy Horizon.FiniteEnergy.additiveEnergy
  calc
    _ = ∑ n ∈ integerImage (range P),
        (intPairCount (integerImage S) (integerImage S) n)^2 := by
      apply sum_subset hs
      intro n hn hout
      rw [intPairCount_zero _ _ _ hout,zero_pow (by decide : (2:ℕ) ≠ 0)]
    _ = _ := by
      change (∑ n ∈ (range P).map ⟨Int.ofNat, Int.ofNat_injective⟩, _ ) = _
      rw [Finset.sum_map]
      apply sum_congr rfl
      intro n hn
      exact congrArg (fun x : ℝ => x^2) (intPairCount_cast S n)

theorem ruzsa_two_set (U V : Finset ℤ) (n t : ℕ)
    (hn : 0 < n) (hu : n ≤ t*U.card) (hv : n ≤ t*V.card)
    (hs : (U+V).card ≤ t*n) :
    (U+U).card ≤ t^4*U.card := by
  have hr := Finset.ruzsa_triangle_inequality_add_add_add U V U
  rw [add_comm V U] at hr
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have huR : (n:ℝ) ≤ (t:ℝ)*U.card := by exact_mod_cast hu
  have hvR : (n:ℝ) ≤ (t:ℝ)*V.card := by exact_mod_cast hv
  have hsR : ((U+V).card:ℝ) ≤ (t:ℝ)*n := by exact_mod_cast hs
  have hrR : ((U+U).card:ℝ)*V.card ≤ ((U+V).card:ℝ)^2 := by
    rw [pow_two]
    exact_mod_cast hr
  have h1 : ((U+U).card:ℝ)*n ≤ ((t:ℝ)^3*n)*n := by
    calc
      _ ≤ ((U+U).card:ℝ)*((t:ℝ)*V.card) :=
        mul_le_mul_of_nonneg_left hvR (by positivity)
      _ = (t:ℝ)*(((U+U).card:ℝ)*V.card) := by ring
      _ ≤ (t:ℝ)*((U+V).card:ℝ)^2 :=
        mul_le_mul_of_nonneg_left hrR (by positivity)
      _ ≤ (t:ℝ)*((t:ℝ)*n)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsR 2) (by positivity)
      _ = _ := by ring
  have h2 := le_of_mul_le_mul_right h1 hnR
  have h3 : ((U+U).card:ℝ) ≤ (t:ℝ)^4*U.card := by
    calc
      _ ≤ (t:ℝ)^3*n := h2
      _ ≤ (t:ℝ)^3*((t:ℝ)*U.card) := mul_le_mul_of_nonneg_left huR (by positivity)
      _ = _ := by ring
  exact_mod_cast h3

theorem bsgPolynomial_of_twoSet (h : BSGTwoSet) : BSGPolynomial := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨4*c,by omega,?_⟩
  intro S P K hS hK hspan he
  let A := integerImage S
  have hcard : A.card = S.card := integerImage_card S
  have hE : intEnergy A A = Horizon.FiniteEnergy.additiveEnergy P S :=
    intEnergy_eq S P hspan
  obtain ⟨U,V,hu,hv,huN,hvN,hs⟩ :=
    h A A S.card K hS.card_pos hK (by rw [hcard]) (by rw [hcard])
      (by rw [hE]; exact he)
  have hUn : U.Nonempty := by
    by_contra hn
    have hz : U.card = 0 := by
      by_contra hh
      exact hn (Finset.card_pos.mp (Nat.pos_of_ne_zero hh))
    rw [hz,mul_zero] at huN
    exact (not_le_of_gt hS.card_pos) huN
  have hd := ruzsa_two_set U V S.card (K^c) hS.card_pos huN hvN hs
  have hp : (K^c)^4 = K^(4*c) := by rw [← pow_mul,Nat.mul_comm c 4]
  have hpow : K^c ≤ K^(4*c) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [hp] at hd
  exact ⟨U,hUn,hu,huN.trans (Nat.mul_le_mul_right _ hpow),hd⟩

end Horizon.PublishedStructure
