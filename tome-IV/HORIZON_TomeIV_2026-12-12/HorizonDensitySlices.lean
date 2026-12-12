/- SPDX-License-Identifier: Apache-2.0
T265-B0: finite density extraction with no short remainder block. Candidate. -/
import HorizonCompactReflection

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.DensitySlices
open Horizon.WindowEnergy

/-- Weighted averaging, in cross-multiplied natural-number form. -/
theorem density_average {ι : Type*} (I : Finset ι) (a b : ι → ℕ)
    (A B : ℕ) (hI : I.Nonempty)
    (hs : A * (∑ i ∈ I, b i) ≤ B * (∑ i ∈ I, a i)) :
    ∃ i ∈ I, A * b i ≤ B * a i := by
  by_contra hn
  have hstrict : ∀ i ∈ I, B * a i < A * b i := by
    intro i hi
    exact lt_of_not_ge (fun h => hn ⟨i,hi,h⟩)
  have hlt : (∑ i ∈ I, B * a i) < ∑ i ∈ I, A * b i :=
    Finset.sum_lt_sum_of_nonempty hI hstrict
  rw [← mul_sum, ← mul_sum] at hlt
  exact (not_lt_of_ge hs) hlt

/-- The last incomplete block is merged with the last complete block. -/
def balancedLabel (H h n : ℕ) : ℕ := min (n/h) (H/h-1)

def balancedEnd (H h i : ℕ) : ℕ :=
  if i+1 = H/h then H else (i+1)*h

theorem balancedLabel_mem (H h n : ℕ) (hh : 0 < h) (hH : h ≤ H) :
    balancedLabel H h n ∈ range (H/h) := by
  have hk : 1 ≤ H/h := (Nat.le_div_iff_mul_le hh).mpr (by simpa using hH)
  apply mem_range.mpr
  unfold balancedLabel
  have hm := min_le_right (n/h) (H/h-1)
  omega

theorem balanced_cell_eq (H h i : ℕ) (hh : 0 < h) (hi : i ∈ range (H/h)) :
    cell (range H) (balancedLabel H h) i = Ico (i*h) (balancedEnd H h i) := by
  have hi' := mem_range.mp hi
  have he : (i+1)*h ≤ H := (Nat.le_div_iff_mul_le hh).mp (by omega)
  ext n
  simp only [cell,mem_filter,mem_range,mem_Ico]
  simp only [balancedLabel,balancedEnd]
  by_cases hl : i+1 = H/h
  · rw [if_pos hl, show H/h-1=i by omega]
    constructor
    · rintro ⟨hn, hm⟩
      have hd : i ≤ n/h := by rw [← hm]; exact min_le_left _ _
      exact ⟨(Nat.le_div_iff_mul_le hh).mp hd,hn⟩
    · rintro ⟨hn,hu⟩
      exact ⟨hu,min_eq_right ((Nat.le_div_iff_mul_le hh).mpr hn)⟩
  · rw [if_neg hl]
    have hil : i < H/h-1 := by omega
    constructor
    · rintro ⟨hn,hm⟩
      have hd : n/h = i := by
        by_cases hd : n/h ≤ H/h-1
        · rwa [min_eq_left hd] at hm
        · rw [min_eq_right (by omega : H/h-1 ≤ n/h)] at hm
          omega
      exact ⟨(Nat.le_div_iff_mul_le hh).mp hd.ge,
        (Nat.div_lt_iff_lt_mul hh).mp (by omega)⟩
    · rintro ⟨hn,hu⟩
      have hd1 := (Nat.le_div_iff_mul_le hh).mpr hn
      have hd2 := (Nat.div_lt_iff_lt_mul hh).mpr hu
      have hd : n/h=i := by omega
      exact ⟨lt_of_lt_of_le hu he,by rw [hd,min_eq_left hil.le]⟩

theorem balanced_length (H h i : ℕ) (hh : 0 < h) (hi : i ∈ range (H/h)) :
    h ≤ balancedEnd H h i-i*h ∧ balancedEnd H h i-i*h < 2*h ∧
      balancedEnd H h i ≤ H := by
  have hi' := mem_range.mp hi
  have he : (i+1)*h ≤ H := (Nat.le_div_iff_mul_le hh).mp (by omega)
  have hsum : H/h*h+H%h=H := by simpa [Nat.mul_comm] using Nat.div_add_mod H h
  have hm := Nat.mod_lt H hh
  unfold balancedEnd
  split_ifs with hl
  · rw [← hl, Nat.add_mul,one_mul] at hsum
    omega
  · rw [Nat.add_mul,one_mul] at he ⊢
    omega

/-- A long dense block, with a factor two in its maximum length. -/
theorem dense_balanced_block (H h : ℕ) (S : Finset ℕ) (hh : 0 < h) (hH : h ≤ H)
    (hS : S ⊆ range H) :
    ∃ i ∈ range (H/h),
      h ≤ balancedEnd H h i-i*h ∧ balancedEnd H h i-i*h < 2*h ∧
      balancedEnd H h i ≤ H ∧
      S.card*(balancedEnd H h i-i*h) ≤ H*(S.filter (fun n =>
        i*h ≤ n ∧ n < balancedEnd H h i)).card := by
  let I := range (H/h)
  let lab := balancedLabel H h
  have hI : I.Nonempty := ⟨0,mem_range.mpr (Nat.div_pos hH hh)⟩
  have ha : (∑ i ∈ I, (cell S lab i).card) = S.card :=
    card_partition S I lab (fun n hn => balancedLabel_mem H h n hh hH)
  have hb : (∑ i ∈ I, (cell (range H) lab i).card) = H := by
    rw [card_partition (range H) I lab (fun n hn => balancedLabel_mem H h n hh hH),card_range]
  obtain ⟨i,hi,hd⟩ := density_average I (fun i => (cell S lab i).card)
    (fun i => (cell (range H) lab i).card) S.card H hI (by rw [ha,hb]; exact le_of_eq (Nat.mul_comm _ _))
  have hc : cell S lab i = S.filter (fun n => i*h ≤ n ∧ n < balancedEnd H h i) := by
    ext n
    simp only [cell,mem_filter]
    constructor
    · rintro ⟨hn,hl⟩
      have ht : n ∈ cell (range H) lab i := mem_filter.mpr ⟨hS hn,hl⟩
      rw [show cell (range H) lab i = Ico (i*h) (balancedEnd H h i) from
        balanced_cell_eq H h i hh hi] at ht
      exact ⟨hn,mem_Ico.mp ht⟩
    · rintro ⟨hn,hl⟩
      have ht : n ∈ Ico (i*h) (balancedEnd H h i) := mem_Ico.mpr hl
      rw [← balanced_cell_eq H h i hh hi] at ht
      exact ⟨hn,(mem_filter.mp ht).2⟩
  change S.card * (cell (range H) lab i).card ≤ H*(cell S lab i).card at hd
  rw [show cell (range H) lab i = Ico (i*h) (balancedEnd H h i) from
    balanced_cell_eq H h i hh hi,Nat.card_Ico,hc] at hd
  obtain ⟨h1,h2,h3⟩ := balanced_length H h i hh hi
  exact ⟨i,hi,h1,h2,h3,hd⟩

/-- Slicing a proper rectangular parameterization; all fibers have length H.
The parameterization may be the remaining coordinates of a proper GAP. -/
theorem dense_slice {ι : Type*} (I : Finset ι) (H : ℕ) (S : Finset (ι × ℕ))
    (hI : I.Nonempty) (hS : S ⊆ I ×ˢ range H) :
    ∃ i ∈ I, S.card ≤ I.card * ((range H).filter (fun j => (i,j) ∈ S)).card := by
  have he : (I ×ˢ range H).filter (fun p => p ∈ S) = S := by
    ext p
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hS h,h⟩⟩
  have hs : (∑ i ∈ I, ((range H).filter (fun j => (i,j) ∈ S)).card) = S.card := by
    have hcard : ∀ i : ι, ((range H).filter (fun j => (i,j) ∈ S)).card =
        ∑ j ∈ range H, if (i,j) ∈ S then (1:ℕ) else 0 := by
      intro i
      rw [← sum_filter]
      simp
    simp_rw [hcard]
    rw [← Finset.sum_product (f := fun p => if p ∈ S then (1:ℕ) else 0),← sum_filter,he]
    simp
  obtain ⟨i,hi,hd⟩ := density_average I
    (fun i => ((range H).filter (fun j => (i,j) ∈ S)).card) (fun _ => 1)
    S.card I.card hI (by rw [hs]; simp only [sum_const,smul_eq_mul,mul_one]; exact le_of_eq (Nat.mul_comm _ _))
  exact ⟨i,hi,by simpa using hd⟩

/-- Actual GAP slice in integer coordinates, assuming a proper parameterization. -/
theorem dense_proper_direction {ι : Type*} (I : Finset ι) (H : ℕ)
    (base : ι → ℤ) (q : ℤ) (A : Finset ℤ) (hI : I.Nonempty)
    (hinj : Set.InjOn (fun p : ι × ℕ => base p.1 + q*(p.2:ℤ))
      (↑(I ×ˢ range H) : Set (ι × ℕ))) :
    ∃ i ∈ I,
      (A ∩ (I ×ˢ range H).image (fun p => base p.1+q*(p.2:ℤ))).card ≤
      I.card * ((range H).filter (fun j : ℕ => base i+q*(j:ℤ) ∈ A)).card := by
  let P := I ×ˢ range H
  let f := fun p : ι × ℕ => base p.1+q*(p.2:ℤ)
  let S := P.filter (fun p => f p ∈ A)
  have hs : S ⊆ P := filter_subset _ _
  have himage : S.image f = A ∩ P.image f := by
    ext n
    simp only [mem_image,mem_inter,mem_filter,S]
    constructor
    · rintro ⟨p,⟨hp,ha⟩,rfl⟩
      exact ⟨ha,p,hp,rfl⟩
    · rintro ⟨ha,p,hp,rfl⟩
      exact ⟨p,⟨hp,ha⟩,rfl⟩
  have hi : Set.InjOn f (↑S : Set (ι × ℕ)) := by
    intro p hp r hr he
    exact hinj (hs hp) (hs hr) he
  have hc := card_image_of_injOn hi
  rw [himage] at hc
  obtain ⟨i,hi',hd⟩ := dense_slice I H S hI hs
  have hf : (range H).filter (fun j => (i,j) ∈ S) =
      (range H).filter (fun j : ℕ => base i+q*(j:ℤ) ∈ A) := by
    ext j
    simp only [S,P,f,mem_filter,mem_product,hi',true_and]
    tauto
  rw [hf,← hc] at hd
  exact ⟨i,hi',hd⟩

end Horizon.DensitySlices
