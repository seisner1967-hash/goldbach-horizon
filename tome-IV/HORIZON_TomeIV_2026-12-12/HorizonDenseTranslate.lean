/- SPDX-License-Identifier: Apache-2.0
T265-B0: translation averaging and the admissible direction span. Candidate. -/
import HorizonDensitySlices

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.DenseTranslate
open Horizon.DensitySlices

/-- A finite set of differences containing every needed translate. -/
def translateSupport (A Q : Finset ℤ) : Finset ℤ :=
  (A ×ˢ Q).image (fun p => p.1-p.2)

def hitIndices (A Q : Finset ℤ) (t : ℤ) : Finset ℤ :=
  Q.filter (fun b => t+b ∈ A)

theorem translate_mem (A Q : Finset ℤ) {a b : ℤ} (ha : a ∈ A) (hb : b ∈ Q) :
    a-b ∈ translateSupport A Q :=
  mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩

/-- Each pair (a,b) contributes to exactly one translation. -/
theorem translate_count (A Q T : Finset ℤ)
    (hT : translateSupport A Q ⊆ T) :
    (∑ t ∈ T, (hitIndices A Q t).card) = A.card*Q.card := by
  have hc (t : ℤ) : (hitIndices A Q t).card =
      ∑ b ∈ Q, if t+b ∈ A then (1:ℕ) else 0 := by
    rw [← sum_filter]
    simp [hitIndices]
  simp_rw [hc]
  rw [sum_comm]
  have hb (b : ℤ) (hb : b ∈ Q) :
      (∑ t ∈ T, if t+b ∈ A then (1:ℕ) else 0) = A.card := by
    let V := T.filter (fun t => t+b ∈ A)
    have hi : Set.InjOn (fun t : ℤ => t+b) (↑V : Set ℤ) := by
      intro t ht u hu he
      have he' : t+b = u+b := he
      omega
    have he : V.image (fun t => t+b) = A := by
      ext a
      constructor
      · intro ha
        obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
        exact (mem_filter.mp ht).2
      · intro ha
        exact mem_image.mpr ⟨a-b,mem_filter.mpr
          ⟨hT (translate_mem A Q ha hb),by simpa using ha⟩,by omega⟩
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    change V.card = A.card
    rw [← card_image_of_injOn hi,he]
  rw [show (∑ b ∈ Q, ∑ t ∈ T, if t+b ∈ A then (1:ℕ) else 0) =
    ∑ b ∈ Q, A.card from sum_congr rfl hb]
  simp [Nat.mul_comm]

/-- No structural theorem is hidden here: the translation budget is explicit. -/
theorem dense_translate (A Q T : Finset ℤ) (hT : translateSupport A Q ⊆ T)
    (hTne : T.Nonempty) :
    ∃ t ∈ T, A.card*Q.card ≤ T.card*(hitIndices A Q t).card := by
  obtain ⟨t,ht,hd⟩ := density_average T (fun t => (hitIndices A Q t).card)
    (fun _ => 1) (A.card*Q.card) T.card hTne (by rw [translate_count A Q T hT]; simp [Nat.mul_comm])
  exact ⟨t,ht,by simpa using hd⟩

/-- The full direction lies in a set of diameter diam. The shortened
length h fits a span budget cap if h*diam ≤ cap*(H-1). -/
theorem direction_span (q H h diam cap : ℕ) (hH : 1 < H)
    (hdir : q*(H-1) ≤ diam) (hshort : h*diam ≤ cap*(H-1)) :
    q*h ≤ cap := by
  have hm := Nat.mul_le_mul_left h hdir
  have ht : (q*h)*(H-1) ≤ cap*(H-1) := by
    calc
      _ = h*(q*(H-1)) := by ring
      _ ≤ h*diam := hm
      _ ≤ _ := hshort
  by_contra hn
  have hp : cap < q*h := Nat.lt_of_not_ge hn
  have hc : cap*(H-1) < (q*h)*(H-1) := Nat.mul_lt_mul_of_pos_right hp (by omega)
  omega

/-- Arbitrary diameter version, to be used for a subset of 2A-2A. -/
theorem endpoint_span_general (a lo hi : ℤ) (q H diam : ℕ) (hlo : lo ≤ a)
    (hhi : a+(q:ℤ)*((H-1:ℕ):ℤ) ≤ hi) (hspan : hi-lo ≤ (diam:ℤ)) :
    q*(H-1) ≤ diam := by
  have hh : (q:ℤ)*((H-1:ℕ):ℤ) ≤ (diam:ℤ) := by linarith only [hlo,hhi,hspan]
  exact_mod_cast hh

/-- Relabel an index set by subtracting its first hit, preserving cardinality.
The nominal length H is preserved even if the first hit is not at index zero. -/
theorem reanchor_indices (B : Finset ℕ) (H k0 : ℕ) (hB : B ⊆ range H)
    (hmin : ∀ k ∈ B, k0 ≤ k) :
    (B.image (fun k => k-k0)).card = B.card ∧
      B.image (fun k => k-k0) ⊆ range H := by
  have hi : Set.InjOn (fun k : ℕ => k-k0) (↑B : Set ℕ) := by
    intro k hk j hj he
    have h1 := hmin k hk
    have h2 := hmin j hj
    have he' : k-k0 = j-k0 := he
    omega
  refine ⟨card_image_of_injOn hi,?_⟩
  intro j hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  exact mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp (hB hk)))

/-- Exact identity for an integer translation after reanchoring at its first hit. -/
theorem reanchor_value (t : ℤ) (q k k0 : ℕ) (hk : k0 ≤ k) :
    t+(q:ℤ)*(k:ℤ) = (t+(q:ℤ)*(k0:ℤ))+(q:ℤ)*((k-k0:ℕ):ℤ) := by
  rw [Nat.cast_sub hk]
  ring

/-- A dense translated progression can be reanchored at a genuine hit in S.
This removes the need to assume the original translated base is nonnegative. -/
theorem reanchor_in_set (S B : Finset ℕ) (t : ℤ) (q H : ℕ)
    (hB : B ⊆ range H) (hne : B.Nonempty)
    (hhit : ∀ k ∈ B, ∃ n ∈ S, t+(q:ℤ)*(k:ℤ) = (n:ℤ)) :
    ∃ a ∈ S, ∃ C : Finset ℕ, C.card = B.card ∧ C ⊆ range H ∧
      (∀ j ∈ C, a+q*j ∈ S) := by
  let k0 := B.min' hne
  have hk0 : k0 ∈ B := B.min'_mem hne
  have hmin : ∀ k ∈ B, k0 ≤ k := fun k hk => B.min'_le k hk
  obtain ⟨a,ha,he⟩ := hhit k0 hk0
  obtain ⟨hc,hs⟩ := reanchor_indices B H k0 hB hmin
  refine ⟨a,ha,B.image (fun k => k-k0),hc,hs,?_⟩
  intro j hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  obtain ⟨n,hn,hen⟩ := hhit k hk
  have hEq := reanchor_value t q k k0 (hmin k hk)
  rw [he,hen] at hEq
  have hNat : n = a+q*(k-k0) := by exact_mod_cast hEq
  rwa [← hNat]

end Horizon.DenseTranslate
