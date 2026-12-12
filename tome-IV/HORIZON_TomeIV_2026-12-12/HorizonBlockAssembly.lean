/- SPDX-License-Identifier: Apache-2.0
T263-F2: actual finite partition and twisted energy. Candidate, not compiled. -/
import HorizonDirichletBlocks
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Frequency

def blockBase (r R : ℕ) (b : ℕ × ℕ) : ℕ := b.1+r*(b.2*R)
def blockRect (r R T : ℕ) : Finset (ℕ × ℕ) := range r ×ˢ range (T/(r*R)+1)
def blockLen (r R T : ℕ) (b : ℕ × ℕ) : ℕ :=
  if blockBase r R b < T then min R ((T-1-blockBase r R b)/r+1) else 0

theorem blockLen_mem (r R T : ℕ) (b : ℕ × ℕ) (j : ℕ) (hr : 0 < r) :
    j ∈ range (blockLen r R T b) ↔ j < R ∧ blockBase r R b+r*j < T := by
  unfold blockLen
  rw [mem_range]
  split_ifs with hb
  · rw [lt_min_iff]
    constructor
    · rintro ⟨hR,hj⟩
      have h := (Nat.le_div_iff_mul_le hr).mp (show j ≤ (T-1-blockBase r R b)/r by omega)
      rw [Nat.mul_comm j r] at h
      exact ⟨hR,by omega⟩
    · rintro ⟨hR,hj⟩
      have h := (Nat.le_div_iff_mul_le hr).mpr (show j*r ≤ T-1-blockBase r R b by
        rw [Nat.mul_comm j r]; omega)
      exact ⟨hR,by omega⟩
  · constructor <;> intro h <;> omega

theorem blockLen_le (r R T : ℕ) (b : ℕ × ℕ) : blockLen r R T b ≤ R := by
  unfold blockLen
  split_ifs <;> simp

theorem block_rect_card_mul_le (r R T : ℕ) : (blockRect r R T).card*R ≤ T+r*R := by
  rw [blockRect,card_product,card_range,card_range]
  calc
    _ = T/(r*R)*(r*R)+r*R := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.div_mul_le_self T (r*R)) _

theorem block_inverse (r R : ℕ) (b : ℕ × ℕ) (j : ℕ)
    (hr : 0 < r) (hR : 0 < R) (ha : b.1 < r) (hj : j < R) :
    (blockIndex r R (blockBase r R b+r*j),localIndex r R (blockBase r R b+r*j)) = (b,j) := by
  rcases b with ⟨a,b⟩
  have he : blockBase r R (a,b)+r*j = a+r*(b*R+j) := by simp [blockBase] <;> ring
  rw [he]
  have hd : (a+r*(b*R+j))/r=b*R+j := by
    rw [Nat.add_mul_div_left _ _ hr,Nat.div_eq_of_lt ha,zero_add]
  have hmod : (a+r*(b*R+j))%r=a := by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  have hdiv : (b*R+j)/R=b := by
    rw [show b*R+j=j+R*b by ring,Nat.add_mul_div_left _ _ hR,Nat.div_eq_of_lt hj,zero_add]
  have hrem : (b*R+j)%R=j := by
    rw [show b*R+j=j+R*b by ring,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
  simp only [blockIndex,localIndex,hd,hmod,hdiv,hrem]

/-- Exact reindexing, including empty rectangle cells. -/
theorem block_sum {M : Type*} [AddCommMonoid M] (r R T : ℕ) (hr : 0 < r) (hR : 0 < R)
    (g : ℕ → M) : (∑ t ∈ range T,g t) =
      ∑ b ∈ blockRect r R T, ∑ j ∈ range (blockLen r R T b),g (blockBase r R b+r*j) := by
  let B := blockRect r R T
  let P := (B ×ˢ range R).filter (fun p : (ℕ × ℕ) × ℕ => blockBase r R p.1+r*p.2 < T)
  have hmem (p : (ℕ × ℕ) × ℕ) : p ∈ P ↔ p.1 ∈ B ∧ p.2 ∈ range (blockLen r R T p.1) := by
    rw [blockLen_mem r R T p.1 p.2 hr]
    simp only [P,mem_filter,mem_product,mem_range]
    tauto
  have hrec (t : ℕ) : blockBase r R (blockIndex r R t)+r*localIndex r R t=t := by
    unfold blockBase
    rw [Nat.add_assoc,←Nat.mul_add]
    exact (block_reconstruct r R t).symm
  have hsum : (∑ t ∈ range T,g t) = ∑ p ∈ P,g (blockBase r R p.1+r*p.2) := by
    apply sum_bij' (fun t _ => (blockIndex r R t,localIndex r R t))
      (fun p _ => blockBase r R p.1+r*p.2)
    · intro t ht
      apply (hmem _).mpr
      constructor
      · change blockIndex r R t ∈ blockRect r R T
        simp only [blockRect,blockIndex,mem_product,mem_range]
        refine ⟨Nat.mod_lt _ hr,?_⟩
        rw [Nat.div_div_eq_div_mul]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp ht).le)
      · apply (blockLen_mem r R T _ _ hr).mpr
        exact ⟨Nat.mod_lt _ hR,by rw [hrec]; exact mem_range.mp ht⟩
    · intro p hp
      exact mem_range.mpr ((blockLen_mem r R T _ _ hr).mp ((hmem p).mp hp).2).2
    · intro t ht
      exact hrec t
    · intro p hp
      have hb := ((hmem p).mp hp).1
      change p.1 ∈ range r ×ˢ range (T/(r*R)+1) at hb
      have ha : p.1.1 < r := mem_range.mp (mem_product.mp hb).1
      have hj := ((blockLen_mem r R T _ _ hr).mp ((hmem p).mp hp).2).1
      exact block_inverse r R p.1 p.2 hr hR ha hj
    · intro t ht
      rw [hrec]
  rw [hsum,Finset.sum_finset_product P B (fun b => range (blockLen r R T b)) hmem]

/-- The finite bound with explicit budgets for the actual residue blocks.
Offset zero matches the reflection DFT, offset one matches fullPrefix. -/
theorem twisted_energy_of_blocks (S : Finset ℕ) (f : ℕ → ℂ) (q T R r ε : ℕ)
    (α : ℝ) (c : ℤ) (U : ℝ) (hr : 0 < r) (hR : 0 < R) (hU : 0 ≤ U)
    (hγ : |(r : ℝ)*α-(c : ℝ)| ≤ 1/((R : ℝ)+1))
    (hp : ∀ b ∈ blockRect r R T, ∀ j ≤ blockLen r R T b,
      energy S (fun x => partialSum (fun i => f (x+q*(blockBase r R b+ε+r*i))) j) ≤ U) :
    (R : ℝ)^2*energy S (fun x => ∑ t ∈ range T, f (x+q*(t+ε))*phase ((t : ℝ)*α)) ≤
      ((T : ℝ)+(r : ℝ)*(R : ℝ))^2*(2*(1+(2*Real.pi)^2)*U) := by
  let B := blockRect r R T
  let z := fun (b : ℕ × ℕ) (x i : ℕ) => f (x+q*(blockBase r R b+ε+r*i))
  have he : (fun x => ∑ t ∈ range T, f (x+q*(t+ε))*phase ((t : ℝ)*α)) =
      fun x => ∑ b ∈ B, ∑ j ∈ range (blockLen r R T b),
        z b x j*phase ((blockBase r R b : ℝ)*α+(j : ℝ)*((r : ℝ)*α-(c : ℝ))) := by
    funext x
    rw [block_sum r R T hr hR]
    apply sum_congr rfl
    intro b hb
    apply sum_congr rfl
    intro j hj
    rw [phase_stride_eq α (blockBase r R b) r j c]
    simp only [z,Nat.add_right_comm (blockBase r R b) (r*j) ε]
  rw [he]
  have h := slow_blocks_energy S B z (blockLen r R T) (fun b => (blockBase r R b : ℝ)*α)
    R ((r : ℝ)*α-(c : ℝ)) U hR hU hγ (fun b _ => blockLen_le r R T b) hp
  have hcard : (B.card : ℝ)*(R : ℝ) ≤ (T : ℝ)+(r : ℝ)*(R : ℝ) := by
    exact_mod_cast block_rect_card_mul_le r R T
  have hsq := pow_le_pow_left₀ (show 0 ≤ (B.card : ℝ)*(R : ℝ) by positivity) hcard 2
  calc
    _ ≤ (R : ℝ)^2*((B.card : ℝ)^2*(2*(1+(2*Real.pi)^2)*U)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = ((B.card : ℝ)*(R : ℝ))^2*(2*(1+(2*Real.pi)^2)*U) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsq (by positivity)

end Horizon.Frequency
