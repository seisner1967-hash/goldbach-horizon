/- SPDX-License-Identifier: Apache-2.0
T263-F1: phase control and finite index arithmetic (candidate). -/
import HorizonAbelEnergy
open Finset Complex
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Frequency

def phase (t : ℝ) : ℂ := Complex.exp (Complex.I * ((2*Real.pi*t : ℝ) : ℂ))

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

theorem phase_add (s t : ℝ) : phase (s+t) = phase s*phase t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_int (c : ℤ) : phase (c : ℝ) = 1 := by
  unfold phase
  rw [show Complex.I * ((2*Real.pi*(c : ℝ) : ℝ) : ℂ) = (c : ℂ)*(2*Real.pi*Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I c

theorem phase_sub_one_le (t : ℝ) : ‖phase t-1‖ ≤ 2*Real.pi*|t| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*t)
  simpa [phase, Real.norm_eq_abs, abs_mul, abs_of_nonneg Real.pi_pos.le] using h

theorem phase_shift_diff_le (s t : ℝ) : ‖phase (s+t)-phase s‖ ≤ 2*Real.pi*|t| := by
  rw [phase_add, show phase s*phase t-phase s = phase s*(phase t-1) by ring,
    norm_mul, phase_norm, one_mul]
  exact phase_sub_one_le t

/-- The natural-denominator form of Dirichlet, as used here. -/
theorem dirichlet_phase_step (α : ℝ) (R : ℕ) (hR : 0 < R) :
    ∃ r : ℕ, ∃ c : ℤ, 0 < r ∧ r ≤ R ∧
      |(r : ℝ)*α-(c : ℝ)| ≤ 1/((R : ℝ)+1) := by
  obtain ⟨r, hr, hrR, h⟩ := Real.exists_nat_abs_mul_sub_round_le α hR
  exact ⟨r, round ((r : ℝ)*α), hr, hrR, h⟩

/-- On a progression the rational part contributes no change to the phase. -/
theorem phase_stride_eq (α : ℝ) (a r j : ℕ) (c : ℤ) :
    phase (((a+r*j : ℕ) : ℝ)*α) = phase ((a : ℝ)*α + (j : ℝ)*((r : ℝ)*α-(c : ℝ))) := by
  have h : ((a+r*j : ℕ) : ℝ)*α =
      ((a : ℝ)*α+(j : ℝ)*((r : ℝ)*α-(c : ℝ)))+((j : ℕ) : ℝ)*(c : ℝ) := by
    push_cast
    ring
  rw [h, phase_add, show ((j : ℕ) : ℝ)*(c : ℝ) = (((j : ℤ)*c : ℤ) : ℝ) by push_cast; ring,
    phase_int, mul_one]

/-- The oscillation on each block is O(1/R) per step. -/
theorem phase_slow_diff (s γ : ℝ) (R j : ℕ) (hR : 0 < R)
    (hγ : |γ| ≤ 1/((R : ℝ)+1)) :
    ‖phase (s+(j : ℝ)*γ)-phase (s+((j+1 : ℕ) : ℝ)*γ)‖ ≤ (2*Real.pi)/(R : ℝ) := by
  have hRp : 0 < (R : ℝ) := by exact_mod_cast hR
  rw [norm_sub_rev, show s+((j+1 : ℕ) : ℝ)*γ = (s+(j : ℝ)*γ)+γ by push_cast; ring]
  calc
    _ ≤ 2*Real.pi*|γ| := phase_shift_diff_le _ _
    _ ≤ 2*Real.pi*(1/((R : ℝ)+1)) := mul_le_mul_of_nonneg_left hγ (by positivity)
    _ ≤ 2*Real.pi*(1/(R : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact one_div_le_one_div_of_le hRp (by linarith)
    _ = _ := by ring

/-- Indices t are zero-based. The inverse uses residue a and quotient-block b. -/
def blockIndex (r R t : ℕ) : ℕ × ℕ := (t%r, t/r/R)
def localIndex (r R t : ℕ) : ℕ := t/r%R

theorem block_reconstruct (r R t : ℕ) :
    t = (blockIndex r R t).1+r*((blockIndex r R t).2*R+localIndex r R t) := by
  unfold blockIndex localIndex
  have h1 := Nat.mod_add_div t r
  have h2 := Nat.mod_add_div (t/r) R
  change t = t%r+r*((t/r/R)*R+t/r%R)
  calc
    t = t%r+r*(t/r) := h1.symm
    _ = t%r+r*((t/r/R)*R+t/r%R) := by
      congr 1
      have hh : t/r = (t/r/R)*R+t/r%R := by
        simpa only [Nat.add_comm, Nat.mul_comm] using h2.symm
      rw [← hh]

theorem block_local_injective (r R : ℕ) :
    Function.Injective (fun t : ℕ => (blockIndex r R t,localIndex r R t)) := by
  intro t u h
  simp only [Prod.mk.injEq] at h
  rw [block_reconstruct r R t, block_reconstruct r R u, h.1, h.2]

/-- The actual block labels occupy a small rectangle. -/
theorem block_index_card_le (r R T : ℕ) (hr : 0 < r) :
    ((range T).image (blockIndex r R)).card ≤ r*(T/(r*R)+1) := by
  have hsub : (range T).image (blockIndex r R) ⊆ range r ×ˢ range (T/(r*R)+1) := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
    have hT := mem_range.mp ht
    rw [mem_product]
    constructor
    · exact mem_range.mpr (Nat.mod_lt t hr)
    · apply mem_range.mpr
      change t/r/R < T/(r*R)+1
      rw [Nat.div_div_eq_div_mul]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hT.le)
  simpa only [card_product, card_range] using card_le_card hsub

/-- Integer block-count bound, without taking a square root or dividing in ℝ. -/
theorem block_index_card_mul_le (r R T : ℕ) (hr : 0 < r) :
    ((range T).image (blockIndex r R)).card * R ≤ T+r*R := by
  calc
    _ ≤ (r*(T/(r*R)+1))*R := Nat.mul_le_mul_right R (block_index_card_le r R T hr)
    _ = (T/(r*R))*(r*R)+r*R := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.div_mul_le_self T (r*R)) _

/-- One short oscillating block; all analytic input is its prefix energy budget. -/
theorem slow_block_energy {ι : Type*} (S : Finset ι) (z : ι → ℕ → ℂ)
    (n R : ℕ) (s γ U : ℝ) (hR : 0 < R) (hn : n ≤ R) (hU : 0 ≤ U)
    (hγ : |γ| ≤ 1/((R : ℝ)+1))
    (hp : ∀ j ≤ n, energy S (fun x => partialSum (z x) j) ≤ U) :
    energy S (fun x => ∑ j ∈ range n, z x j*phase (s+(j : ℝ)*γ)) ≤
      2*(1+(2*Real.pi)^2)*U := by
  exact abel_short_block S z (fun j => phase (s+(j : ℝ)*γ)) n R U (2*Real.pi)
    hU (by positivity) hR hn (by rw [phase_norm])
    (fun j _ => phase_slow_diff s γ R j hR hγ) hp

/-- Assemble a supplied finite block decomposition. The geometric construction
and its translated-start budget are separate obligations, not analytic axioms. -/
theorem slow_blocks_energy {ι κ : Type*} (S : Finset ι) (B : Finset κ)
    (z : κ → ι → ℕ → ℂ) (n : κ → ℕ) (s : κ → ℝ) (R : ℕ) (γ U : ℝ)
    (hR : 0 < R) (hU : 0 ≤ U) (hγ : |γ| ≤ 1/((R : ℝ)+1))
    (hn : ∀ b ∈ B, n b ≤ R)
    (hp : ∀ b ∈ B, ∀ j ≤ n b, energy S (fun x => partialSum (z b x) j) ≤ U) :
    energy S (fun x => ∑ b ∈ B, ∑ j ∈ range (n b), z b x j*phase (s b+(j : ℝ)*γ)) ≤
      (B.card : ℝ)^2*(2*(1+(2*Real.pi)^2)*U) := by
  apply energy_sum_uniform
  intro b hb
  exact slow_block_energy S (z b) (n b) R (s b) γ U hR (hn b hb) hU hγ (hp b hb)

end Horizon.Frequency
