import HorizonFourier

/-! T262: arithmetic part of the frequency embedding, uncompiled candidate.
The remaining Finset reindexing and Parseval application are described in the note. -/
namespace Horizon.Ramanujan

theorem frequency_gcd (t a d : ℕ) (ha : a.Coprime d) :
    Nat.gcd (t*a) (t*d) = t := by
  rw [Nat.gcd_mul_left, ha.gcd_eq_one, mul_one]

theorem frequency_injective {t u a b d e : ℕ} (ht : 0 < t)
    (ha : a.Coprime d) (hb : b.Coprime e)
    (hm : t*d = u*e) (hf : t*a = u*b) : t = u ∧ a = b ∧ d = e := by
  have htu : t = u := by
    calc
      t = Nat.gcd (t*a) (t*d) := (frequency_gcd t a d ha).symm
      _ = Nat.gcd (u*b) (u*e) := by rw [hf, hm]
      _ = u := frequency_gcd u b e hb
  subst u
  exact ⟨rfl, mul_left_cancel₀ (Nat.ne_of_gt ht) hf,
    mul_left_cancel₀ (Nat.ne_of_gt ht) hm⟩


open Finset Horizon.Fourier
open scoped BigOperators Classical

/-- Parseval indexed by any finite set with distinct frequencies. -/
theorem indexed_parseval {ι : Type*} (m : ℕ) (hm : 0 < m)
    (A : Finset ι) (freq : ι → ℕ) (c : ι → ℂ)
    (hf : ∀ x ∈ A, freq x < m)
    (hi : Set.InjOn freq (A : Set ι)) :
    (∑ k ∈ range m, ‖∑ x ∈ A, c x * wave m (freq x) k‖^2) =
      (m : ℝ) * ∑ x ∈ A, ‖c x‖^2 := by
  classical
  let B := A.image freq
  let C (b : ℕ) : ℂ := ∑ x ∈ A, if freq x = b then c x else 0
  have hC (x : ι) (hx : x ∈ A) : C (freq x) = c x := by
    dsimp [C]
    rw [sum_eq_single_of_mem x hx]
    · simp
    · intro y hy hyx
      have hn : freq y ≠ freq x := fun h => hyx (hi hy hx h)
      simp [hn]
  have hB : B ⊆ range m := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact mem_range.mpr (hf x hx)
  have he (k : ℕ) : (∑ b ∈ B, C b * wave m b k) =
      ∑ x ∈ A, c x * wave m (freq x) k := by
    dsimp [B]
    rw [sum_image hi]
    exact sum_congr rfl fun x hx => by rw [hC x hx]
  have hc : (∑ b ∈ B, ‖C b‖^2) = ∑ x ∈ A, ‖c x‖^2 := by
    dsimp [B]
    rw [sum_image hi]
    exact sum_congr rfl fun x hx => by rw [hC x hx]
  simpa only [he, hc] using finite_parseval hm B hB C

/-- Exact tail energy in frequency-pair form. The coefficient and coprime-pair
    set can subsequently be instantiated by μ(d)/φ(d) and omitted divisors. -/
theorem divisor_pair_parseval (m : ℕ) (hm : 0 < m)
    (A : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ)
    (hA : ∀ x ∈ A, 0 < x.1 ∧ x.1 ∣ m ∧ x.2 < x.1 ∧ x.2.Coprime x.1) :
    (∑ k ∈ range m, ‖∑ x ∈ A, c x * wave m ((m/x.1)*x.2) k‖^2) =
      (m : ℝ) * ∑ x ∈ A, ‖c x‖^2 := by
  apply indexed_parseval m hm A (fun x => (m/x.1)*x.2) c
  · intro x hx
    obtain ⟨hd,hdiv,ha,hcop⟩ := hA x hx
    have he : m/x.1*x.1 = m := Nat.div_mul_cancel hdiv
    have ht : 0 < m/x.1 := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at he
      omega
    exact (Nat.mul_lt_mul_of_pos_left ha ht).trans_eq he
  · intro x hx y hy hxy
    obtain ⟨hd,hdiv,ha,hcop⟩ := hA x hx
    obtain ⟨he,hediv,hb,hcopb⟩ := hA y hy
    have hx' : m/x.1*x.1 = m := Nat.div_mul_cancel hdiv
    have hy' : m/y.1*y.1 = m := Nat.div_mul_cancel hediv
    have ht : 0 < m/x.1 := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hx'
      omega
    have hh := frequency_injective ht hcop hcopb (hx'.trans hy'.symm) hxy
    exact Prod.ext hh.2.2 hh.2.1

end Horizon.Ramanujan
