/- SPDX-License-Identifier: Apache-2.0
T263-D: finite quarter-level sieve. Candidate, not compiled here.
Only Mathlib and the previously audited Horizon Fourier kernel are used. -/
import HorizonAllStarts
open Finset Complex
open scoped BigOperators Classical ComplexConjugate
noncomputable section
namespace Horizon.Ramanujan
open Horizon.Fourier

/-- A sum on an interval has only its last incomplete period left,
provided each full block has sum zero. -/
theorem zero_blocks_interval_bound (u : ℕ → ℂ) (s N p : ℕ) (hp : 0 < p)
    (hu : ∀ x, ‖u x‖ ≤ 1)
    (hz : ∀ x, (∑ j ∈ range p, u (x+j)) = 0) :
    ‖∑ j ∈ range N, u (s+j)‖ ≤ (p : ℝ) := by
  have hblocks (K : ℕ) : (∑ j ∈ range (p*K), u (s+j)) = 0 := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.mul_succ, sum_range_add, ih, zero_add]
      simpa only [Nat.add_assoc] using hz (s+p*K)
  have hN : N = p*(N/p) + N%p := by
    simpa only [Nat.add_comm] using (Nat.mod_add_div N p).symm
  calc
    _ = ‖∑ j ∈ range (N%p), u (s+(p*(N/p)+j))‖ := by
      conv_lhs => rw [hN, sum_range_add, hblocks, zero_add]
    _ ≤ ∑ j ∈ range (N%p), ‖u (s+(p*(N/p)+j))‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range (N%p), (1 : ℝ) := sum_le_sum fun j _ => hu _
    _ = ((N%p : ℕ) : ℝ) := by rw [sum_const, card_range, nsmul_eq_mul, mul_one]
    _ ≤ (p : ℝ) := by exact_mod_cast (Nat.mod_lt N hp).le

/-- Translation law for the public character (the upstream version is private). -/
theorem quarter_wave_add {d : ℕ} (hd : 0 < d) (a x y : ℕ) :
    wave d a (x+y) = wave d a x * wave d a y := by
  letI : NeZero d := ⟨hd.ne'⟩
  simp only [wave_std, Nat.cast_add, mul_add, AddChar.map_add_eq_mul]

/-- Two distinct reduced fractions have distinct lifted frequencies mod d*e. -/
theorem reduced_cross_ne {d e a b : ℕ} (hd : 0 < d) (he : 0 < e)
    (ha : a.Coprime d) (hb : b.Coprime e) (hne : (d,a) ≠ (e,b)) : e*a ≠ d*b := by
  intro h
  obtain ⟨_, hab, hde⟩ := frequency_injective he ha hb (Nat.mul_comm e d) h
  exact hne (Prod.ext hde hab)

/-- Off-diagonal Gram entry: no sine inequality and no Farey spacing. -/
theorem reduced_cross_interval (d e a b s N : ℕ) (hd : 0 < d) (he : 0 < e)
    (ha : a < d) (hb : b < e) (hca : a.Coprime d) (hcb : b.Coprime e)
    (hne : (d,a) ≠ (e,b)) :
    ‖∑ j ∈ range N, wave d a (s+j) * conj (wave e b (s+j))‖ ≤ ((d*e : ℕ) : ℝ) := by
  let p := d*e
  have hp : 0 < p := Nat.mul_pos hd he
  have hdp : d ∣ p := ⟨e,rfl⟩
  have hep : e ∣ p := ⟨d,Nat.mul_comm d e⟩
  have h1 : p/d = e := by
    have h := Nat.div_mul_cancel hdp
    have h' : p/d*d = e*d := h.trans (Nat.mul_comm d e)
    exact mul_right_cancel₀ hd.ne' h'
  have h2 : p/e = d := by
    have h := Nat.div_mul_cancel hep
    exact mul_right_cancel₀ he.ne' h
  have hleft (k : ℕ) : wave d a k = wave p (e*a) k := by
    simpa only [h1] using (wave_rescale hp hd hdp a k).symm
  have hright (k : ℕ) : wave e b k = wave p (d*b) k := by
    simpa only [h2] using (wave_rescale hp he hep b k).symm
  have ha' : e*a < p := by dsimp [p]; rw [Nat.mul_comm d e]; exact Nat.mul_lt_mul_of_pos_left ha he
  have hb' : d*b < p := Nat.mul_lt_mul_of_pos_left hb hd
  have hab : e*a ≠ d*b := reduced_cross_ne hd he hca hcb hne
  apply zero_blocks_interval_bound (fun x => wave d a x * conj (wave e b x)) s N p hp
  · intro x
    rw [norm_mul, Complex.norm_conj, norm_wave, norm_wave, mul_one]
  · intro x
    simp_rw [hleft, hright, quarter_wave_add hp, map_mul]
    have hf (j : ℕ) :
        (wave p (e*a) x * wave p (e*a) j) *
          (conj (wave p (d*b) x) * conj (wave p (d*b) j)) =
        (wave p (e*a) x * conj (wave p (d*b) x)) *
          (wave p (e*a) j * conj (wave p (d*b) j)) := by ring
    simp_rw [hf, ← mul_sum]
    rw [wave_orthogonal hp ha' hb', if_neg hab, mul_zero]

/-- Generic finite Gram estimate with a uniform off-diagonal bound.
The diagonal is exact; the result deliberately allows an arbitrary finite index set. -/
theorem finite_gram_bound {ι : Type*} (A : Finset ι) (N : ℕ)
    (c : ι → ℂ) (z : ι → ℕ → ℂ) (Q : ℝ) (hQ : 0 ≤ Q)
    (hz : ∀ a ∈ A, ∀ j ∈ range N, ‖z a j‖ = 1)
    (hoff : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      ‖∑ j ∈ range N, z a j * conj (z b j)‖ ≤ Q) :
    (∑ j ∈ range N, ‖∑ a ∈ A, c a * z a j‖^2) ≤
      ((N : ℝ)+Q*(A.card : ℝ)) * ∑ a ∈ A, ‖c a‖^2 := by
  classical
  let K (a b : ι) : ℂ := ∑ j ∈ range N, z a j * conj (z b j)
  let P (j : ℕ) : ℂ := ∑ a ∈ A, c a * z a j
  have hp (j : ℕ) : P j * conj (P j) =
      ∑ a ∈ A, ∑ b ∈ A, (c a * conj (c b)) * (z a j * conj (z b j)) := by
    dsimp only [P]
    simp only [map_sum, map_mul, Finset.sum_mul_sum]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _; ring
  have hsum : (∑ j ∈ range N, P j * conj (P j)) =
      ∑ a ∈ A, ∑ b ∈ A, (c a * conj (c b)) * K a b := by
    simp only [hp]
    rw [sum_comm]
    apply sum_congr rfl; intro a _
    rw [sum_comm]
    apply sum_congr rfl; intro b _
    exact (mul_sum ..).symm
  have hdiag (a : ι) (ha : a ∈ A) : K a a = (N : ℂ) := by
    calc
      _ = ∑ j ∈ range N, (1 : ℂ) := by
        apply sum_congr rfl; intro j hj
        rw [Complex.mul_conj', hz a ha j hj]
        norm_num
      _ = _ := by simp
  have hterm (a b : ι) (ha : a ∈ A) (hb : b ∈ A) :
      ‖(c a * conj (c b)) * K a b‖ ≤
        (if a=b then (N : ℝ)*‖c a‖^2 else 0) + Q*(‖c a‖*‖c b‖) := by
    by_cases h : a=b
    · subst b
      rw [if_pos rfl, hdiag a ha, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast]
      have hh : 0 ≤ Q*(‖c a‖*‖c a‖) := by positivity
      nlinarith
    · rw [if_neg h, zero_add, norm_mul, norm_mul, Complex.norm_conj]
      have hh := mul_le_mul_of_nonneg_left (hoff a ha b hb h) (by positivity : 0 ≤ ‖c a‖*‖c b‖)
      simpa only [mul_comm Q (‖c a‖*‖c b‖)] using hh
  have hreal : (∑ j ∈ range N, ‖P j‖^2) =
      ‖∑ a ∈ A, ∑ b ∈ A, (c a * conj (c b)) * K a b‖ := by
    rw [← hsum]
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum,
      Complex.norm_real, Real.norm_eq_abs]
    exact (abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)).symm
  have hcs : (∑ a ∈ A, ‖c a‖)^2 ≤ (A.card : ℝ)*∑ a ∈ A, ‖c a‖^2 := by
    simpa using (sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun a => ‖c a‖))
  change (∑ j ∈ range N, ‖P j‖^2) ≤ _
  rw [hreal]
  calc
    _ ≤ ∑ a ∈ A, ‖∑ b ∈ A, (c a * conj (c b)) * K a b‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ A, ∑ b ∈ A, ‖(c a * conj (c b)) * K a b‖ := sum_le_sum fun a _ => norm_sum_le _ _
    _ ≤ ∑ a ∈ A, ∑ b ∈ A,
        ((if a=b then (N : ℝ)*‖c a‖^2 else 0) + Q*(‖c a‖*‖c b‖)) :=
      sum_le_sum fun a ha => sum_le_sum fun b hb => hterm a b ha hb
    _ = (N : ℝ)*(∑ a ∈ A, ‖c a‖^2) + Q*(∑ a ∈ A, ‖c a‖)^2 := by
      have hh (a : ι) (ha : a ∈ A) :
          (∑ b ∈ A, if a=b then (N : ℝ)*‖c a‖^2 else 0) = (N : ℝ)*‖c a‖^2 := by
        rw [sum_eq_single_of_mem a ha]
        · simp
        · intro b _ hba; simp [hba.symm]
      simp only [sum_add_distrib]
      rw [show (∑ a ∈ A, ∑ b ∈ A, if a=b then (N : ℝ)*‖c a‖^2 else 0) =
          ∑ a ∈ A, (N : ℝ)*‖c a‖^2 from sum_congr rfl hh, ← mul_sum]
      have hfactor : (∑ a ∈ A, ∑ b ∈ A, Q*(‖c a‖*‖c b‖)) =
          Q*(∑ a ∈ A, ‖c a‖)^2 := by
        calc
          _ = ∑ a ∈ A, (Q*‖c a‖)*(∑ b ∈ A, ‖c b‖) := by
            apply sum_congr rfl; intro a _
            rw [mul_sum]
            apply sum_congr rfl; intro b _; ring
          _ = Q*(∑ a ∈ A, ‖c a‖)^2 := by
            rw [← sum_mul, ← mul_sum, pow_two] <;> ring
      rw [hfactor]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hcs hQ
      calc
        _ ≤ (N : ℝ)*(∑ a ∈ A, ‖c a‖^2) + Q*((A.card : ℝ)*∑ a ∈ A, ‖c a‖^2) := add_le_add le_rfl hh
        _ = _ := by ring

/-- Quarter-level bound for reduced rational frequencies. -/
theorem quarter_rational_sieve (A : Finset (ℕ × ℕ)) (D s N : ℕ) (c : ℕ × ℕ → ℂ)
    (hA : ∀ p ∈ A, 0 < p.1 ∧ p.1 ≤ D ∧ p.2 < p.1 ∧ p.2.Coprime p.1) :
    (∑ j ∈ range N, ‖∑ p ∈ A, c p * wave p.1 p.2 (s+j)‖^2) ≤
      ((N : ℝ)+(D : ℝ)^4)*∑ p ∈ A, ‖c p‖^2 := by
  have hcard : A.card ≤ D*D := by
    have hsub : A ⊆ (Icc 1 D ×ˢ range D) := by
      intro p hp
      obtain ⟨hd,hD,ha,_⟩ := hA p hp
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨hd,hD⟩,mem_range.mpr (ha.trans_le hD)⟩
    have hc := card_le_card hsub
    simpa [Nat.card_Icc] using hc
  have h := finite_gram_bound A N c (fun p j => wave p.1 p.2 (s+j)) ((D : ℝ)^2)
    (sq_nonneg _) (fun p _ j _ => norm_wave ..) (by
      intro p hp t ht hne
      obtain ⟨hd,hD,ha,hca⟩ := hA p hp
      obtain ⟨he,hE,hb,hcb⟩ := hA t ht
      have hh := reduced_cross_interval p.1 t.1 p.2 t.2 s N hd he ha hb hca hcb
        (by simpa using hne)
      apply hh.trans
      have hmul : p.1*t.1 ≤ D*D := Nat.mul_le_mul hD hE
      exact_mod_cast (show p.1*t.1 ≤ D^2 by simpa [pow_two] using hmul))
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  have hc : (A.card : ℝ) ≤ (D : ℝ)^2 := by exact_mod_cast (show A.card ≤ D^2 by simpa [pow_two] using hcard)
  calc
    _ ≤ (N : ℝ)+(D : ℝ)^2*(D : ℝ)^2 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
    _ = _ := by ring

end Horizon.Ramanujan
