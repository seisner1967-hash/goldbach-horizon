/- SPDX-License-Identifier: Apache-2.0
T263-C. Candidate, not compiled in the delivery environment.
The complete stride identity follows by saturation of the certified Parseval
energy on reduced residues. No GRH or new analytic hypothesis is used here. -/
import HorizonStrideModel

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Ramanujan
open Horizon.Fourier

/-- A divisor row is invariant under translation by a multiple of the modulus m. -/
theorem ramanujan_add_stride {d m : ℕ} (hd : 0 < d) (hdiv : d ∣ m)
    (x j : ℕ) : ramanujan d (x + m*j) = ramanujan d x := by
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨t, rfl⟩ := hdiv
  unfold ramanujan
  apply sum_congr rfl
  intro a _
  simp [wave_std, Nat.cast_add, Nat.cast_mul]

/-- The omitted divisor sum is constant on every m-stride. -/
theorem divisorTail_add_stride (m D x j : ℕ) (hm : 0 < m) :
    divisorTail m D (x + m*j) = divisorTail m D x := by
  unfold divisorTail
  apply sum_congr rfl
  intro d hd
  have hdiv : d ∣ m := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
  rw [ramanujan_add_stride (Nat.pos_of_dvd_of_pos hdiv hm) hdiv]

/-- Reduction of an arbitrary start to a single period. -/
theorem divisorTail_mod (m D x : ℕ) (hm : 0 < m) :
    divisorTail m D x = divisorTail m D (x % m) := by
  calc
    _ = divisorTail m D (x % m + m*(x/m)) :=
      congrArg (divisorTail m D) (Nat.mod_add_div x m).symm
    _ = _ := divisorTail_add_stride m D _ _ hm

/-- The complete model is the zero-cutoff omitted tail. -/
def completeStride (m x : ℕ) : ℂ := divisorTail m 0 x

theorem completeStride_eq_sum (m x : ℕ) (hm : 0 < m) :
    completeStride m x = ∑ d ∈ m.divisors, moebiusWeight d * ramanujan d x := by
  have hset : tailDivisors m 0 = m.divisors := by
    ext d
    simp only [tailDivisors, mem_filter]
    exact ⟨And.left, fun hd => ⟨hd, Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm⟩⟩
  unfold completeStride divisorTail
  rw [hset]

theorem completeStride_coprime (m x : ℕ) (hm : 0 < m) (hc : m.Coprime x) :
    completeStride m x = Complex.ofReal ((m : ℝ)/(m.totient : ℝ)) := by
  rw [completeStride_eq_sum m x hm, full_stride_coprime m x hm hc]

/-- Total energy of the complete model on a period. -/
theorem completeStride_energy (m : ℕ) (hm : 0 < m) :
    (∑ x ∈ range m, ‖completeStride m x‖^2) =
      (m : ℝ) * ((m : ℝ)/(m.totient : ℝ)) := by
  have hset : tailDivisors m 0 = m.divisors := by
    ext d
    simp only [tailDivisors, mem_filter]
    exact ⟨And.left, fun hd => ⟨hd, Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm⟩⟩
  unfold completeStride
  rw [divisorTail_energy m 0 hm]
  unfold delta
  rw [hset, sum_moebius_sq_div_totient]

/-- Reduced residues saturate the total Parseval energy. -/
theorem completeStride_reduced_energy (m : ℕ) (hm : 0 < m) :
    (∑ x ∈ reducedNumerators m, ‖completeStride m x‖^2) =
      (m : ℝ) * ((m : ℝ)/(m.totient : ℝ)) := by
  have hp : (m.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr hm))
  calc
    _ = ∑ _x ∈ reducedNumerators m, ((m : ℝ)/(m.totient : ℝ))^2 := by
      apply sum_congr rfl
      intro x hx
      have hc : m.Coprime x := (mem_filter.mp hx).2
      rw [completeStride_coprime m x hm hc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, reducedNumerators_card]
      field_simp <;> ring

/-- No energy remains on nonreduced residues. -/
theorem completeStride_nonreduced_in_period (m x : ℕ) (hm : 0 < m)
    (hx : x < m) (hc : ¬ m.Coprime x) : completeStride m x = 0 := by
  have hpart := sum_filter_add_sum_filter_not (range m) (m.Coprime ·)
    (fun k => ‖completeStride m k‖^2)
  change (∑ k ∈ reducedNumerators m, ‖completeStride m k‖^2) +
    (∑ k ∈ (range m).filter (fun k => ¬ m.Coprime k), ‖completeStride m k‖^2) =
    ∑ k ∈ range m, ‖completeStride m k‖^2 at hpart
  rw [completeStride_reduced_energy m hm, completeStride_energy m hm] at hpart
  have hz : (∑ k ∈ (range m).filter (fun k => ¬ m.Coprime k), ‖completeStride m k‖^2) = 0 := by
    linarith
  have hpoint := (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖completeStride m k‖)).mp hz
    x (mem_filter.mpr ⟨mem_range.mpr hx, hc⟩)
  have hn : ‖completeStride m x‖ = 0 := sq_eq_zero_iff.mp hpoint
  exact norm_eq_zero.mp hn

/-- Full stride identity, including arbitrary nonreduced starts. -/
theorem completeStride_all (m x : ℕ) (hm : 0 < m) :
    completeStride m x = if m.Coprime x then Complex.ofReal ((m : ℝ)/(m.totient : ℝ)) else 0 := by
  by_cases hc : m.Coprime x
  · rw [if_pos hc, completeStride_coprime m x hm hc]
  · rw [if_neg hc]
    have hmod : ¬ m.Coprime (x % m) := by
      intro h
      apply hc
      have h' := (Nat.coprime_add_mul_left_right m (x%m) (x/m)).2 h
      rw [Nat.mod_add_div] at h'
      exact h'
    unfold completeStride
    rw [divisorTail_mod m 0 x hm]
    exact completeStride_nonreduced_in_period m (x%m) hm (Nat.mod_lt _ hm) hmod

/-- Exact all-start version of the model decomposition. -/
theorem strideModel_add_tail_all (m D x : ℕ) (hm : 0 < m) :
    strideModel m D x + divisorTail m D x =
      if m.Coprime x then Complex.ofReal ((m : ℝ)/(m.totient : ℝ)) else 0 := by
  rw [strideModel_add_tail, ← completeStride_eq_sum m x hm, completeStride_all m x hm]

/-- On a nonreduced start the truncated model is minus its tail. -/
theorem strideModel_nonreduced (m D x : ℕ) (hm : 0 < m) (hc : ¬ m.Coprime x) :
    strideModel m D x = -divisorTail m D x := by
  have h := strideModel_add_tail_all m D x hm
  rw [if_neg hc] at h
  linear_combination h

/-- Extend energy to K complete periods, by finite induction. -/
theorem divisorTail_energy_blocks (m D K : ℕ) (hm : 0 < m) :
    (∑ x ∈ range (m*K), ‖divisorTail m D x‖^2) =
      (K : ℝ) * ((m : ℝ)*delta m D) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have hper : (∑ x ∈ range m, ‖divisorTail m D (m*K+x)‖^2) = (m : ℝ)*delta m D := by
      rw [← divisorTail_energy m D hm]
      apply sum_congr rfl
      intro x _
      rw [Nat.add_comm (m*K) x, divisorTail_add_stride m D x K hm]
    rw [hper]
    push_cast
    ring

/-- Any set inside a union of K periods has no greater energy. -/
theorem divisorTail_energy_subset (m D K : ℕ) (hm : 0 < m)
    (S : Finset ℕ) (hS : S ⊆ range (m*K)) :
    (∑ x ∈ S, ‖divisorTail m D x‖^2) ≤ (K : ℝ)*((m : ℝ)*delta m D) := by
  rw [← divisorTail_energy_blocks m D K hm]
  exact sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)

/-- Uniform bound for every set of starts in [0,2X], with m ≤ X.
The coefficient 3 is independent of D, m and X. -/
theorem divisorTail_energy_starts (m D X : ℕ) (hm : 0 < m) (hmX : m ≤ X)
    (S : Finset ℕ) (hS : ∀ x ∈ S, x ≤ 2*X) :
    (∑ x ∈ S, ‖divisorTail m D x‖^2) ≤ 3*(X : ℝ)*delta m D := by
  let K := (2*X)/m + 1
  have hdecomp := Nat.mod_add_div (2*X) m
  have hmod := Nat.mod_lt (2*X) hm
  have hKm : m*K = m*((2*X)/m) + m := by simp [K, Nat.mul_add]
  have hsub : S ⊆ range (m*K) := by
    intro x hx
    apply mem_range.mpr
    have hx' := hS x hx
    omega
  have hsize : m*K ≤ 3*X := by omega
  have hsizeR : (m : ℝ)*(K : ℝ) ≤ 3*(X : ℝ) := by exact_mod_cast hsize
  calc
    _ ≤ (K : ℝ)*((m : ℝ)*delta m D) := divisorTail_energy_subset m D K hm S hsub
    _ = ((m : ℝ)*(K : ℝ))*delta m D := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsizeR (delta_nonneg m D)

/-- For any input weight, the full-versus-truncated prefix differs by J tails.
This identity deliberately does not assume Prachar or primality. -/
theorem stride_prefix_decomp (m D x J : ℕ) (hm : 0 < m) (w : ℕ → ℂ) :
    (∑ j ∈ range J, (w (x+m*(j+1)) - strideModel m D (x+m*(j+1)))) =
      (∑ j ∈ range J, (w (x+m*(j+1)) - completeStride m (x+m*(j+1)))) +
        (J : ℂ)*divisorTail m D x := by
  have hp (j : ℕ) : w (x+m*(j+1)) - strideModel m D (x+m*(j+1)) =
      (w (x+m*(j+1)) - completeStride m (x+m*(j+1))) + divisorTail m D x := by
    have h := strideModel_add_tail m D (x+m*(j+1))
    rw [← completeStride_eq_sum m (x+m*(j+1)) hm,
      divisorTail_add_stride m D x (j+1) hm] at h
    linear_combination -h
  simp_rw [hp]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]

/-- If an input weight vanishes on nonreduced progressions, so does its
complete-model prefix error. This is the situation for theta at n > m. -/
theorem nonreduced_complete_prefix_zero (m x J : ℕ) (hm : 0 < m)
    (hc : ¬ m.Coprime x) (w : ℕ → ℂ)
    (hw : ∀ j ∈ range J, w (x+m*(j+1)) = 0) :
    (∑ j ∈ range J, (w (x+m*(j+1)) - completeStride m (x+m*(j+1)))) = 0 := by
  apply sum_eq_zero
  intro j hj
  have hn : ¬ m.Coprime (x+m*(j+1)) := fun h =>
    hc ((Nat.coprime_add_mul_left_right m x (j+1)).1 h)
  rw [hw j hj, completeStride_all _ _ hm, if_neg hn, sub_zero]

/-- Conditional only on an energy estimate P for the complete-model prefix.
The finite omitted-divisor contribution is now fully accounted for. -/
theorem stride_prefix_energy_le (m D X J : ℕ) (hm : 0 < m) (hmX : m ≤ X)
    (S : Finset ℕ) (hS : ∀ x ∈ S, x ≤ 2*X) (w : ℕ → ℂ) (P : ℝ)
    (hP : (∑ x ∈ S, ‖∑ j ∈ range J,
      (w (x+m*(j+1)) - completeStride m (x+m*(j+1)))‖^2) ≤ P) :
    (∑ x ∈ S, ‖∑ j ∈ range J,
      (w (x+m*(j+1)) - strideModel m D (x+m*(j+1)))‖^2) ≤
      2*P + 6*(J : ℝ)^2*(X : ℝ)*delta m D := by
  let E (x : ℕ) : ℂ := ∑ j ∈ range J,
    (w (x+m*(j+1)) - completeStride m (x+m*(j+1)))
  have hpoint (x : ℕ) : ‖E x + (J : ℂ)*divisorTail m D x‖^2 ≤
      2*‖E x‖^2 + (2*(J : ℝ)^2)*‖divisorTail m D x‖^2 := by
    let z := (J : ℂ)*divisorTail m D x
    have ht := norm_add_le (E x) z
    have hn := norm_nonneg (E x + z)
    have hnn : 0 ≤ ‖E x‖ + ‖z‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hs : ‖E x + z‖^2 ≤ (‖E x‖+‖z‖)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (add_nonneg hn hnn)]
    have h2 : (‖E x‖+‖z‖)^2 ≤ 2*‖E x‖^2+2*‖z‖^2 := by
      nlinarith [sq_nonneg (‖E x‖-‖z‖)]
    have h := hs.trans h2
    dsimp only [z] at h
    rw [norm_mul, Complex.norm_natCast, mul_pow] at h
    nlinarith
  simp_rw [stride_prefix_decomp m D _ J hm w]
  change (∑ x ∈ S, ‖E x + (J : ℂ)*divisorTail m D x‖^2) ≤ _
  calc
    _ ≤ ∑ x ∈ S, (2*‖E x‖^2 + (2*(J : ℝ)^2)*‖divisorTail m D x‖^2) :=
      sum_le_sum fun x _ => hpoint x
    _ = 2*(∑ x ∈ S, ‖E x‖^2) + (2*(J : ℝ)^2)*(∑ x ∈ S, ‖divisorTail m D x‖^2) := by
      rw [sum_add_distrib, ←mul_sum, ←mul_sum]
    _ ≤ 2*P + (2*(J : ℝ)^2)*(3*(X : ℝ)*delta m D) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hP (by norm_num))
        (mul_le_mul_of_nonneg_left (divisorTail_energy_starts m D X hm hmX S hS) (by positivity))
    _ = _ := by ring

end Horizon.Ramanujan
