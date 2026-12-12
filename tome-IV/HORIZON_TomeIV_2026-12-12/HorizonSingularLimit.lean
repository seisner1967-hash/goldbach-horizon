/- SPDX-License-Identifier: Apache-2.0
T264-C3b: complete Euler product, passage to the limit in the wider Rankin
estimate. Uses the historical normalization and the pinned Goldbach.tech
bridge. Candidate; no Lean compiler in the delivery environment. -/
import HorizonSingularBridge
import HorizonNormalization

open Finset Filter
open scoped BigOperators Classical Topology
noncomputable section
namespace Horizon.SingularLimit
open Horizon.TwoChannels

def twinFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1

def correctionFactor (N p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p ∧ p ∣ N then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1

def parityFactor (p : ℕ) : ℝ := if p = 2 then 2 else 1

/-- Prefix of length K, hence prime cutoff K-1 when K is positive. -/
def eulerPrefix (N K : ℕ) : ℝ :=
  ∏ p ∈ range K, if p.Prime then 1 + GoldbachDensity.localTerm N p else 1

theorem factor_split (N p : ℕ) (hN : Even N) :
    (if p.Prime then 1 + GoldbachDensity.localTerm N p else 1) =
      parityFactor p * twinFactor p * correctionFactor N p := by
  by_cases hp : p.Prime
  · by_cases h2 : p = 2
    · subst p
      have hd : 2 ∣ N := even_iff_two_dvd.mp hN
      norm_num [GoldbachDensity.localTerm, hd, parityFactor, twinFactor, correctionFactor]
    · have hbig : 2 < p := by have := hp.two_le; omega
      have hpr : (2 : ℝ) < p := by exact_mod_cast hbig
      by_cases hd : p ∣ N
      · simp only [hp, if_true, GoldbachDensity.localTerm, hd, parityFactor,
          h2, if_false, twinFactor, correctionFactor, hbig, true_and, one_mul]
        field_simp [show (p : ℝ) - 1 ≠ 0 by linarith,
          show (p : ℝ) - 2 ≠ 0 by linarith] <;> ring
      · simp [hp, h2, hbig, hd, parityFactor, twinFactor, correctionFactor,
          GoldbachDensity.localTerm, sub_eq_add_neg]
        ring
  · have h2 : p ≠ 2 := by
      intro he
      exact hp (he.symm ▸ Nat.prime_two)
    simp [hp, h2, parityFactor, twinFactor, correctionFactor]

theorem parity_prefix (K : ℕ) (hK : 3 ≤ K) :
    (∏ p ∈ range K, parityFactor p) = 2 := by
  have he : (∏ p ∈ range K, parityFactor p) = parityFactor 2 := by
    apply Finset.prod_eq_single 2
    · intro p hp hne
      simp [parityFactor, hne]
    · intro hnot
      exact (hnot (mem_range.mpr (by omega))).elim
  simpa [parityFactor] using he

theorem correction_filter_eq (N K : ℕ) (hN : 0 < N) (hK : N < K) :
    (range K).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N) =
      N.divisors.filter (fun p => p.Prime ∧ 2 < p) := by
  ext p
  simp only [mem_filter, mem_range, Nat.mem_divisors]
  constructor
  · rintro ⟨_, hp, h2, hd⟩
    exact ⟨⟨hd, hN.ne'⟩, hp, h2⟩
  · rintro ⟨⟨hd, _⟩, hp, h2⟩
    exact ⟨(Nat.le_of_dvd hN hd).trans_lt hK, hp, h2, hd⟩

theorem correction_prefix (N K : ℕ) (hN : 0 < N) (hK : N < K) :
    (∏ p ∈ range K, correctionFactor N p) =
      ∏ p ∈ N.divisors.filter (fun p => p.Prime ∧ 2 < p),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  unfold correctionFactor
  rw [← Finset.prod_filter, correction_filter_eq N K hN hK]

theorem eulerPrefix_split (N K : ℕ) (hN : 0 < N) (he : Even N)
    (hK : N < K) (hK3 : 3 ≤ K) :
    eulerPrefix N K =
      2 * (∏ p ∈ range K, twinFactor p) *
        (∏ p ∈ N.divisors.filter (fun p => p.Prime ∧ 2 < p),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  unfold eulerPrefix
  calc
    _ = ∏ p ∈ range K, parityFactor p * twinFactor p * correctionFactor N p :=
      prod_congr rfl (fun p _ => factor_split N p he)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        parity_prefix K hK3, correction_prefix N K hN hK]

theorem eulerPrefix_upstream (N P : ℕ) :
    eulerPrefix N (P+1) =
      ∏ p ∈ GoldbachDensity.primesThrough P, (1+GoldbachDensity.localTerm N p) := by
  unfold eulerPrefix GoldbachDensity.primesThrough
  rw [Finset.prod_filter]

theorem eulerPrefix_tendsto (N : ℕ) (hN : 0 < N) (he : Even N) :
    Tendsto (eulerPrefix N) atTop (𝓝 (singularSeries N)) := by
  let Q : ℝ := ∏ p ∈ N.divisors.filter (fun p => p.Prime ∧ 2 < p),
    ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hbase : Tendsto (fun K : ℕ => ∏ p ∈ range K, twinFactor p)
      atTop (𝓝 twinConstant) := by
    simpa only [twinFactor] using twin_hasProd.tendsto_prod_nat
  have hlim : Tendsto (fun K : ℕ => 2 * (∏ p ∈ range K, twinFactor p) * Q)
      atTop (𝓝 (2 * twinConstant * Q)) :=
    (tendsto_const_nhds.mul hbase).mul tendsto_const_nhds
  change Tendsto (eulerPrefix N) atTop (𝓝 (2 * twinConstant * Q))
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (N+1), eventually_ge_atTop (3 : ℕ)] with K hk hk3
  exact (eulerPrefix_split N K hN he (by omega) hk3).symm

/-- Complete tail, with a constant uniform in N,D. No analytic hypothesis. -/
theorem singular_tail_real {eps : ℝ} (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N D : ℕ), 0 < N → Even N → 0 < D →
      |singularSeries N - GoldbachDensity.truncatedSingular N D| ≤
        C * (N : ℝ)^eps / Real.sqrt D := by
  obtain ⟨C, hC, hRankin⟩ := Horizon.SingularBridge.wider_rankin_error heps
  refine ⟨C, hC, ?_⟩
  intro N D hN he hD
  have ht : Tendsto (fun K : ℕ =>
      |eulerPrefix N K - GoldbachDensity.truncatedSingular N D|)
      atTop (𝓝 (|singularSeries N - GoldbachDensity.truncatedSingular N D|)) :=
    ((eulerPrefix_tendsto N hN he).sub tendsto_const_nhds).abs
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop (D+1)] with K hk
  have hDK : D ≤ K-1 := by omega
  have hK : K-1+1 = K := by omega
  have h := hRankin N D (K-1) hN hD hDK
  rw [← eulerPrefix_upstream, hK] at h
  exact h

theorem singular_tail_complex {eps : ℝ} (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N D : ℕ), 0 < N → Even N → 0 < D →
      ‖(singularSeries N : ℂ) - Horizon.ChannelMain.truncatedSingular D N‖ ≤
        C * (N : ℝ)^eps / Real.sqrt D := by
  obtain ⟨C, hC, h⟩ := singular_tail_real heps
  refine ⟨C, hC, ?_⟩
  intro N D hN he hD
  rw [Horizon.SingularBridge.truncatedSingular_eq_upstream,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h N D hN he hD

end Horizon.SingularLimit
