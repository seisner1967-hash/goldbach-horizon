/- SPDX-License-Identifier: Apache-2.0
T264-C2f: explicit two-channel distribution from the sharp prime theorem.
Candidate, not compiled in this environment. -/
import HorizonSemiAggregation

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.ChannelDistribution
open Horizon.TwoChannels Horizon.SemiAggregation Horizon.SharpPrime Horizon.SharpWindow
open Horizon.Ramanujan Horizon.ChannelMain Horizon.ProgressionSmooth Horizon.UniformSpectrum Horizon.CenteredCharacters

/-- No asymptotic conversion is used in this budget. -/
def primeAPError (C U : ℝ) (d Y H l : ℕ) : ℝ :=
  (sharpAPBudget C U d Y H + 2*primePowerBudget Y)/Real.log (l : ℝ)

def channelAPError (C U : ℝ) (c : Channel) (N d H : ℕ) (width : ℕ → ℕ) : ℝ :=
  match c with
  | .prime => primeAPError C U d N H ((N+2)/3)
  | .semi => ∑ p ∈ semiOuter N, primeAPError C U d (N/p) (width p) (semiLower N p)

theorem rough_gt_cutoff (N D p : ℕ) (hD : D^3 ≤ N) (hp : N < p^3) : D < p := by
  by_contra! h
  have hpow : p^3 ≤ D^3 := by gcongr
  omega

theorem population_reduced (c : Channel) (N d : ℕ) (hd : 0 < d)
    (hcut : d^3 ≤ N) (hcentral : d < (N+2)/3) :
    ∀ r ∈ population c N, r ≤ N ∧ d.Coprime r := by
  intro r hr
  have hh := mem_filter.mp hr
  have hcent := mem_Icc.mp hh.1
  have hle : r ≤ N := by omega
  refine ⟨hle,?_⟩
  cases c with
  | prime =>
      have hp : r.Prime := hh.2
      exact Nat.Coprime.symm (Nat.coprime_of_lt_prime hd.ne' (hcentral.trans_le hcent.1) hp)
  | semi =>
      have hs : roughSemi N r := hh.2
      obtain ⟨p,q,hp,hq,_,hpn,hqn,he⟩ := hs
      rw [← he,Nat.coprime_mul_iff_right]
      exact ⟨Nat.Coprime.symm (Nat.coprime_of_lt_prime hd.ne' (rough_gt_cutoff N d p hcut hpn) hp),
        Nat.Coprime.symm (Nat.coprime_of_lt_prime hd.ne' (rough_gt_cutoff N d q hcut hqn) hq)⟩

theorem semiOuter_reduced (N d : ℕ) (hd : 0 < d) (hcut : d^3 ≤ N) :
    ∀ p ∈ semiOuter N, d.Coprime p := by
  intro p hp
  have hh := (mem_filter.mp hp).2
  exact Nat.Coprime.symm (Nat.coprime_of_lt_prime hd.ne' (rough_gt_cutoff N d p hcut hh.2.1) hh.1)

/-- The two historical channel populations satisfy the same explicit GRH interface.
The widths are arbitrary positive integers at the appropriate scales. -/
theorem channel_centered_of_grh (hGRH : PrimitiveGRH) :
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ ∀ (c : Channel) (N d : ℕ) [NeZero d]
      (b H : ℕ) (width : ℕ → ℕ),
      4 ≤ N → d^3 ≤ N → d < (N+2)/3 → b ∈ reducedNumerators d →
      0 < H → H ≤ N →
      (∀ p ∈ semiOuter N, 0 < width p ∧ width p ≤ N/p) →
      |classCount (population c N) d b - mass c N/(d.totient : ℝ)| ≤
        channelAPError C U c N d H width := by
  obtain ⟨C,U,hC,hU,hsharp⟩ := sharp_prime_centered hGRH
  refine ⟨C,U,hC,hU,?_⟩
  intro c N d _ b H width hN hcut hc hb hH hHN hw
  have hd := NeZero.pos d
  have hs := population_reduced c N d hd hcut hc
  cases c with
  | prime =>
      have hlow : 2 ≤ (N+2)/3 := by omega
      have hlu : (N+2)/3 ≤ 2*N/3 := by omega
      have hu : 2*N/3 ≤ N := by omega
      have hh := hsharp d b N ((N+2)/3) (2*N/3) H hb hlow hlu hu hH hHN
      unfold mass
      rw [population_centered _ d b (fun r hr => Nat.Coprime.symm (hs r hr).2)]
      have hpop : population .prime N = (Icc ((N+2)/3) (2*N/3)).filter Nat.Prime := by
        ext r; simp [population, central, eligible]
      rw [hpop]
      rw [prime_row_centered _ _ N d b hu]
      exact hh
  | semi =>
      apply semi_centered_le N d b (by omega) hd hb
        (fun r hr => Nat.Coprime.symm (hs r hr).2) (semiOuter_reduced N d hd hcut)
        (fun p => primeAPError C U d (N/p) (width p) (semiLower N p))
      intro p hp a ha
      obtain ⟨hl,hlu,hu⟩ := semiOuter_bounds N p hp
      unfold semiRow
      rw [prime_row_centered _ _ (N/p) d a hu]
      exact hsharp d a (N/p) (semiLower N p) (semiUpper N p) (width p)
        ha hl hlu hu (hw p hp).1 (hw p hp).2

/-- Complete finite rational main-term comparison under PrimitiveGRH.
The singular-series tail and quantitative bounds for the sum of row weights
are separate arithmetic tasks; no additional analytic input is assumed. -/
theorem channel_main_truncated_of_grh (hGRH : PrimitiveGRH) :
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ ∀ (c : Channel) (N D H : ℕ) (width : ℕ → ℕ),
      4 ≤ N → D^3 ≤ N → D < (N+2)/3 → 0 < H → H ≤ N →
      (∀ p ∈ semiOuter N, 0 < width p ∧ width p ≤ N/p) →
      ‖(∑ r ∈ population c N, Horizon.Ramanujan.fullModel D (N-r)) -
        ((population c N).card : ℂ) * Horizon.ChannelMain.truncatedSingular D N‖ ≤
        ∑ d ∈ Icc 1 D, ‖moebiusWeight d‖ *
          (channelAPError C U c N d H width * ∑ b ∈ reducedNumerators d, ‖shiftedRow d N b‖) := by
  obtain ⟨C,U,hC,hU,h⟩ := channel_centered_of_grh hGRH
  refine ⟨C,U,hC,hU,?_⟩
  intro c N D H width hN hcut hc hH hHN hw
  have hsmall (d : ℕ) (hd : d ∈ Icc 1 D) : d^3 ≤ N := by
    have hle := (mem_Icc.mp hd).2
    have hpow : d^3 ≤ D^3 := by gcongr
    exact hpow.trans hcut
  apply finite_main_error_le (population c N) D N (fun d => channelAPError C U c N d H width)
  · intro d hd
    exact population_reduced c N d (by have hh := (mem_Icc.mp hd).1; omega)
      (hsmall d hd) ((mem_Icc.mp hd).2.trans_lt hc)
  · intro d hd b hb
    haveI : NeZero d := ⟨by have hh := (mem_Icc.mp hd).1; omega⟩
    exact h c N d b H width hN (hsmall d hd) ((mem_Icc.mp hd).2.trans_lt hc) hb hH hHN hw

end Horizon.ChannelDistribution
