/- SPDX-License-Identifier: Apache-2.0
T264-C3b: complete channel signal, explicit finite budgets.
Candidate; not compiled in this environment. -/
import HorizonSingularLimit

open Finset Complex
open scoped BigOperators Classical
noncomputable section
namespace Horizon.CompleteMain
open Horizon.TwoChannels Horizon.ChannelMain Horizon.Ramanujan
open Horizon.Frequency Horizon.CompactWeight Horizon.ChannelDistribution
open Horizon.UniformSpectrum Horizon.SemiAggregation Horizon.RowBudget

def channelCorrelation (c : Channel) (X N D : ℕ) : ℂ :=
  ∑ r ∈ population c N, smoothedResidual D (scaledWeight X) (N-r)

def defectBudget (N : ℕ) : ℝ :=
  (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) * Real.log (N : ℝ)

def modelBudget (C U : ℝ) (c : Channel) (N D H : ℕ) (width : ℕ → ℕ) : ℝ :=
  ∑ d ∈ Icc 1 D, ‖moebiusWeight d‖ *
    (channelAPError C U c N d H width * ∑ b ∈ reducedNumerators d, ‖shiftedRow d N b‖)

def logBudget (D : ℕ) (U V : ℝ) : ℝ :=
  U * (Real.exp 6 * (D : ℝ) * (1+Real.log (D : ℝ))^2) +
    V * (Real.exp 6 * (1+Real.log (D : ℝ))^3)

/-- Algebraic assembly: an explicit finite model error and an explicit
singular tail imply a bound on the distance from the actual correlation. -/
theorem signal_complete_error (c : Channel) (X N D : ℕ)
    (hX : 0 < X) (hN : X ≤ N) (hN' : N ≤ 2*X)
    (E T : ℝ)
    (hmodel : ‖(∑ r ∈ population c N, fullModel D (N-r)) -
      ((population c N).card : ℂ) * Horizon.ChannelMain.truncatedSingular D N‖ ≤ E)
    (htail : ‖(singularSeries N : ℂ) - Horizon.ChannelMain.truncatedSingular D N‖ ≤ T) :
    ‖((Horizon.TwoChannels.residual singularSeries c N : ℝ) : ℂ) -
      channelCorrelation c X N D‖ ≤ E + mass c N * T + defectBudget N := by
  let M : ℂ := ∑ r ∈ population c N, fullModel D (N-r)
  let s : ℂ := Horizon.ChannelMain.truncatedSingular D N
  let m : ℂ := ((population c N).card : ℂ)
  let t : ℂ := (singularSeries N : ℂ)
  let P : ℂ := ∑ r ∈ population c N, primeDefect (N-r)
  have hdecomp : (signal c N : ℂ) - M = channelCorrelation c X N D - P :=
    signal_model_decomp c X N D hX hN hN'
  have hres : ((Horizon.TwoChannels.residual singularSeries c N : ℝ) : ℂ) =
      (signal c N : ℂ) - t*m := by
    simp only [Horizon.TwoChannels.residual, mass, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_natCast, t, m]
  have hidentity : ((Horizon.TwoChannels.residual singularSeries c N : ℝ) : ℂ) -
      channelCorrelation c X N D = (M-m*s) + m*(s-t) - P := by
    rw [hres]
    have hs : (signal c N : ℂ) = channelCorrelation c X N D - P + M :=
      (sub_eq_iff_eq_add).mp hdecomp
    rw [hs]
    ring
  have hP : ‖P‖ ≤ defectBudget N := by
    change ‖∑ r ∈ population c N, primeDefect (N-r)‖ ≤
      (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) * Real.log (N : ℝ)
    apply reflected_defect_l1 _ _ (by omega)
    intro r hr
    have hc : r ∈ central N := (mem_filter.mp hr).1
    have hi : (N+2)/3 ≤ r ∧ r ≤ 2*N/3 := mem_Icc.mp hc
    omega
  have hm : ‖m‖ = mass c N := by
    simp [m, mass]
  have hmt : ‖m*(s-t)‖ ≤ mass c N * T := by
    rw [norm_mul, hm, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left htail (by unfold mass; positivity)
  rw [hidentity]
  calc
    _ ≤ ‖(M-m*s) + m*(s-t)‖ + ‖P‖ := norm_sub_le _ _
    _ ≤ (‖M-m*s‖ + ‖m*(s-t)‖) + ‖P‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add hmodel hmt) hP

/-- Fully assembled finite main term, under PrimitiveGRH only.
All remaining analytic-size conversions are kept explicit in the budget. -/
theorem channel_complete_of_grh (hGRH : PrimitiveGRH) {eps : ℝ} (heps : 0 < eps) :
    ∃ C U K : ℝ, 0 < C ∧ 0 < U ∧ 0 < K ∧
      ∀ (c : Channel) (X N D H : ℕ) (width : ℕ → ℕ),
        0 < X → X ≤ N → N ≤ 2*X → Even N → 4 ≤ N →
        0 < D → D^3 ≤ N → D < (N+2)/3 → 0 < H → H ≤ N →
        (∀ p ∈ semiOuter N, 0 < width p ∧ width p ≤ N/p) →
        ‖((Horizon.TwoChannels.residual singularSeries c N : ℝ) : ℂ) -
          channelCorrelation c X N D‖ ≤
          modelBudget C U c N D H width +
          mass c N * (K * (N : ℝ)^eps / Real.sqrt D) + defectBudget N := by
  obtain ⟨C, U, hC, hU, hmain⟩ := channel_main_truncated_of_grh hGRH
  obtain ⟨K, hK, htail⟩ := Horizon.SingularLimit.singular_tail_complex heps
  refine ⟨C, U, K, hC, hU, hK, ?_⟩
  intro c X N D H width hX hXN hNX he hN hD hcut hc hH hHN hw
  exact signal_complete_error c X N D hX hXN hNX _ _
    (hmain c N D H width hN hcut hc hH hHN hw)
    (htail N D (by omega) he hD)

/-- Use the two-budget bound without a new distribution hypothesis: the
caller only has to bound the already explicit channelAPError numerically. -/
theorem channel_complete_log_of_grh (hGRH : PrimitiveGRH) {eps : ℝ} (heps : 0 < eps) :
    ∃ C U K : ℝ, 0 < C ∧ 0 < U ∧ 0 < K ∧
      ∀ (c : Channel) (X N D H : ℕ) (width : ℕ → ℕ) (A B : ℝ),
        0 < X → X ≤ N → N ≤ 2*X → Even N → 4 ≤ N →
        0 < D → D^3 ≤ N → D < (N+2)/3 → 0 < H → H ≤ N →
        (∀ p ∈ semiOuter N, 0 < width p ∧ width p ≤ N/p) →
        0 ≤ A → 0 ≤ B →
        (∀ d ∈ Icc 1 D, channelAPError C U c N d H width ≤ A + B/(d : ℝ)) →
        ‖((Horizon.TwoChannels.residual singularSeries c N : ℝ) : ℂ) -
          channelCorrelation c X N D‖ ≤
          logBudget D A B + mass c N * (K * (N : ℝ)^eps / Real.sqrt D) +
          defectBudget N := by
  obtain ⟨C, U, hC, hU, hdist⟩ := channel_centered_of_grh hGRH
  obtain ⟨K, hK, htail⟩ := Horizon.SingularLimit.singular_tail_complex heps
  refine ⟨C, U, K, hC, hU, hK, ?_⟩
  intro c X N D H width A B hX hXN hNX he hN hD hcut hc hH hHN hw hA hB hb
  have hsmall (d : ℕ) (hd : d ∈ Icc 1 D) : d^3 ≤ N := by
    have hle := (mem_Icc.mp hd).2
    have hpow : d^3 ≤ D^3 := by gcongr
    exact hpow.trans hcut
  have hmodel := finite_main_log_budgets (population c N) D N A B
    (by omega) hA hB
    (fun d hd => population_reduced c N d (by have := (mem_Icc.mp hd).1; omega)
      (hsmall d hd) ((mem_Icc.mp hd).2.trans_lt hc))
    (fun d hd b hbr => by
      haveI : NeZero d := ⟨by have := (mem_Icc.mp hd).1; omega⟩
      have h := hdist c N d b H width hN (hsmall d hd)
        ((mem_Icc.mp hd).2.trans_lt hc) hbr hH hHN hw
      exact h.trans (hb d hd))
  exact signal_complete_error c X N D hX hXN hNX _ _ hmodel
    (htail N D (by omega) he hD)

/-- Threshold transfer, with explicit error budget and no asymptotic claims. -/
theorem large_residual_to_correlation (c : Channel) (X N D : ℕ)
    (lam E : ℝ)
    (hE : ‖((Horizon.TwoChannels.residual singularSeries c N : ℝ) : ℂ) -
      channelCorrelation c X N D‖ ≤ E)
    (hlarge : lam ≤ |Horizon.TwoChannels.residual singularSeries c N|) :
    lam - E ≤ ‖channelCorrelation c X N D‖ := by
  let a : ℂ := ((Horizon.TwoChannels.residual singularSeries c N : ℝ) : ℂ)
  let b := channelCorrelation c X N D
  have h : ‖a‖ ≤ ‖a-b‖ + ‖b‖ := by
    calc
      ‖a‖ = ‖(a-b)+b‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have ha : lam ≤ ‖a‖ := by
    simpa only [a, Complex.norm_real, Real.norm_eq_abs] using hlarge
  change ‖a-b‖ ≤ E at hE
  change lam - E ≤ ‖b‖
  linarith

end Horizon.CompleteMain
