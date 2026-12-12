/- SPDX-License-Identifier: Apache-2.0
T265-A3, corollaire d'audit (contre-audit du 11/12/2026).
Non-vacuité de `eventually_main` : la coupure arrondie de T265-A2
(`eventually_fourth_cutoff`) satisfait toutes ses hypothèses, y compris
D·L^B ≤ Z (partie entière). On obtient donc, pour X assez grand, une coupure
D unique servant à la fois au critère de queue et à `hmain`. -/
import HorizonMainThreshold

open Filter

namespace Horizon.MainThreshold.Audit
open Horizon.GlobalConversion Horizon.LocalConversion Horizon.TwoChannels Horizon.CompleteMain

theorem eventually_main_cutoff (hGRH : Horizon.UniformSpectrum.PrimitiveGRH) (A B k : ℕ)
    (hk : A+5 ≤ k) (hb : A+k+5 ≤ B) :
    ∀ᶠ X : ℕ in atTop, ∃ D : ℕ, ∃ Z : ℝ,
      1 ≤ D ∧ D^4 ≤ X ∧ Z^4 = (X:ℝ) ∧ 4*(D:ℝ) ≤ Real.sqrt X ∧ tailCriterion X D ∧
      ∀ (c : Channel) (N : ℕ), X ≤ N → N ≤ 2*X → Even N →
        ‖((Horizon.TwoChannels.residual singularSeries c N : ℝ):ℂ) - channelCorrelation c X N D‖ ≤
          ((X:ℝ)/(logScale X)^A)/4 := by
  filter_upwards [eventually_fourth_cutoff B, eventually_main hGRH A B k hk hb] with X hcut hmain
  obtain ⟨D, Z, hDdef, hd, hz, hz4, hD4, hdZ, hlow, h4, htail⟩ := hcut
  have hX1 : (1:ℝ) ≤ X := by rw [← hz4]; exact one_le_pow₀ hz
  have hL : 1 ≤ logScale X := by
    unfold logScale
    have := Real.log_nonneg (show (1:ℝ) ≤ 6*(X:ℝ) by linarith)
    linarith
  have hLB : 0 < (logScale X)^B := pow_pos (by linarith) B
  have hup : (D:ℝ)*(logScale X)^B ≤ Z := by
    have hf : (D:ℝ) ≤ Z/(logScale X)^B := by
      rw [hDdef]; exact Nat.floor_le (div_nonneg (by linarith) hLB.le)
    exact (le_div_iff₀ hLB).1 hf
  exact ⟨D, Z, hd, hD4, hz4, h4, htail, hmain D Z hd hD4 hz hz4 hup hlow h4⟩

end Horizon.MainThreshold.Audit
