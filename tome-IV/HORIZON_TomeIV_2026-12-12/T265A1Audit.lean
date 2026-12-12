/- SPDX-License-Identifier: Apache-2.0
T265-A1, corollaire d'audit (contre-audit du 11/12/2026).
Ingrédient générique des conversions « pour X assez grand » de T265-A :
toute constante fois une puissance de L = 1 + log(6x) est finalement ≤ x.
Avec C = C18^8 et n = 72B, c'est la forme finale du critère de queue. -/
import HorizonLocalConversion

open Filter Real

namespace Horizon.LocalConversion.Audit

theorem eventually_logpow_le (C : ℝ) (n : ℕ) :
    ∀ᶠ x : ℝ in atTop, C * (1 + Real.log (6*x))^n ≤ x := by
  have hε : (0:ℝ) < 1/((|C|+1)*2^n) := by positivity
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := n)).def hε
  have h2 : ∀ᶠ x : ℝ in atTop, 6 * Real.exp 1 ≤ x := eventually_ge_atTop _
  filter_upwards [h1, h2] with x hx hx6
  have he : (1:ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1:ℝ); linarith
  have hx1 : (1:ℝ) ≤ x := by nlinarith
  have hxpos : (0:ℝ) < x := by linarith
  have hlogx : Real.log 6 + 1 ≤ Real.log x := by
    have h := Real.log_le_log (by positivity) hx6
    rwa [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at h
  have hlog6x : Real.log (6*x) = Real.log 6 + Real.log x :=
    Real.log_mul (by norm_num) hxpos.ne'
  have hlnn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hbase0 : 0 ≤ 1 + Real.log (6*x) := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 6*x by linarith); linarith
  have hbase : 1 + Real.log (6*x) ≤ 2 * Real.log x := by rw [hlog6x]; linarith
  have hpow : (1 + Real.log (6*x))^n ≤ 2^n * (Real.log x)^n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hbase0 hbase n
  have hsmall : (Real.log x)^n ≤ 1/((|C|+1)*2^n) * x := by
    have hn : 0 ≤ (Real.log x)^n := pow_nonneg hlnn n
    simpa [Real.norm_eq_abs, abs_of_nonneg hn, abs_of_nonneg hlnn, abs_of_pos hxpos] using hx
  have h2n : (0:ℝ) < 2^n := by positivity
  calc
    C * (1 + Real.log (6*x))^n ≤ |C| * (1 + Real.log (6*x))^n :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hbase0 n)
    _ ≤ |C| * (2^n * (1/((|C|+1)*2^n) * x)) := by
      gcongr
      exact hpow.trans (mul_le_mul_of_nonneg_left hsmall h2n.le)
    _ = (|C| / (|C|+1)) * x := by field_simp
    _ ≤ 1 * x := by
      gcongr
      rw [div_le_one (by positivity)]; linarith
    _ = x := one_mul x

end Horizon.LocalConversion.Audit
