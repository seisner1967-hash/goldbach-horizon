import HorizonJalon
open Complex Real
/-- Audit : la redéfinition de `wave` coïncide partout avec la définition amont `phase ((k:ℝ)*a/d)`. -/
theorem audit_wave_eq_upstream (d a k : ℕ) :
    Horizon.Fourier.wave d a k = Complex.exp (2 * π * I * (((k : ℝ) * a / d : ℝ) : ℂ)) := by
  by_cases hd : d = 0
  · subst hd; simp [Horizon.Fourier.wave]
  · haveI : NeZero d := ⟨hd⟩
    rw [Horizon.Fourier.wave_std, show ((a : ZMod d) * (k : ZMod d)) = (((a * k : ℕ) : ℤ) : ZMod d) by push_cast; ring,
      ZMod.stdAddChar_coe]
    congr 1; push_cast; field_simp
#print axioms audit_wave_eq_upstream
#print axioms Horizon.Fourier.wave_std
#print axioms Horizon.Fourier.norm_wave
#print axioms Horizon.Fourier.wave_orthogonal
#print axioms Horizon.Fourier.finite_parseval
#print axioms Horizon.Fourier.convolution_bessel
#print axioms Horizon.Fourier.reindex
#print axioms Horizon.Fourier.reflected_energy
#print axioms Horizon.Fourier.entry
#print axioms Horizon.Fourier.reflected_square_any
#print axioms Horizon.Ramanujan.frequency_gcd
#print axioms Horizon.Ramanujan.frequency_injective
#print axioms Horizon.Ramanujan.indexed_parseval
#print axioms Horizon.Ramanujan.divisor_pair_parseval
#print axioms Horizon.TwoChannels.twinLoss_nonneg
#print axioms Horizon.TwoChannels.twinLoss_le
#print axioms Horizon.TwoChannels.twinLoss_summable
#print axioms Horizon.TwoChannels.twin_factors_multipliable
#print axioms Horizon.TwoChannels.allFactor_nonneg
#print axioms Horizon.TwoChannels.allFactor_le_twin
#print axioms Horizon.TwoChannels.allFactor_telescopes
#print axioms Horizon.TwoChannels.twin_partial_ge_half
#print axioms Horizon.TwoChannels.twin_hasProd
#print axioms Horizon.TwoChannels.twinConstant_ge_half
#print axioms Horizon.TwoChannels.singularSeries_ge_one
#print axioms Horizon.TwoChannels.signed_residual_identity
#print axioms Horizon.TwoChannels.badBoth_card_le
