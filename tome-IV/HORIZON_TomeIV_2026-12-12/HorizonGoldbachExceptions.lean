/- SPDX-License-Identifier: Apache-2.0
T265-E. Ordinary binary Goldbach exceptions, independent of the two channels.
PNT from Mathlib's WeakPNT; no new external premise. Candidate, not compiled here.
-/
import HorizonPracharRestricted
import Mathlib.NumberTheory.LSeries.WeakPNT

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section
namespace Horizon.GoldbachExceptions
open Horizon.TwoChannels Horizon.UniformSpectrum Horizon.PracharBridge
open Horizon.PublishedStructure

/-- The ordinary binary Goldbach exception predicate (including small even
    numbers; the asymptotic dyadic conclusion excludes them eventually). -/
def GoldbachException (N : ℕ) : Prop :=
  Even N ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N

def exceptions (X : ℕ) : Finset ℕ :=
  (Ioc X (2*X)).filter GoldbachException

/-- Only the ordinary prime channel is needed for inclusion of exceptions. -/
theorem prime_signal_zero (N : ℕ) (hN : GoldbachException N) :
    signal Channel.prime N = 0 := by
  unfold signal
  apply Finset.sum_eq_zero
  intro p hp
  have hm : p ∈ central N ∧ p.Prime := by
    simpa [population, eligible] using hp
  have hpN : p ≤ N := by
    have hh := (mem_Icc.mp (show p ∈ Icc ((N+2)/3) ((2*N)/3) from hm.1)).2
    omega
  have hnot : ¬ (N-p).Prime := by
    intro hq
    exact hN.2 ⟨p,N-p,hm.2,hq,by omega⟩
  simp [Horizon.TwoChannels.theta,hnot]

/-- The half-open real PNT window is contained in the exact closed integer
    central window. This avoids any endpoint loss. -/
theorem central_theta_lower (N : ℕ) :
    Chebyshev.theta (2*(N:ℝ)/3) - Chebyshev.theta ((N:ℝ)/3) ≤
      ∑ p ∈ population Channel.prime N, Real.log (p:ℝ) := by
  let lo : Finset ℕ := (Ioc 0 ⌊(N:ℝ)/3⌋₊).filter Nat.Prime
  let hi : Finset ℕ := (Ioc 0 ⌊2*(N:ℝ)/3⌋₊).filter Nat.Prime
  have hlohi : lo ⊆ hi := by
    intro p hp
    have hh := mem_filter.mp hp
    have hfloor : ⌊(N:ℝ)/3⌋₊ ≤ ⌊2*(N:ℝ)/3⌋₊ :=
      Nat.floor_mono (show (N:ℝ)/3 ≤ 2*(N:ℝ)/3 by linarith [show (0:ℝ) ≤ N by positivity])
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hh.1).1,
      (mem_Ioc.mp hh.1).2.trans hfloor⟩,hh.2⟩
  have hsub : hi \ lo ⊆ population Channel.prime N := by
    intro p hp
    obtain ⟨hhi,hlo⟩ := mem_sdiff.mp hp
    obtain ⟨hpint,hprime⟩ := mem_filter.mp hhi
    obtain ⟨hp0,hpu⟩ := mem_Ioc.mp hpint
    have hpl : ⌊(N:ℝ)/3⌋₊ < p := by
      by_contra hn
      exact hlo (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp0,le_of_not_gt hn⟩,hprime⟩)
    have huR : (p:ℝ) ≤ 2*(N:ℝ)/3 :=
      (show (p:ℝ) ≤ ((⌊2*(N:ℝ)/3⌋₊:ℕ):ℝ) by exact_mod_cast hpu).trans
        (Nat.floor_le (by positivity))
    have hlR : (N:ℝ)/3 < (p:ℝ) := Nat.lt_of_floor_lt hpl
    have hu : 3*p ≤ 2*N := by
      exact_mod_cast (show 3*(p:ℝ) ≤ 2*(N:ℝ) by linarith)
    have hl : N ≤ 3*p := by
      exact_mod_cast (show (N:ℝ) ≤ 3*(p:ℝ) by linarith)
    have hc : p ∈ central N := by
      unfold central
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    simpa [population,eligible] using (show p ∈ central N ∧ p.Prime from ⟨hc,hprime⟩)
  have hs := Finset.sum_sdiff (f := fun p : ℕ => Real.log (p:ℝ)) hlohi
  have hbound : (∑ p ∈ hi \ lo, Real.log (p:ℝ)) ≤
      ∑ p ∈ population Channel.prime N, Real.log (p:ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p)
  have hloe : Chebyshev.theta ((N:ℝ)/3) = ∑ p ∈ lo, Real.log (p:ℝ) := by
    unfold Chebyshev.theta
    apply sum_congr
    · ext p; simp [lo]
    · intro p hp; rfl
  have hhie : Chebyshev.theta (2*(N:ℝ)/3) = ∑ p ∈ hi, Real.log (p:ℝ) := by
    unfold Chebyshev.theta
    apply sum_congr
    · ext p; simp [hi]
    · intro p hp; rfl
  rw [hloe,hhie]
  linarith only [hs,hbound]

/-- PNT supplies a positive central weighted mass, unconditionally. -/
theorem eventually_central_theta : ∀ᶠ N : ℕ in atTop,
    (N:ℝ)/4 ≤ ∑ p ∈ population Channel.prime N, Real.log (p:ℝ) := by
  have ht1 : Tendsto (fun N : ℕ => (1/3:ℝ)*(N:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)
  have ht2 : Tendsto (fun N : ℕ => (2/3:ℝ)*(N:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)
  have hhi := (tendsto_order.1 Chebyshev.tendsto_theta_div_atTop).2 (21/20:ℝ) (by norm_num)
  have hlo := (tendsto_order.1 Chebyshev.tendsto_theta_div_atTop).1 (19/20:ℝ) (by norm_num)
  filter_upwards [ht1.eventually hhi,ht2.eventually hlo,eventually_ge_atTop (2:ℕ)] with N h1 h2 hN
  change Chebyshev.theta ((1/3:ℝ)*(N:ℝ))/((1/3:ℝ)*(N:ℝ)) < 21/20 at h1
  change 19/20 < Chebyshev.theta ((2/3:ℝ)*(N:ℝ))/((2/3:ℝ)*(N:ℝ)) at h2
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hu := (div_lt_iff₀ (show 0 < (1/3:ℝ)*(N:ℝ) by positivity)).mp h1
  have hl := (lt_div_iff₀ (show 0 < (2/3:ℝ)*(N:ℝ) by positivity)).mp h2
  rw [show (1/3:ℝ)*(N:ℝ) = (N:ℝ)/3 by ring] at hu
  rw [show (2/3:ℝ)*(N:ℝ) = 2*(N:ℝ)/3 by ring] at hl
  have hb := central_theta_lower N
  linarith only [hu,hl,hb,hN0]

/-- Upper bound each logarithm by log N, hence a lower bound on the count. -/
theorem central_theta_upper (N : ℕ) :
    (∑ p ∈ population Channel.prime N, Real.log (p:ℝ)) ≤
      mass Channel.prime N * Real.log (N:ℝ) := by
  calc
    _ ≤ ∑ _p ∈ population Channel.prime N, Real.log (N:ℝ) := by
      apply sum_le_sum
      intro p hp
      have hm : p ∈ central N ∧ p.Prime := by simpa [population,eligible] using hp
      have hb := (mem_Icc.mp (show p ∈ Icc ((N+2)/3) ((2*N)/3) from hm.1)).2
      exact Real.log_le_log (by exact_mod_cast hm.2.pos)
        (show (p:ℝ) ≤ (N:ℝ) by exact_mod_cast (show p ≤ N by omega))
    _ = _ := by simp [mass,nsmul_eq_mul]

theorem eventually_prime_mass_lower : ∀ᶠ N : ℕ in atTop,
    (N:ℝ)/(4*Real.log (N:ℝ)) ≤ mass Channel.prime N := by
  filter_upwards [eventually_central_theta,eventually_ge_atTop (2:ℕ)] with N hl hN
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  apply (div_le_iff₀ (show 0 < 4*Real.log (N:ℝ) by positivity)).2
  have hb := hl.trans (central_theta_upper N)
  linarith only [hb]

/-- For A>1 the threshold is eventually smaller than the central prime mass. -/
theorem eventually_exception_subset (A : ℝ) (hA : 1 < A) :
    ∀ᶠ X : ℕ in atTop, exceptions X ⊆ bad singularSeries A Channel.prime X := by
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp eventually_prime_mass_lower
  have hlogtop : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp := (tendsto_rpow_atTop (show 0 < A-1 by linarith)).comp hlogtop
  have hpow : ∀ᶠ X : ℕ in atTop, (8:ℝ) < (Real.log (X:ℝ))^(A-1) :=
    hp.eventually (eventually_gt_atTop 8)
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop (2:ℕ),hpow] with X hX₀ hX hlarge
  intro N hN
  obtain ⟨hinterval,hexc⟩ := mem_filter.mp hN
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hinterval
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hxr : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hnr : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlx : 0 < Real.log (X:ℝ) := Real.log_pos hxr
  have hln : 0 < Real.log (N:ℝ) := Real.log_pos hnr
  have hlogN : Real.log (N:ℝ) ≤ 2*Real.log (X:ℝ) := by
    have hh := Real.log_le_log hn (show (N:ℝ) ≤ 2*(X:ℝ) by exact_mod_cast hhi)
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hx.ne'] at hh
    have hh2 := Real.log_le_log (by norm_num : (0:ℝ)<2)
      (show (2:ℝ) ≤ X by exact_mod_cast hX)
    linarith
  have hmass := hN₀ N (by omega)
  have hmass' : (X:ℝ)/(8*Real.log (X:ℝ)) ≤ mass Channel.prime N := by
    apply le_trans _ hmass
    apply (div_le_div_iff₀ (by positivity : 0 < 8*Real.log (X:ℝ))
      (by positivity : 0 < 4*Real.log (N:ℝ))).2
    have hxn : (X:ℝ) ≤ N := by exact_mod_cast hlo.le
    calc
      _ ≤ (X:ℝ)*(8*Real.log (X:ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hx.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hxn (by positivity)
  have hpow' : 8*Real.log (X:ℝ) < (Real.log (X:ℝ))^A := by
    have hh := mul_lt_mul_of_pos_right hlarge hlx
    calc
      8*Real.log (X:ℝ) < (Real.log (X:ℝ))^(A-1)*Real.log (X:ℝ) := hh
      _ = (Real.log (X:ℝ))^(A-1)*(Real.log (X:ℝ))^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hlx,show A-1+1=A by ring]
  have hthreshold : (X:ℝ)/(Real.log (X:ℝ))^A < mass Channel.prime N := by
    apply lt_of_lt_of_le _ hmass'
    exact div_lt_div_of_pos_left hx (by positivity) hpow'
  have hm0 : 0 ≤ mass Channel.prime N := by unfold mass; positivity
  have hsing := singularSeries_ge_one N
  have hprod : mass Channel.prime N ≤ singularSeries N * mass Channel.prime N := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsing hm0
  have hprod0 : 0 ≤ singularSeries N * mass Channel.prime N := hm0.trans hprod
  have hres : |Horizon.TwoChannels.residual singularSeries Channel.prime N| = singularSeries N * mass Channel.prime N := by
    rw [Horizon.TwoChannels.residual,prime_signal_zero N hexc,zero_sub,abs_neg,abs_of_nonneg hprod0]
  unfold bad
  exact mem_filter.mpr ⟨hinterval,hexc.1,by rw [hres]; exact hthreshold.trans_le hprod⟩

/-- The historical two-channel quantitative target implies the ordinary
    dyadic Goldbach exceptional-set bound. No analytic premise is added. -/
theorem dyadic_of_target (ht : QuantitativeTarget singularSeries) :
    ∀ β : ℝ, 0 < β → β < 1/5 →
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        ((exceptions X).card:ℝ) ≤ C*Real.sqrt (X:ℝ)*Real.exp (-(Real.log (X:ℝ))^β) := by
  intro β hβ hb
  obtain ⟨C,hC,Y,hY⟩ := ht 2 β (by norm_num) hβ hb
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (eventually_exception_subset 2 (by norm_num))
  refine ⟨C,hC,max Y Z,?_⟩
  intro X hX
  have hsub : exceptions X ⊆ badBoth singularSeries 2 X := by
    intro N hn
    unfold badBoth
    exact mem_union.mpr (Or.inl (hZ X ((le_max_right Y Z).trans hX) hn))
  have hcard : ((exceptions X).card:ℝ) ≤ ((badBoth singularSeries 2 X).card:ℝ) := by
    exact_mod_cast card_le_card hsub
  exact hcard.trans (hY X ((le_max_left Y Z).trans hX))

/-- Final external-input statement for ordinary binary Goldbach exceptions. -/
theorem dyadic_goldbach_of_published_inputs
    (hGRH : PrimitiveGRH) (hp : PracharIntegralRestricted)
    (hb : BSGTwoSet) (hs : SandersProperGAP) :
    ∀ β : ℝ, 0 < β → β < 1/5 →
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        ((exceptions X).card:ℝ) ≤ C*Real.sqrt (X:ℝ)*Real.exp (-(Real.log (X:ℝ))^β) :=
  dyadic_of_target (quantitative_of_restricted_published_inputs hGRH hp hb hs)

end Horizon.GoldbachExceptions
