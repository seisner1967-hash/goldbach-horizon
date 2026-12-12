/- SPDX-License-Identifier: Apache-2.0
T264-D3: local reflection with the actual compact residual and historical populations. Candidate. -/
import HorizonGridFreeze

open Finset Complex
open scoped BigOperators Classical
noncomputable section
namespace Horizon.CompactReflection
open Horizon.TwoChannels Horizon.Frequency Horizon.Fourier Horizon.Prachar Horizon.Ramanujan
open Horizon.CompactWeight Horizon.PopulationFreeze Horizon.WindowEnergy Horizon.GridFreeze
open Horizon.CompleteMain Horizon.Global

/-- The scaled weight meets the Abel variation condition with one universal c. -/
theorem scaledWeight_local_step : ∃ c : ℝ, 0 ≤ c ∧ ∀ (X q H n : ℕ),
    0 < q → 0 < H → 100*(q*(2*H)) ≤ X →
    ‖scaledWeight X n-scaledWeight X (n+q)‖ ≤ c/((2*H : ℕ):ℝ) := by
  obtain ⟨K,hK⟩ := scaledWeight_step
  refine ⟨(K:ℝ)/100,by positivity,?_⟩
  intro X q H n hq hH hs
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hs
  have hX : (0:ℝ) < X := by exact_mod_cast hx
  have ht : (0:ℝ) < ((2*H : ℕ):ℝ) := by positivity
  have hs' : (100:ℝ)*((q:ℝ)*((2*H : ℕ):ℝ)) ≤ (X:ℝ) := by exact_mod_cast hs
  have hd : (q:ℝ)/(X:ℝ) ≤ (1/100:ℝ)/((2*H : ℕ):ℝ) := by
    apply (div_le_div_iff₀ hX ht).2
    linarith only [hs']
  calc
    _ ≤ (K:ℝ)*(q:ℝ)/(X:ℝ) := hK X n q hx
    _ = (K:ℝ)*((q:ℝ)/(X:ℝ)) := by ring
    _ ≤ (K:ℝ)*((1/100:ℝ)/((2*H : ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

theorem reflected_compact_energy (hp : PracharReducedPrefix) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∀ (X a q H R D : ℕ) (δ : ℝ)
        (K : Finset ℕ) (h : ℕ → ℂ),
      0 < q → 0 < H → 0 < R → R*R ≤ 2*H →
      100*(q*(2*H)) ≤ X → a ≤ 2*X → 1 ≤ D →
      0 ≤ δ → (∀ m : ℕ, 0 < m → m ≤ q*R → delta m D ≤ δ) →
      (∀ r ∈ K, 0 < r ∧ r+q*H ≤ a) →
      (R : ℝ)^2*((H : ℝ)^2*∑ k ∈ range H,
        ‖corr K (smoothedResidual D (scaledWeight X)) h (a+q*k)‖^2) ≤
      reflectionBudget C δ c X D R H * ((H : ℝ)*∑ r ∈ K, ‖h r‖^2) := by
  obtain ⟨C,hC,he⟩ := reflected_energy_of_prachar hp
  obtain ⟨c,hc,hs⟩ := scaledWeight_local_step
  refine ⟨C,c,hC,hc,?_⟩
  intro X a q H R D δ K h hq hH hR hRR hsmall ha hD hδ htail hK
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hsmall
  apply he X a q H R D δ c K (scaledWeight X) h hq hH hR hRR hsmall ha hD hδ htail hc
    (fun n hn => scaledWeight_zero X n hx hn) (fun x _ => scaledWeight_norm_le X _) _ hK
  intro x hx' j hj
  have heq : x+q*(j+1) = (x+q*j)+q := by ring
  rw [heq]
  exact hs X q H (x+q*j) hq hH hsmall

/-- The historical central window automatically fits the reflected support. -/
theorem population_reflection_support (c : Channel) (X a q H : ℕ)
    (hX : 0 < X) (ha : X ≤ a) (hs : 100*(q*(2*H)) ≤ X) :
    ∀ r ∈ population c a, 0 < r ∧ r+q*H ≤ a := by
  intro r hr
  obtain ⟨hl,hu⟩ := mem_Icc.mp ((mem_filter.mp hr).1 : r ∈ central a)
  have he : q*(2*H) = 2*(q*H) := by ring
  rw [he] at hs
  change (a+2)/3 ≤ r at hl
  change r ≤ 2*a/3 at hu
  omega

/-- Rarity on a short progression, with the moving historical population.
    The scalar freeze budget uses its whole span qH and a separate cube scale T. -/
theorem moving_progression_bad_count (hp : PracharReducedPrefix) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∀ (X a q H R D T : ℕ) (δ lam : ℝ)
        (ch : Channel) (B : Finset ℕ),
      0 < q → 0 < H → 0 < R → R*R ≤ 2*H →
      100*(q*(2*H)) ≤ X → X ≤ a → a ≤ 2*X → 1 ≤ D →
      0 < T → T^3 ≤ X → 0 ≤ δ →
      (∀ m : ℕ, 0 < m → m ≤ q*R → delta m D ≤ δ) →
      0 ≤ lam → B ⊆ range H → (∀ k ∈ B, a+q*k ≤ 2*X) →
      (∀ k ∈ B, lam ≤ |Horizon.TwoChannels.residual singularSeries ch (a+q*k)|) →
      (∀ k ∈ B, ‖((Horizon.TwoChannels.residual singularSeries ch (a+q*k) : ℝ) : ℂ) -
        channelCorrelation ch X (a+q*k) D‖ ≤ lam/4) →
      globalBudget D (2*X+1)*(changeBudget X (q*H) T : ℝ) ≤ (lam/4)^2 →
      (R:ℝ)^2*((H:ℝ)^2*((B.card:ℝ)*(lam/2)^2)) ≤
        reflectionBudget C δ c X D R H*((H:ℝ)*mass ch a) := by
  obtain ⟨C,c,hC,hc,he⟩ := reflected_compact_energy hp
  refine ⟨C,c,hC,hc,?_⟩
  intro X a q H R D T δ lam ch B hq hH hR hRR hsmall ha ha' hD hT hT3 hδ htail hlam hB hN hlarge hmain hbudget
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hsmall
  let f := smoothedResidual D (scaledWeight X)
  let K := population ch a
  have hsupport : ∀ r ∈ K, 0 < r ∧ r+q*H ≤ a := population_reflection_support ch X a q H hx ha hsmall
  have henergy := he X a q H R D δ K (fun _ => 1) hq hH hR hRR hsmall ha' hD hδ htail hsupport
  have hbad : ∀ k ∈ B, lam/2 ≤ ‖corr K f (fun _ => 1) (a+q*k)‖ := by
    intro k hk
    let n := a+q*k
    have hkn : k ≤ H := (mem_range.mp (hB hk)).le
    have hspan : n-a ≤ q*H := by
      dsimp only [n]
      have hm := Nat.mul_le_mul_left q hkn
      omega
    have han : a ≤ n := by dsimp [n]; omega
    have hchange := changed_le_budget ch X a n (q*H) T han (hN k hk) hspan hT (hT3.trans ha)
    have hsq := freeze_population_sq ch X D a n hD ha' (hN k hk)
    have hb : globalBudget D (2*X+1)*((changed ch a n).card:ℝ) ≤ (lam/4)^2 :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hchange) (globalBudget_nonneg X D hD)).trans hbudget
    have hf := hsq.trans hb
    rw [indicator_corr ch X n D a ha'] at hf
    have ht := frozen_real_threshold (Horizon.TwoChannels.residual singularSeries ch n)
      (channelCorrelation ch X n D) (∑ r ∈ population ch a, f (n-r)) lam (lam/4) (lam/4)
      (by positivity) (hlarge k hk) (hmain k hk) hf
    have ht' : lam/2 ≤ |(corr K f (fun _ => 1) n).re| := by
      simpa [corr,K,show lam-lam/4-lam/4=lam/2 by ring] using ht
    exact ht'.trans (Complex.abs_re_le_norm _)
  have hh := reflected_bad_count K B f (fun _ => 1) a q H R (lam/2) _ (by positivity) hB hbad henergy
  simpa [K,mass,nsmul_eq_mul] using hh

end Horizon.CompactReflection
