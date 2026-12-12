/- SPDX-License-Identifier: Apache-2.0
T264-D2: finite population variation and quadratic freezing. Candidate. -/
import T264D1Audit

open Finset Complex
open scoped BigOperators Classical
noncomputable section
namespace Horizon.PopulationFreeze
open Horizon.TwoChannels Horizon.Global Horizon.Frequency Horizon.Fourier
open Horizon.UniformSpectrum Horizon.CompleteMain Horizon.EnergyAssembly.Audit Horizon.CompactWeight

def boundary (N0 N : ℕ) : Finset ℕ :=
  Icc ((N0+2)/3) ((N+2)/3) ∪ Icc (2*N0/3) (2*N/3)

def crossingFactors (N0 N : ℕ) : Finset ℕ :=
  (range (N+1)).filter (fun p => N0 < p^3 ∧ p^3 ≤ N)

def changed (c : Channel) (N0 N : ℕ) : Finset ℕ :=
  (population c N0 \ population c N) ∪ (population c N \ population c N0)

theorem boundary_card (N0 N : ℕ) (h : N0 ≤ N) :
    (boundary N0 N).card ≤ 2*(N-N0+1) := by
  unfold boundary
  apply (card_union_le _ _).trans
  simp only [Nat.card_Icc]
  omega

theorem central_change (N0 N r : ℕ) (h : N0 ≤ N)
    (hr : (r ∈ central N0 ∧ r ∉ central N) ∨ (r ∈ central N ∧ r ∉ central N0)) :
    r ∈ boundary N0 N := by
  simp only [central, boundary, mem_union, mem_Icc] at *
  omega

theorem crossing_lower (N0 N R p : ℕ) (hR : R^3 ≤ N0)
    (hp : p ∈ crossingFactors N0 N) : R ≤ p := by
  have hh := (mem_filter.mp hp).2.1
  by_contra! h
  have hpow : p^3 ≤ R^3 := by gcongr
  omega

/-- Cubes of distinct integers ≥ R are separated by at least R². -/
theorem cube_spacing (R p q : ℕ) (hp : R ≤ p) (hpq : p ≤ q) :
    (q-p)*R^2 ≤ q^3-p^3 := by
  have h1 : R^2 ≤ p^2 := by gcongr
  have h2 := Nat.mul_le_mul_left (q-p) h1
  have he : q = p+(q-p) := by omega
  have h3 : p^3+(q-p)*p^2 ≤ q^3 := by
    calc
      _ ≤ (p+(q-p))^3 := by
        nlinarith only [Nat.zero_le (p*(q-p)^2), Nat.zero_le ((q-p)^3), Nat.zero_le ((q-p)*p^2)]
      _ = q^3 := by rw [← he]
  omega

theorem crossing_card (N0 N R : ℕ) (hR : 0 < R) (hR3 : R^3 ≤ N0) :
    (crossingFactors N0 N).card ≤ (N-N0)/R^2+1 := by
  let A := crossingFactors N0 N
  by_cases ha : A.Nonempty
  · let m := A.min' ha
    have hm : m ∈ A := A.min'_mem ha
    have hmR := crossing_lower N0 N R m hR3 hm
    have hsub : A ⊆ Icc m (m+(N-N0)/R^2) := by
      intro p hp
      have hmp : m ≤ p := A.min'_le p hp
      have hsp := cube_spacing R m p hmR hmp
      have hm3 := (mem_filter.mp (show m ∈ crossingFactors N0 N from hm)).2.1
      have hp3 := (mem_filter.mp (show p ∈ crossingFactors N0 N from hp)).2.2
      have hle : (p-m)*R^2 ≤ N-N0 := by omega
      have hd := (Nat.le_div_iff_mul_le (by positivity : 0 < R^2)).mpr hle
      exact mem_Icc.mpr ⟨hmp,by omega⟩
    exact (card_le_card hsub).trans (by simp only [Nat.card_Icc]; generalize (N-N0)/R^2 = k; omega)
  · have he : A = ∅ := by
      ext p
      simp only [notMem_empty,iff_false]
      intro hp
      exact ha ⟨p,hp⟩
    change A.card ≤ _
    simp [he]

/-- A lost rough semiprime has a small factor whose cube crosses the threshold. -/
theorem lost_rough_factor (N0 N r : ℕ) (h : N0 ≤ N)
    (hr : roughSemi N0 r) (hn : ¬ roughSemi N r) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ N0 < p^3 ∧ p^3 ≤ N ∧ p*q = r := by
  obtain ⟨p,q,hp,hq,hpq,hp0,hq0,he⟩ := hr
  refine ⟨p,q,hp,hq,hpq,hp0,?_,he⟩
  by_contra! hpN
  have hpow : p^3 ≤ q^3 := by gcongr
  exact hn ⟨p,q,hp,hq,hpq,hpN,by omega,he⟩

theorem rough_mono (N0 N r : ℕ) (h : N0 ≤ N) (hr : roughSemi N r) :
    roughSemi N0 r := by
  obtain ⟨p,q,hp,hq,hpq,hpN,hqN,he⟩ := hr
  exact ⟨p,q,hp,hq,hpq,by omega,by omega,he⟩

def crossingProducts (X N0 N R : ℕ) : Finset ℕ :=
  ((crossingFactors N0 N) ×ˢ range (2*X/R+1)).image (fun z => z.1*z.2)

theorem changed_prime_subset (N0 N : ℕ) (h : N0 ≤ N) :
    changed .prime N0 N ⊆ boundary N0 N := by
  intro r hr
  simp only [changed, mem_union, mem_sdiff, population, mem_filter, eligible] at hr
  apply central_change N0 N r h
  tauto

theorem changed_semi_subset (X N0 N R : ℕ) (h : N0 ≤ N) (hX : N ≤ 2*X)
    (hR : 0 < R) (hR3 : R^3 ≤ N0) :
    changed .semi N0 N ⊆ boundary N0 N ∪ crossingProducts X N0 N R := by
  intro r hr
  simp only [changed, mem_union, mem_sdiff, population, mem_filter, eligible] at hr
  rw [mem_union]
  by_cases hc : r ∈ central N0 ∧ r ∈ central N
  · have he : roughSemi N0 r ∧ ¬ roughSemi N r := by
      rcases hr with hh | hh
      · exact ⟨hh.1.2,fun hs => hh.2 ⟨hc.2,hs⟩⟩
      · exact False.elim (hh.2 ⟨hc.1,rough_mono N0 N r h hh.1.2⟩)
    obtain ⟨p,q,hp,hq,hpq,hp0,hpN,heq⟩ := lost_rough_factor N0 N r h he.1 he.2
    have hrle := (mem_Icc.mp hc.1).2
    have hpr : p ≤ r := by
      rw [← heq]
      simpa using Nat.mul_le_mul_left p hq.one_le
    have hpc : p ∈ crossingFactors N0 N :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),hp0,hpN⟩
    have hpR := crossing_lower N0 N R p hR3 hpc
    have hqR : q*R ≤ 2*X := by
      calc
        q*R ≤ q*p := Nat.mul_le_mul_left q hpR
        _ = r := by rw [Nat.mul_comm,heq]
        _ ≤ 2*X := by omega
    have hqd := (Nat.le_div_iff_mul_le hR).mpr hqR
    right
    apply mem_image.mpr
    exact ⟨(p,q),mem_product.mpr ⟨hpc,mem_range.mpr (by omega)⟩,heq⟩
  · left
    apply central_change N0 N r h
    tauto

theorem changed_prime_card (N0 N : ℕ) (h : N0 ≤ N) :
    (changed .prime N0 N).card ≤ 2*(N-N0+1) :=
  (card_le_card (changed_prime_subset N0 N h)).trans (boundary_card N0 N h)

theorem changed_semi_card (X N0 N R : ℕ) (h : N0 ≤ N) (hX : N ≤ 2*X)
    (hR : 0 < R) (hR3 : R^3 ≤ N0) :
    (changed .semi N0 N).card ≤ 2*(N-N0+1)+((N-N0)/R^2+1)*(2*X/R+1) := by
  have hp : (crossingProducts X N0 N R).card ≤ ((N-N0)/R^2+1)*(2*X/R+1) := by
    unfold crossingProducts
    apply card_image_le.trans
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ (crossing_card N0 N R hR hR3)
  exact (card_le_card (changed_semi_subset X N0 N R h hX hR hR3)).trans
    ((card_union_le _ _).trans (Nat.add_le_add (boundary_card N0 N h) hp))

theorem population_subset_range (c : Channel) (X N : ℕ) (h : N ≤ 2*X) :
    population c N ⊆ range (2*X+1) := by
  intro r hr
  have hc : r ∈ central N := (mem_filter.mp hr).1
  have hh := (mem_Icc.mp hc).2
  exact mem_range.mpr (by omega)

theorem indicator_corr (c : Channel) (X N D N0 : ℕ) (h : N0 ≤ 2*X) :
    corr (range (2*X+1)) (smoothedResidual D (scaledWeight X)) (channelIndicator c N0) N =
      ∑ r ∈ population c N0, smoothedResidual D (scaledWeight X) (N-r) := by
  have hs : (range (2*X+1)).filter (fun r => r ∈ population c N0) = population c N0 := by
    ext r
    simp only [mem_filter]
    exact ⟨fun hh => hh.2,fun hh => ⟨population_subset_range c X N0 h hh,hh⟩⟩
  unfold corr channelIndicator
  simp only [mul_ite,mul_one,mul_zero]
  rw [← sum_filter,hs]

theorem reflected_compact_budget (X D N : ℕ) (hD : 1 ≤ D) (hN : N ≤ 2*X) :
    (∑ r ∈ range (2*X+1), ‖smoothedResidual D (scaledWeight X) (N-r)‖^2) ≤
      globalBudget D (2*X+1) := by
  have he : (∑ r ∈ range (2*X+1), ‖smoothedResidual D (scaledWeight X) (N-r)‖^2) =
      ∑ r ∈ (range (2*X+1)).filter (fun r => r ≤ N), ‖smoothedResidual D (scaledWeight X) (N-r)‖^2 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro r hr
    split_ifs with h
    · rfl
    · rw [show N-r=0 by omega,compact_residual_zero]
      simp
  rw [he]
  exact reflected_residual_budget D _ N _ _ hD (by omega) (by omega)
    (fun r hr => (mem_filter.mp hr).2) (fun j hj => scaledWeight_norm_le X j)

theorem freeze_population_sq (c : Channel) (X D N0 N : ℕ) (hD : 1 ≤ D)
    (h0 : N0 ≤ 2*X) (hN : N ≤ 2*X) :
    ‖channelCorrelation c X N D -
      corr (range (2*X+1)) (smoothedResidual D (scaledWeight X)) (channelIndicator c N0) N‖^2 ≤
      globalBudget D (2*X+1)*((changed c N0 N).card : ℝ) := by
  have hcard : ((range (2*X+1)).filter (fun r => channelIndicator c N r ≠ channelIndicator c N0 r)).card ≤
      (changed c N0 N).card := by
    apply card_le_card
    intro r hr
    have hn := (mem_filter.mp hr).2
    by_cases h1 : r ∈ population c N <;> by_cases h2 : r ∈ population c N0 <;>
      simp [channelIndicator,h1,h2] at hn ⊢
    all_goals simp [changed,h1,h2] at *
  have hd (r : ℕ) (_ : r ∈ range (2*X+1)) :
      ‖channelIndicator c N r-channelIndicator c N0 r‖ ≤ 1 := by
    by_cases h1 : r ∈ population c N <;> by_cases h2 : r ∈ population c N0 <;>
      simp [channelIndicator,h1,h2]
  have he := reflected_compact_budget X D N hD hN
  have hE : 0 ≤ globalBudget D (2*X+1) := (sum_nonneg fun _ _ => sq_nonneg _).trans he
  have hh := corr_freeze_sq_le (range (2*X+1)) (smoothedResidual D (scaledWeight X))
    (channelIndicator c N) (channelIndicator c N0) N (changed c N0 N).card _ hE he hcard hd
  rw [indicator_corr c X N D N hN] at hh
  exact hh

end Horizon.PopulationFreeze
