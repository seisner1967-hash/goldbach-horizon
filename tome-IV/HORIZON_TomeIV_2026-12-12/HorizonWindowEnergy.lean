/- SPDX-License-Identifier: Apache-2.0
T264-D2: partition aggregation with W^3 rather than W^4. Candidate. -/
import HorizonPopulationFreeze

open Finset Complex
open scoped BigOperators Classical
noncomputable section
namespace Horizon.WindowEnergy
open Horizon.FiniteEnergy Horizon.Fourier Horizon.Frequency Horizon.EnergyAssembly
open Horizon.EnergyAssembly.Audit Horizon.UniformSpectrum Horizon.Global
open Horizon.TwoChannels Horizon.CompleteMain Horizon.PopulationFreeze Horizon.CompactWeight

def cell (S : Finset ℕ) (label : ℕ → ℕ) (i : ℕ) : Finset ℕ :=
  S.filter (fun n => label n = i)

theorem pairCount_mono {S T : Finset ℕ} (h : T ⊆ S) (n : ℕ) :
    pairCount T n ≤ pairCount S n := by
  unfold pairCount
  calc
    _ ≤ ∑ a ∈ T, ∑ b ∈ S, if a+b=n then (1:ℕ) else 0 := by
      apply sum_le_sum
      intro a ha
      exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

theorem additiveEnergy_mono (P : ℕ) {S T : Finset ℕ} (h : T ⊆ S) :
    additiveEnergy P T ≤ additiveEnergy P S := by
  unfold additiveEnergy
  apply sum_le_sum
  intro n hn
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast pairCount_mono h n) 2

theorem pairCount_cell (S : Finset ℕ) (label : ℕ → ℕ) (i n : ℕ) :
    pairCount (cell S label i) n =
      ∑ a ∈ S, ∑ b ∈ S, if label a=i ∧ label b=i ∧ a+b=n then (1:ℕ) else 0 := by
  unfold pairCount cell
  rw [sum_filter]
  apply sum_congr rfl
  intro a ha
  by_cases h : label a = i
  · simp only [h,if_true,true_and,sum_filter]
    apply sum_congr rfl
    intro b hb
    by_cases hb' : label b=i <;> simp [hb']
  · simp [h]

theorem pairCount_partition_le (S I : Finset ℕ) (label : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ I, pairCount (cell S label i) n) ≤ pairCount S n := by
  simp_rw [pairCount_cell]
  unfold pairCount
  rw [sum_comm]
  apply sum_le_sum
  intro a ha
  rw [sum_comm]
  apply sum_le_sum
  intro b hb
  by_cases hab : a+b=n
  · simp only [hab,and_true,if_true]
    calc
      _ ≤ ∑ i ∈ I, if label a=i then (1:ℕ) else 0 := by
        apply sum_le_sum
        intro i hi
        by_cases h : label a=i <;> by_cases h' : label b=i <;> simp [h,h']
      _ ≤ 1 := by
        by_cases h : label a ∈ I <;> simp [eq_comm, h]
  · simp [hab]

theorem energy_partition_le (P : ℕ) (S I : Finset ℕ) (label : ℕ → ℕ) :
    (∑ i ∈ I, additiveEnergy P (cell S label i)) ≤ additiveEnergy P S := by
  unfold additiveEnergy
  rw [sum_comm]
  apply sum_le_sum
  intro n hn
  let a : ℕ → ℝ := fun i => (pairCount (cell S label i) n : ℝ)
  have hsum : (∑ i ∈ I, a i) ≤ (pairCount S n : ℝ) := by
    dsimp only [a]; exact_mod_cast pairCount_partition_le S I label n
  change (∑ i ∈ I, (a i)^2) ≤ _
  calc
    _ ≤ ∑ i ∈ I, a i * (∑ j ∈ I, a j) := by
      apply sum_le_sum
      intro i hi
      rw [pow_two]
      apply mul_le_mul_of_nonneg_left _ (by dsimp [a]; positivity)
      exact single_le_sum (fun j hj => by dsimp [a]; positivity) hi
    _ = (∑ i ∈ I, a i)^2 := by rw [← sum_mul,pow_two]
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => by dsimp [a]; positivity) hsum 2

theorem card_partition (S I : Finset ℕ) (label : ℕ → ℕ)
    (h : ∀ n ∈ S, label n ∈ I) :
    (∑ i ∈ I, (cell S label i).card) = S.card := by
  have he (i : ℕ) : (cell S label i).card = ∑ n ∈ S, if label n=i then (1:ℕ) else 0 := by
    rw [← sum_filter]
    simp [cell]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ = ∑ n ∈ S, (1:ℕ) := by
      apply sum_congr rfl
      intro n hn
      simp [eq_comm, h n hn]
    _ = _ := by simp

/-- Twice Cauchy gives the optimal cardinal loss for a partition. -/
theorem cardinal_fourth_le (I : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ i ∈ I, 0 ≤ a i) :
    (∑ i ∈ I, a i)^4 ≤ (I.card : ℝ)^3 * ∑ i ∈ I, (a i)^4 := by
  have h1 := sum_mul_sq_le_sq_mul_sq I a (fun _ => (1:ℝ))
  have h2 := sum_mul_sq_le_sq_mul_sq I (fun i => (a i)^2) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul] at h1 h2
  have h1' := pow_le_pow_left₀ (sq_nonneg (∑ i ∈ I,a i)) h1 2
  have he : (∑ i ∈ I, ((a i)^2)^2) = ∑ i ∈ I, (a i)^4 := by
    apply sum_congr rfl
    intro i hi
    ring
  rw [he] at h2
  have h2' := mul_le_mul_of_nonneg_right h2 (sq_nonneg (I.card : ℝ))
  calc
    _ = ((∑ i ∈ I,a i)^2)^2 := by ring
    _ ≤ ((∑ i ∈ I,a i^2)*(I.card : ℝ))^2 := by simpa using h1'
    _ = (∑ i ∈ I,a i^2)^2*(I.card : ℝ)^2 := by ring
    _ ≤ _ := by
      calc
        _ ≤ ((∑ i ∈ I,a i^4)*(I.card : ℝ))*(I.card : ℝ)^2 := h2'
        _ = _ := by ring

theorem window_energy_combine (P : ℕ) (S I : Finset ℕ) (label : ℕ → ℕ)
    (lam B : ℝ) (hB : 0 ≤ B) (h : ∀ n ∈ S, label n ∈ I)
    (hc : ∀ i ∈ I, lam^4*((cell S label i).card : ℝ)^4 ≤ B*additiveEnergy P (cell S label i)) :
    lam^4*(S.card : ℝ)^4 ≤ (I.card : ℝ)^3*B*additiveEnergy P S := by
  have hcard : (∑ i ∈ I, ((cell S label i).card : ℝ)) = (S.card : ℝ) := by
    exact_mod_cast (card_partition S I label h)
  have h4 := cardinal_fourth_le I (fun i => ((cell S label i).card : ℝ)) (fun _ _ => by positivity)
  rw [hcard] at h4
  have hs := sum_le_sum hc
  rw [← mul_sum, ← mul_sum] at hs
  calc
    _ ≤ lam^4*((I.card : ℝ)^3*∑ i ∈ I, ((cell S label i).card : ℝ)^4) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (I.card : ℝ)^3*(lam^4*∑ i ∈ I, ((cell S label i).card : ℝ)^4) := by ring
    _ ≤ (I.card : ℝ)^3*(B*∑ i ∈ I, additiveEnergy P (cell S label i)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (energy_partition_le P S I label) hB) (by positivity)

/-- Real threshold after a quadratic freeze perturbation and a main-term error. -/
theorem frozen_real_threshold (r : ℝ) (z w : ℂ) (lam E F : ℝ)
    (hF : 0 ≤ F) (hr : lam ≤ |r|) (he : ‖(r:ℂ)-z‖ ≤ E)
    (hf : ‖z-w‖^2 ≤ F^2) : lam-E-F ≤ |w.re| := by
  have hd : ‖z-w‖ ≤ F := by
    by_contra! hn
    have hp := mul_pos (sub_pos.mpr hn) (show 0 < ‖z-w‖+F by linarith)
    nlinarith
  have ht : ‖(r:ℂ)-w‖ ≤ E+F := by
    calc
      _ = ‖((r:ℂ)-z)+(z-w)‖ := by congr 1 <;> ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add he hd)
  have hh := real_threshold r w lam (E+F) ht hr
  linarith

/-- One cell: choose a common real sign, then use the unordered convolution estimate. -/
theorem signed_cell_bound (hGRH : PrimitiveGRH) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ (X D N0 : ℕ) (c : Channel) (S : Finset ℕ) (lam : ℝ),
      256 ≤ X → 1 ≤ D → 4*(D:ℝ) ≤ Real.sqrt X → N0 ≤ 2*X →
      S ⊆ range (2*X+1) → 0 ≤ lam →
      (∀ n ∈ S, lam ≤ |(corr (population c N0) (smoothedResidual D (scaledWeight X)) (fun _ => 1) n).re|) →
      lam^4*(S.card:ℝ)^4 ≤ 16*(globalBudget D (2*X+1)*(mass c N0)^2*
        (spectralBudget C X D*K)^2)*additiveEnergy (4*X+1) S := by
  obtain ⟨C,K,hC,hK,H⟩ := compact_frozen_energy_unordered hGRH
  refine ⟨C,K,hC,hK,?_⟩
  intro X D N0 c S lam hX hD hcut h0 hS hlam hlarge
  let B := population c N0
  obtain ⟨T,hTS,hcard,hlarge'⟩ := select_real_sign S
    (fun n => corr B (smoothedResidual D (scaledWeight X)) (fun _ => 1) n) lam hlarge
  have hh := H X D B T (fun _ => 1) lam hX hD hcut
    (population_subset_range c X N0 h0) (hTS.trans hS) hlam hlarge'
  have hmass : (∑ r ∈ B, ‖(1:ℂ)‖^2) = mass c N0 := by simp [B,mass,nsmul_eq_mul]
  rw [hmass] at hh
  have hp : (S.card:ℝ)^4 ≤ (2*(T.card:ℝ))^4 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcard) 4
  have hG : 0 ≤ globalBudget D (2*X+1) :=
    (sum_nonneg fun _ _ => sq_nonneg _).trans (reflected_compact_budget X D 0 hD (by omega))
  have hmono := additiveEnergy_mono (4*X+1) hTS
  calc
    _ ≤ lam^4*(2*(T.card:ℝ))^4 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 16*(lam^4*(T.card:ℝ)^4) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh (by norm_num)).trans (by
      calc
        _ = (16*(globalBudget D (2*X+1)*(mass c N0)^2*(spectralBudget C X D*K)^2))*additiveEnergy (4*X+1) T := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by positivity))

/-- A partition of moving populations with explicit main-term and freeze budgets.
The only analytic assumption here is PrimitiveGRH; the numerical budget
inequalities are intentionally left for the final asymptotic conversion. -/
theorem moving_window_energy (hGRH : PrimitiveGRH) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ (X D : ℕ) (c : Channel) (S I : Finset ℕ)
      (label anchor : ℕ → ℕ) (lam M : ℝ),
      256 ≤ X → 1 ≤ D → 4*(D:ℝ) ≤ Real.sqrt X → 0 ≤ lam → 0 ≤ M →
      S ⊆ range (2*X+1) → (∀ n ∈ S, label n ∈ I) →
      (∀ i ∈ I, anchor i ≤ 2*X ∧ mass c (anchor i) ≤ M) →
      (∀ n ∈ S, lam ≤ |Horizon.TwoChannels.residual singularSeries c n|) →
      (∀ n ∈ S, ‖((Horizon.TwoChannels.residual singularSeries c n : ℝ) : ℂ) -
        channelCorrelation c X n D‖ ≤ lam/4) →
      (∀ n ∈ S, globalBudget D (2*X+1)*((changed c (anchor (label n)) n).card:ℝ) ≤ (lam/4)^2) →
      (lam/2)^4*(S.card:ℝ)^4 ≤ (I.card:ℝ)^3*
        (16*(globalBudget D (2*X+1)*M^2*(spectralBudget C X D*K)^2))*
        additiveEnergy (4*X+1) S := by
  obtain ⟨C,K,hC,hK,H⟩ := signed_cell_bound hGRH
  refine ⟨C,K,hC,hK,?_⟩
  intro X D c S I label anchor lam M hX hD hcut hlam hM hS hlabel hanchor hlarge hmain hfreeze
  have hG : 0 ≤ globalBudget D (2*X+1) :=
    (sum_nonneg fun _ _ => sq_nonneg _).trans (reflected_compact_budget X D 0 hD (by omega))
  apply window_energy_combine (4*X+1) S I label (lam/2) _ (by positivity) hlabel
  intro i hi
  let T := cell S label i
  have ht : T ⊆ S := filter_subset _ _
  have hf (n : ℕ) (hn : n ∈ T) : lam/2 ≤
      |(corr (population c (anchor i)) (smoothedResidual D (scaledWeight X)) (fun _ => 1) n).re| := by
    have hl : label n = i := (mem_filter.mp hn).2
    have hn' := ht hn
    have hN : n ≤ 2*X := by have := mem_range.mp (hS hn'); omega
    have hsq := freeze_population_sq c X D (anchor i) n hD (hanchor i hi).1 hN
    have hb := hfreeze n hn'
    rw [hl] at hb
    have hq := hsq.trans hb
    rw [indicator_corr c X n D (anchor i) (hanchor i hi).1] at hq
    have he := frozen_real_threshold (Horizon.TwoChannels.residual singularSeries c n)
      (channelCorrelation c X n D) (∑ r ∈ population c (anchor i), smoothedResidual D (scaledWeight X) (n-r))
      lam (lam/4) (lam/4) (by positivity) (hlarge n hn') (hmain n hn') hq
    simpa [corr, show lam-lam/4-lam/4=lam/2 by ring] using he
  have hh := H X D (anchor i) c T (lam/2) hX hD hcut (hanchor i hi).1
    (ht.trans hS) (by positivity) hf
  have hmass : (mass c (anchor i))^2 ≤ M^2 :=
    pow_le_pow_left₀ (by unfold mass; positivity) (hanchor i hi).2 2
  have hE : 0 ≤ additiveEnergy (4*X+1) T := by unfold additiveEnergy; positivity
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hG) (sq_nonneg _)) (by norm_num)) hE)

/-- Integer grid of windows, including the final possibly incomplete cell. -/
theorem grid_window (X H n : ℕ) (hH : 0 < H) (hn : X ≤ n) (hn' : n ≤ 2*X) :
    (n-X)/H ∈ range (X/H+1) ∧
      X+((n-X)/H)*H ≤ n ∧ n-(X+((n-X)/H)*H) < H := by
  have hle : n-X ≤ X := by omega
  have hd : (n-X)/H ≤ X/H := Nat.div_le_div_right hle
  have hm := Nat.div_mul_le_self (n-X) H
  have he := Nat.mod_add_div (n-X) H
  have hmod := Nat.mod_lt (n-X) hH
  rw [Nat.mul_comm H] at he
  exact ⟨mem_range.mpr (by omega),by omega,by omega⟩

end Horizon.WindowEnergy
