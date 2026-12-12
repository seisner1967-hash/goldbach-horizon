/- SPDX-License-Identifier: Apache-2.0
T264-C2e: remove prime powers and prepare the monotone Abel bridge.
Candidate, not compiled in the delivery environment. -/
import HorizonSharpWindow

open Finset Complex MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Horizon.SharpPrime
open Horizon.SharpWindow Horizon.CenteredCharacters Horizon.ProgressionSmooth
open Horizon.Ramanujan Horizon.UniformSpectrum Horizon.SmoothWindow
local notation "Λ" => ArithmeticFunction.vonMangoldt
local notation "θ" => Horizon.TwoChannels.theta

def sharpTheta (l u : ℕ) (n : ℕ) : ℝ := if l ≤ n ∧ n ≤ u then θ n else 0

def sharpAPBudget (C U : ℝ) (d Y H : ℕ) : ℝ :=
  16*(GoldbachDensity.badMass d (Y : ℝ)+C*Real.sqrt (Y : ℝ)*(Real.log ((d : ℝ)*(2+(Y : ℝ)))+2))*U*((H : ℝ)/(Y : ℝ))⁻¹ *
    (∫ t : ℝ, decayKernel t) + 4*Real.log ((2*Y : ℕ) : ℝ)*((H : ℝ)/(d : ℝ)+2)

def primePowerBudget (Y : ℕ) : ℝ :=
  Real.log (Y : ℝ)*(Nat.sqrt Y : ℝ)*(Nat.log 2 Y : ℝ)

/-- Removing proper powers costs at most their entire L1 budget, even within one class. -/
theorem theta_class_defect (S : Finset ℕ) (d b Y l u : ℕ)
    (hY : 1 ≤ Y) (hu : u ≤ Y) :
    |weightedClass S d b (sharpTheta l u) - weightedClass S d b (sharpMangoldt l u)| ≤
      primePowerBudget Y := by
  have hL : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY)
  have hpoint : ∀ n ∈ S, |sharpTheta l u n-sharpMangoldt l u n| ≤
      if n ∈ powerRectangle Y then Real.log (Y : ℝ) else 0 := by
    intro n hn
    by_cases h : l ≤ n ∧ n ≤ u
    · rw [sharpTheta,sharpMangoldt,if_pos h,if_pos h]
      have hnorm : |θ n - Λ n| = ‖primeDefect n‖ := by
        unfold primeDefect mangoldtC
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      rw [hnorm]
      by_cases hmem : n ∈ powerRectangle Y
      · rw [if_pos hmem]
        exact primeDefect_norm_le Y n hY (h.2.trans hu)
      · rw [if_neg hmem]
        have hz : primeDefect n = 0 := by
          by_contra hne
          exact hmem (primeDefect_support Y n (h.2.trans hu) hne)
        rw [hz,norm_zero]
    · rw [sharpTheta,sharpMangoldt,if_neg h,if_neg h,sub_self,abs_zero]
      split <;> positivity
  apply (weightedClass_boundary_scaled S (powerRectangle Y) d b (sharpTheta l u)
    (sharpMangoldt l u) (Real.log (Y : ℝ)) hL hpoint).trans
  have hc : (((powerRectangle Y).filter (fun n => n % d = b)).card : ℝ) ≤
      (Nat.sqrt Y : ℝ)*(Nat.log 2 Y : ℝ) := by
    exact_mod_cast ((card_le_card (filter_subset _ _))).trans (powerRectangle_card Y)
  unfold primePowerBudget
  calc
    _ ≤ Real.log (Y : ℝ)*((Nat.sqrt Y : ℝ)*(Nat.log 2 Y : ℝ)) := mul_le_mul_of_nonneg_left hc hL
    _ = _ := by ring

/-- Uniform sharp theta discrepancy; only the already certified primitive GRH is assumed. -/
theorem sharp_theta_centered (hGRH : PrimitiveGRH) :
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ ∀ (d : ℕ) [NeZero d] (b Y l u H : ℕ),
      b ∈ reducedNumerators d → 1 ≤ Y → l ≤ u → u ≤ Y → 0 < H → H ≤ Y →
      |weightedClass (range (2*Y+1)) d b (sharpTheta l u) -
       reducedWeight (range (2*Y+1)) d (sharpTheta l u)/(d.totient : ℝ)| ≤
      sharpAPBudget C U d Y H + 2*primePowerBudget Y := by
  obtain ⟨C,U,hC,hU,h⟩ := sharp_mangoldt_centered hGRH
  refine ⟨C,U,hC,hU,?_⟩
  intro d _ b Y l u H hb hY hlu hu hH hH'
  have hmain := h d b Y l u H hb hY hlu hu hH hH'
  change _ ≤ sharpAPBudget C U d Y H at hmain
  exact centered_weight_transfer (range (2*Y+1)) d b (NeZero.pos d) hb
    (sharpTheta l u) (sharpMangoldt l u) (sharpAPBudget C U d Y H) (primePowerBudget Y)
    (by unfold primePowerBudget; have hL : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY); positivity)
    (fun c _ => theta_class_defect _ d c Y l u hY hu) hmain

/-- Centering is a linear functional on a common universe. -/
def classCoefficient (d b n : ℕ) : ℝ :=
  (if n % d = b then 1 else 0) - (if n.Coprime d then 1 else 0)/(d.totient : ℝ)

theorem centered_as_sum (S : Finset ℕ) (d b : ℕ) (w : ℕ → ℝ) :
    weightedClass S d b w - reducedWeight S d w/(d.totient : ℝ) =
      ∑ n ∈ S, classCoefficient d b n*w n := by
  unfold weightedClass reducedWeight classCoefficient
  rw [sum_filter,sum_filter,sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  split_ifs <;> ring

/-- Removing logarithmic weights by the certified monotone Abel lemma.
The prefix budget is explicit; this lemma is independent of GRH. -/
theorem log_abel_count (z : ℕ → ℂ) (l n : ℕ) (hl : 2 ≤ l) (B : ℝ) (hB : 0 ≤ B)
    (hp : ∀ j ≤ n, ‖Horizon.Frequency.partialSum
      (fun k => z k*(Real.log ((l+k : ℕ) : ℝ) : ℂ)) j‖ ≤ B) :
    ‖∑ k ∈ range n, z k‖ ≤ B/Real.log (l : ℝ) := by
  let w (k : ℕ) := (Real.log ((l+k : ℕ) : ℝ))⁻¹
  have hlp (k : ℕ) : 0 < Real.log ((l+k : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < l+k by omega))
  have hmono : ∀ j < n, w (j+1) ≤ w j := by
    intro j hj
    unfold w
    apply inv_anti₀ (hlp j)
    exact Real.log_le_log (by exact_mod_cast (show 0 < l+j by omega)) (by exact_mod_cast (show l+j ≤ l+(j+1) by omega))
  have h := abel_monotone_le (fun k => z k*(Real.log ((l+k : ℕ) : ℝ) : ℂ)) w n B hB
    (by unfold w; exact inv_nonneg.mpr (hlp n).le) hmono hp
  have he : (∑ k ∈ range n, z k*(Real.log ((l+k : ℕ) : ℝ) : ℂ)*(w k : ℂ)) = ∑ k ∈ range n, z k := by
    apply sum_congr rfl
    intro k hk
    rw [mul_assoc]
    have hh : (Real.log ((l+k : ℕ) : ℝ) : ℂ)*(w k : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      have h' : Real.log ((l+k : ℕ) : ℝ)*w k = 1 := by
        unfold w
        exact mul_inv_cancel₀ (hlp k).ne'
      rw [h',Complex.ofReal_one]
    rw [hh,mul_one]
  rw [he] at h
  simpa only [w,Nat.add_zero,div_eq_mul_inv] using h

/-- Reindex a sharp interval on the common finite universe; no off-by-one loss. -/
theorem sum_sharp_interval (f : ℕ → ℝ) (Y l u : ℕ) (hu : u ≤ Y) :
    (∑ n ∈ range (2*Y+1), if l ≤ n ∧ n ≤ u then f n else 0) =
      ∑ k ∈ range (u+1-l), f (l+k) := by
  rw [← sum_filter]
  apply sum_bij' (fun n _ => n-l) (fun k _ => l+k)
  · intro n hn
    simp only [mem_filter,mem_range] at hn
    exact mem_range.mpr (by omega)
  · intro k hk
    have h := mem_range.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  · intro n hn
    simp only [mem_filter,mem_range] at hn
    omega
  · intro k hk
    omega
  · intro n hn
    simp only [mem_filter,mem_range] at hn
    rw [show l+(n-l)=n by omega]

def primeCoeff (d b n : ℕ) : ℝ := if n.Prime then classCoefficient d b n else 0

def sharpPrimeIndicator (l u : ℕ) (n : ℕ) : ℝ :=
  if l ≤ n ∧ n ≤ u then (if n.Prime then 1 else 0) else 0

theorem theta_centered_reindex (d b Y l u : ℕ) (hu : u ≤ Y) :
    weightedClass (range (2*Y+1)) d b (sharpTheta l u) -
      reducedWeight (range (2*Y+1)) d (sharpTheta l u)/(d.totient : ℝ) =
      ∑ k ∈ range (u+1-l), primeCoeff d b (l+k)*Real.log ((l+k : ℕ) : ℝ) := by
  rw [centered_as_sum]
  calc
    _ = ∑ n ∈ range (2*Y+1), if l ≤ n ∧ n ≤ u then primeCoeff d b n*Real.log (n : ℝ) else 0 := by
      apply sum_congr rfl
      intro n hn
      by_cases h : l ≤ n ∧ n ≤ u <;> by_cases hp : n.Prime <;>
        simp [sharpTheta,primeCoeff,Horizon.TwoChannels.theta,h,hp]
    _ = _ := sum_sharp_interval (fun n => primeCoeff d b n*Real.log (n : ℝ)) Y l u hu

theorem prime_centered_reindex (d b Y l u : ℕ) (hu : u ≤ Y) :
    weightedClass (range (2*Y+1)) d b (sharpPrimeIndicator l u) -
      reducedWeight (range (2*Y+1)) d (sharpPrimeIndicator l u)/(d.totient : ℝ) =
      ∑ k ∈ range (u+1-l), primeCoeff d b (l+k) := by
  rw [centered_as_sum]
  calc
    _ = ∑ n ∈ range (2*Y+1), if l ≤ n ∧ n ≤ u then primeCoeff d b n else 0 := by
      apply sum_congr rfl
      intro n hn
      by_cases h : l ≤ n ∧ n ≤ u <;> by_cases hp : n.Prime <;>
        simp [sharpPrimeIndicator,primeCoeff,h,hp]
    _ = _ := sum_sharp_interval (primeCoeff d b) Y l u hu

/-- Unweighted sharp prime discrepancy with a uniform explicit budget, under PrimitiveGRH. -/
theorem sharp_prime_centered (hGRH : PrimitiveGRH) :
    ∃ C U : ℝ, 0 < C ∧ 0 < U ∧ ∀ (d : ℕ) [NeZero d] (b Y l u H : ℕ),
      b ∈ reducedNumerators d → 2 ≤ l → l ≤ u → u ≤ Y → 0 < H → H ≤ Y →
      |weightedClass (range (2*Y+1)) d b (sharpPrimeIndicator l u) -
       reducedWeight (range (2*Y+1)) d (sharpPrimeIndicator l u)/(d.totient : ℝ)| ≤
      (sharpAPBudget C U d Y H + 2*primePowerBudget Y)/Real.log (l : ℝ) := by
  obtain ⟨C,U,hC,hU,h⟩ := sharp_theta_centered hGRH
  refine ⟨C,U,hC,hU,?_⟩
  intro d _ b Y l u H hb hl hlu hu hH hH'
  let B := sharpAPBudget C U d Y H + 2*primePowerBudget Y
  let n := u+1-l
  have hY : 1 ≤ Y := by omega
  have hB : 0 ≤ B := (abs_nonneg _).trans (h d b Y l u H hb hY hlu hu hH hH')
  let z : ℕ → ℂ := fun k => (primeCoeff d b (l+k) : ℂ)
  have hp : ∀ j ≤ n, ‖Horizon.Frequency.partialSum
      (fun k => z k*(Real.log ((l+k : ℕ) : ℝ) : ℂ)) j‖ ≤ B := by
    intro j hj
    by_cases hj0 : j = 0
    · subst j
      simpa [Horizon.Frequency.partialSum] using hB
    · let v := l+j-1
      have hv : v ≤ Y := by dsimp [v,n] at *; omega
      have hlv : l ≤ v := by dsimp [v]; omega
      have he : v+1-l = j := by dsimp [v]; omega
      have hbnd := h d b Y l v H hb hY hlv hv hH hH'
      rw [theta_centered_reindex d b Y l v hv,he] at hbnd
      unfold Horizon.Frequency.partialSum
      have hsum : (∑ k ∈ range j, z k*(Real.log ((l+k : ℕ) : ℝ) : ℂ)) =
          ((∑ k ∈ range j, primeCoeff d b (l+k)*Real.log ((l+k : ℕ) : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        apply sum_congr rfl
        intro k hk
        simp only [z,Complex.ofReal_mul]
      rw [hsum,Complex.norm_real,Real.norm_eq_abs]
      exact hbnd
  have hcount := log_abel_count z l n hl B hB hp
  rw [prime_centered_reindex d b Y l u hu]
  change |∑ k ∈ range n, primeCoeff d b (l+k)| ≤ B/Real.log (l : ℝ)
  have he : (∑ k ∈ range n, z k) = ((∑ k ∈ range n, primeCoeff d b (l+k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
  rw [he,Complex.norm_real,Real.norm_eq_abs] at hcount
  exact hcount

end Horizon.SharpPrime
