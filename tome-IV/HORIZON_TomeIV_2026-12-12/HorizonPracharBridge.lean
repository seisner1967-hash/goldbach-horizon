/- SPDX-License-Identifier: Apache-2.0
T265-D1: finite sampling bridge for the published Prachar variance.
The analytic interface remains an explicit Prop, not an axiom.
-/
import HorizonQuantitativeTarget

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.PracharBridge
open Horizon.Prachar Horizon.UniformSpectrum Horizon.StructureInput Horizon.TwoChannels

/-- The ordinary discrepancy of the reduced class in (y,y+h]. -/
def intervalError {q : ℕ} (a : (ZMod q)ˣ) (y h : ℕ) : ℝ :=
  (∑ n ∈ (Ioc y (y+h)).filter (fun n : ℕ => (n : ZMod q) = a),
    ArithmeticFunction.vonMangoldt n) - (h : ℝ)/(q.totient : ℝ)

def sampledVariance (q X h : ℕ) [NeZero q] : ℝ :=
  ∑ a : (ZMod q)ˣ, ∑ y ∈ Ico X (4*X), (intervalError a y h)^2

/-- Published Prachar bound after enlarging the integration interval to
[X,4X], discretizing the step functions and using q ≤ X. The equivalence
with the published integral is justified on paper in NOTE_T265D1.md;
this proposition is NOT yet discharged in Lean from PrimitiveGRH. -/
def PracharSampledGRH : Prop := PrimitiveGRH →
  ∃ C : ℝ, 0 < C ∧ ∀ (q X h : ℕ) [NeZero q], 2 ≤ X → q ≤ X →
    1 ≤ h → h ≤ X → sampledVariance q X h ≤ C*X*h*(1+Real.log X)^2

/-- Convert equality of residues to a multiple of the modulus. -/
theorem residue_offset (q x n : ℕ) (hxn : x ≤ n)
    (he : (x : ZMod q) = (n : ZMod q)) : ∃ k : ℕ, n = x+q*k := by
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hxn).mp ((ZMod.natCast_eq_natCast_iff x n q).mp he)
  exact ⟨k, by omega⟩

/-- The q integer samples following a reduced start have the same prefix. -/
theorem interval_eq_prefix {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (x J i : ℕ)
    (ha : (x : ZMod q) = a) (hi : i < q) :
    intervalError a (x+i) (q*J) = prefixError q J x := by
  classical
  have hq := NeZero.pos q
  let f (j : ℕ) := x+q*(j+1)
  have he : (range J).image f = (Ioc (x+i) (x+i+q*J)).filter
      (fun n : ℕ => (n : ZMod q) = a) := by
    ext n
    rw [mem_image,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨j,hj,rfl⟩
      have hj' := mem_range.mp hj
      have hlo : q ≤ q*(j+1) := by
        simpa using Nat.mul_le_mul_left q (Nat.succ_pos j)
      have hhi : q*(j+1) ≤ q*J := Nat.mul_le_mul_left q hj'
      refine ⟨⟨by dsimp [f]; omega,by dsimp [f]; omega⟩,?_⟩
      dsimp [f]; push_cast
      simp only [ZMod.natCast_self,zero_mul,add_zero,ha]
    · rintro ⟨⟨hl,hu⟩,hn⟩
      obtain ⟨k,hk⟩ := residue_offset q x n (by omega) (ha.trans hn.symm)
      have hk0 : k ≠ 0 := by intro h; subst k; simp at hk; omega
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hlt : q*(j+1) < q*(J+1) := by
        rw [Nat.succ_eq_add_one] at hk
        have hJ1 : q*(J+1) = q*J+q := by ring
        omega
      have hj : j < J := by
        have := Nat.lt_of_mul_lt_mul_left hlt
        omega
      exact ⟨j,mem_range.mpr hj,by simpa [f,Nat.succ_eq_add_one] using hk.symm⟩
  unfold intervalError prefixError
  rw [← he,Finset.sum_image (fun j _ k _ hh => by
    change x+q*(j+1)=x+q*(k+1) at hh
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel hh)))] <;> simp only [Nat.cast_mul] <;> rfl

/-- Sampling boxes for a fixed reduced class are disjoint. -/
theorem sample_injective {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (X : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => p.1+p.2) ↑(classStarts a X ×ˢ range q) := by
  intro p hp r hr he
  change p.1+p.2 = r.1+r.2 at he
  have hp' := mem_product.mp (show p ∈ classStarts a X ×ˢ range q from hp)
  have hr' := mem_product.mp (show r ∈ classStarts a X ×ˢ range q from hr)
  have hpq := mem_range.mp hp'.2
  have hrq := mem_range.mp hr'.2
  have hpa := (mem_filter.mp hp'.1).2
  have hra := (mem_filter.mp hr'.1).2
  have hfirst : p.1 = r.1 := by
    rcases le_total p.1 r.1 with h | h
    · obtain ⟨k,hk⟩ := residue_offset q p.1 r.1 h (hpa.trans hra.symm)
      by_contra hn
      have hk0 : 1 ≤ k := by
        by_contra hh
        have : k = 0 := by omega
        simp [this] at hk
        exact hn hk.symm
      have hm : q ≤ q*k := by simpa using Nat.mul_le_mul_left q hk0
      omega
    · obtain ⟨k,hk⟩ := residue_offset q r.1 p.1 h (hra.trans hpa.symm)
      by_contra hn
      have hk0 : 1 ≤ k := by
        by_contra hh
        have : k = 0 := by omega
        simp [this] at hk
        exact hn hk
      have hm : q ≤ q*k := by simpa using Nat.mul_le_mul_left q hk0
      omega
  exact Prod.ext hfirst (by omega)

/-- The exact factor q in passing from starts to all integer samples. -/
theorem sample_class_le {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (X J : ℕ)
    (hqX : q ≤ X) :
    (q : ℝ)*(∑ x ∈ classStarts a X, (prefixError q J x)^2) ≤
      ∑ y ∈ Ico X (4*X), (intervalError a y (q*J))^2 := by
  classical
  let P := classStarts a X ×ˢ range q
  let f (p : ℕ × ℕ) := p.1+p.2
  have hs : P.image f ⊆ Ico X (4*X) := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    have hp' := mem_product.mp (show p ∈ classStarts a X ×ˢ range q from hp)
    have hx := mem_Icc.mp (mem_filter.mp hp'.1).1
    have hi := mem_range.mp hp'.2
    exact mem_Ico.mpr ⟨by dsimp [f]; omega,by dsimp [f]; omega⟩
  calc
    _ = ∑ p ∈ P, (prefixError q J p.1)^2 := by
      dsimp only [P]
      rw [Finset.sum_product, Finset.mul_sum]
      apply sum_congr rfl
      intro x hx
      simp only [Finset.sum_const,card_range,nsmul_eq_mul]
    _ = ∑ p ∈ P, (intervalError a (f p) (q*J))^2 := by
      apply sum_congr rfl
      intro p hp
      have hp' := mem_product.mp (show p ∈ classStarts a X ×ˢ range q from hp)
      rw [show f p = p.1+p.2 from rfl,
        interval_eq_prefix a p.1 J p.2 (mem_filter.mp hp'.1).2 (mem_range.mp hp'.2)]
    _ = ∑ y ∈ P.image f, (intervalError a y (q*J))^2 := by
      rw [Finset.sum_image (sample_injective a X)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)

theorem sampling_le (q X J : ℕ) [NeZero q] (hqX : q ≤ X) :
    (q : ℝ)*(∑ a : (ZMod q)ˣ, ∑ x ∈ classStarts a X, (prefixError q J x)^2) ≤
      sampledVariance q X (q*J) := by
  unfold sampledVariance
  rw [Finset.mul_sum]
  exact sum_le_sum (fun a _ => sample_class_le a X J hqX)

/-- Conditional only on the published variance interface and primitive GRH. -/
theorem reduced_prefix_of_sampled (hGRH : PrimitiveGRH) (hv : PracharSampledGRH) :
    PracharReducedPrefix := by
  obtain ⟨C,hC,h⟩ := hv hGRH
  refine ⟨C,hC,?_⟩
  intro q X J _ hJ hsize
  have hq := NeZero.pos q
  have hmul : q ≤ q*J := by simpa using Nat.mul_le_mul_left q hJ
  have hsize' : 3*(q*J) ≤ X := by simpa [Nat.mul_assoc] using hsize
  have hqX : q ≤ X := by omega
  have hX : 2 ≤ X := by omega
  have hh : 1 ≤ q*J := by omega
  have hhX : q*J ≤ X := by omega
  have hsample := (sampling_le q X J hqX).trans (h q X (q*J) hX hqX hh hhX)
  push_cast at hsample
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have he : C*(X:ℝ)*((q:ℝ)*(J:ℝ))*(1+Real.log X)^2 =
      (q:ℝ)*(C*X*J*(1+Real.log X)^2) := by ring
  rw [he] at hsample
  have hbase := le_of_mul_le_mul_left hsample hqR
  have hL : 1 ≤ 1+Real.log (X:ℝ) := by
    have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    linarith [Real.log_nonneg hx]
  have hpow : (1+Real.log (X:ℝ))^2 ≤ (1+Real.log (X:ℝ))^4 :=
    pow_le_pow_right₀ hL (by norm_num)
  exact hbase.trans (mul_le_mul_of_nonneg_left hpow (show 0 ≤ C*(X:ℝ)*J by positivity))

/-- The historical target, with the published variance interface explicitly
visible, rather than a standalone claim of a GRH-only kernel proof. -/
theorem quantitative_of_published_variance (hGRH : PrimitiveGRH)
    (hv : PracharSampledGRH) (hbsg : BSGPolynomial) (hs : SandersDirection) :
    QuantitativeTarget singularSeries :=
  Horizon.Quantitative.quantitativeTarget_of_inputs hGRH (reduced_prefix_of_sampled hGRH hv) hbsg hs

end Horizon.PracharBridge
