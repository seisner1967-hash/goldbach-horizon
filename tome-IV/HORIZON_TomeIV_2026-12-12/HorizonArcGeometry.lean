/- SPDX-License-Identifier: Apache-2.0
T264-B ter: rational geometry for the centered kernel. Candidate. -/
import HorizonArcKernel

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.ArcGeometry
open Horizon.Ramanujan Horizon.Farey Horizon.ArcKernel

def frac (p : ℕ × ℕ) : ℝ := (p.2 : ℝ)/(p.1 : ℝ)
def reducedPair (p : ℕ × ℕ) : Prop := 0 < p.1 ∧ p.2 < p.1 ∧ p.2.Coprime p.1

theorem fullPair_reduced {D : ℕ} {p : ℕ × ℕ} (hp : p ∈ fullPairs D) :
    reducedPair p ∧ p.1 ≤ D := by
  obtain ⟨hd,ha⟩ := (mem_fullPairs D p).mp hp
  obtain ⟨ha1,ha2⟩ := mem_filter.mp ha
  exact ⟨⟨(mem_Icc.mp hd).1,mem_range.mp ha1,ha2.symm⟩,(mem_Icc.mp hd).2⟩

theorem frac_bounds {p : ℕ × ℕ} (hp : reducedPair p) : 0 ≤ frac p ∧ frac p < 1 := by
  have hd : (0:ℝ) < p.1 := by exact_mod_cast hp.1
  refine ⟨by unfold frac; positivity, ?_⟩
  unfold frac
  exact (div_lt_one hd).mpr (by exact_mod_cast hp.2.1)

theorem frac_injective {p s : ℕ × ℕ} (hp : reducedPair p) (hs : reducedPair s)
    (he : frac p = frac s) : p = s := by
  have hd : (p.1:ℝ) ≠ 0 := by exact_mod_cast hp.1.ne'
  have he0 : (s.1:ℝ) ≠ 0 := by exact_mod_cast hs.1.ne'
  have hcross : (p.2:ℝ)*s.1 = (s.2:ℝ)*p.1 := (div_eq_div_iff hd he0).mp he
  have hnat : s.1*p.2 = p.1*s.2 := by exact_mod_cast (show (s.1:ℝ)*p.2 = (p.1:ℝ)*s.2 by linarith)
  obtain ⟨_,hu,hv⟩ := frequency_injective hs.1 hp.2.2 hs.2.2 (mul_comm s.1 p.1) hnat
  exact Prod.ext hv hu

/-- Distinct reduced fractions stay separated after every integral shift. -/
theorem shifted_fraction_gap {p s : ℕ × ℕ} (hp : reducedPair p) (hs : reducedPair s)
    (hne : p ≠ s) (k : ℤ) :
    1/((p.1:ℝ)*(s.1:ℝ)) ≤ |frac p-frac s-(k:ℝ)| := by
  have hd : (p.1:ℝ) ≠ 0 := by exact_mod_cast hp.1.ne'
  have he : (s.1:ℝ) ≠ 0 := by exact_mod_cast hs.1.ne'
  let a : ℤ := (p.2:ℤ)-k*(p.1:ℤ)
  have ha : (a:ℝ)/(p.1:ℝ)-(s.2:ℝ)/(s.1:ℝ) = frac p-frac s-(k:ℝ) := by
    dsimp [a,frac]
    push_cast
    field_simp <;> ring
  have hcross : a*(s.1:ℤ) ≠ (s.2:ℤ)*(p.1:ℤ) := by
    intro h
    have hR : (a:ℝ)*(s.1:ℝ) = (s.2:ℝ)*(p.1:ℝ) := by exact_mod_cast h
    have hdiv : (a:ℝ)/(p.1:ℝ) = (s.2:ℝ)/(s.1:ℝ) := (div_eq_div_iff hd he).mpr hR
    have hzero : frac p-frac s-(k:ℝ)=0 := by rw [← ha,hdiv,sub_self]
    have hp' := frac_bounds hp
    have hs' := frac_bounds hs
    have hk1 : (-1:ℝ) < (k:ℝ) := by linarith [hp'.1,hs'.2]
    have hk2 : (k:ℝ) < 1 := by linarith [hp'.2,hs'.1]
    have hk1' : (-1:ℤ) < k := by exact_mod_cast hk1
    have hk2' : k < 1 := by exact_mod_cast hk2
    have hk : k=0 := by omega
    simp [hk] at hzero
    exact hne (frac_injective hp hs (sub_eq_zero.mp hzero))
  rw [← ha]
  exact cross_gap a (s.2:ℤ) p.1 s.1 hp.1 hs.1 hcross

theorem centered_pair_gap {p s : ℕ × ℕ} (hp : reducedPair p) (hs : reducedPair s)
    (hne : p ≠ s) (alpha : ℝ) :
    1/((p.1:ℝ)*(s.1:ℝ)) ≤ |centered (alpha+frac p)-centered (alpha+frac s)| := by
  let k : ℤ := ⌊alpha+frac p+1/2⌋-⌊alpha+frac s+1/2⌋
  have h := shifted_fraction_gap hp hs hne k
  convert h using 1
  congr 1
  unfold centered
  dsimp [k]
  push_cast
  ring

/-- Nonresonant sum for arbitrary reduced reference pair s, with alpha = b-frac s.
The same argument also handles alpha differing by an integer. -/
theorem off_reciprocal_le (D : ℕ) (s : ℕ × ℕ) (b : ℝ)
    (hD : 1 ≤ D) (hs : reducedPair s) (hb : |b| ≤ 1/(2*(D:ℝ)*(s.1:ℝ))) :
    (∑ p ∈ (fullPairs D).erase s, |centered (b-frac s+frac p)|⁻¹) ≤
      2*(2*(D:ℝ)*(s.1:ℝ)+(D:ℝ)^2*(1+Real.log ((D:ℝ)^2))) := by
  let S := (fullPairs D).erase s
  let t := fun p => centered (b-frac s+frac p)
  have hDr : (0:ℝ)<D := by exact_mod_cast hD
  have hsr : (0:ℝ)<s.1 := by exact_mod_cast hs.1
  have hgap : ∀ p ∈ S, 1/(2*(D:ℝ)*(s.1:ℝ)) ≤ |t p| := by
    intro p hp
    obtain ⟨hne,hmem⟩ := mem_erase.mp hp
    obtain ⟨hp',hpD⟩ := fullPair_reduced hmem
    have hpDr : (p.1:ℝ) ≤ D := by exact_mod_cast hpD
    have hpr : (0:ℝ)<p.1 := by exact_mod_cast hp'.1
    let k : ℤ := ⌊b-frac s+frac p+1/2⌋
    have h := shifted_fraction_gap hp' hs hne k
    have hbase : 1/((D:ℝ)*(s.1:ℝ)) ≤ |frac p-frac s-(k:ℝ)| :=
      (one_div_le_one_div_of_le (mul_pos hpr hsr) (mul_le_mul_of_nonneg_right hpDr hsr.le)).trans h
    have hh : |b| ≤ (1/((D:ℝ)*(s.1:ℝ)))/2 := by convert hb using 1 <;> ring
    have hfinal := gap_stable (frac p-frac s-(k:ℝ)) b (1/((D:ℝ)*(s.1:ℝ))) (by positivity) hbase hh
    convert hfinal using 1
    · ring
    · congr 1; dsimp [t,centered,k]; ring
  have hpos : ∀ p ∈ S, 0 < |t p| := fun p hp => lt_of_lt_of_le (by positivity) (hgap p hp)
  have hmin : ∀ p ∈ S, (|t p|)⁻¹ ≤ 2*(D:ℝ)*(s.1:ℝ) := by
    intro p hp
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (hpos p hp)).mpr
    have h := (div_le_iff₀ (show 0 < 2*(D:ℝ)*(s.1:ℝ) by positivity)).mp (hgap p hp)
    simpa [mul_comm] using h
  have hmax : ∀ p ∈ S, ((D^2:ℕ):ℝ)*|t p| < ((D^2:ℕ):ℝ)+1 := by
    intro p hp
    have hh := centered_bounds (b-frac s+frac p)
    have ha : |t p| ≤ 1/2 := abs_le.mpr ⟨hh.1,hh.2.le⟩
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg (D:ℝ))]
  have hsep : ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' →
      decide (0 ≤ t p) = decide (0 ≤ t p') →
      1 ≤ ((D^2:ℕ):ℝ)*|(|t p| - |t p'|)| := by
    intro p hp p' hp' hne hside
    obtain ⟨ha,haD⟩ := fullPair_reduced (mem_erase.mp hp).2
    obtain ⟨ha',haD'⟩ := fullPair_reduced (mem_erase.mp hp').2
    have h := centered_pair_gap ha ha' hne (b-frac s)
    have hd : (0:ℝ)<p.1 := by exact_mod_cast ha.1
    have hd' : (0:ℝ)<p'.1 := by exact_mod_cast ha'.1
    have hD1 : (p.1:ℝ)≤D := by exact_mod_cast haD
    have hD2 : (p'.1:ℝ)≤D := by exact_mod_cast haD'
    have hh := (div_le_iff₀ (mul_pos hd hd')).mp h
    have he : |t p-t p'| = |(|t p| - |t p'|)| := by
      by_cases h0 : 0≤t p
      · have h0' : 0≤t p' := by simpa [h0] using hside.symm
        rw [abs_of_nonneg h0,abs_of_nonneg h0']
      · have h0' : ¬ 0≤t p' := by simpa [h0] using hside.symm
        rw [abs_of_nonpos (le_of_not_ge h0),abs_of_nonpos (le_of_not_ge h0')]
        rw [show -t p - -t p' = -(t p-t p') by ring,abs_neg]
    change 1 ≤ |t p-t p'| * ((p.1:ℝ)*(p'.1:ℝ)) at hh
    rw [he] at hh
    push_cast
    exact hh.trans (by simpa [mul_comm, pow_two] using
      mul_le_mul_of_nonneg_left (mul_le_mul hD1 hD2 hd'.le hDr.le) (abs_nonneg (|t p|-|t p'|)))
  have h := twoSides_reciprocal_le S (fun p => decide (0≤t p)) (D^2) (D^2)
    (fun p => |t p|) (2*(D:ℝ)*(s.1:ℝ)) (by positivity) (Nat.one_le_pow _ _ hD) (by positivity)
    hpos hmin hmax hsep
  push_cast at h
  exact h

end Horizon.ArcGeometry
