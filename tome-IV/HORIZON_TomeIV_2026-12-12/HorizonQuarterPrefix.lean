/- SPDX-License-Identifier: Apache-2.0
T263-D coefficient estimate, candidate. Includes the arithmetic period witness
v = d / gcd(d,m), the finite Parseval argument and the assembly from row bounds. -/
import HorizonQuarterSieve
open Finset Complex
open scoped BigOperators Classical ComplexConjugate
noncomputable section
namespace Horizon.Ramanujan
open Horizon.Fourier

def strideCharacterSum (d a m J : ℕ) : ℂ :=
  ∑ j ∈ range J, wave d a (m*(j+1))

/-- If every full block has zero sum, the interval sum equals its remainder. -/
theorem zero_blocks_remainder (u : ℕ → ℂ) (J v : ℕ) (hv : 0 < v)
    (hz : ∀ x, (∑ j ∈ range v, u (x+j)) = 0) :
    (∑ j ∈ range J, u j) = ∑ j ∈ range (J%v), u (v*(J/v)+j) := by
  have hb (K : ℕ) : (∑ j ∈ range (v*K), u j) = 0 := by
    induction K with
    | zero => simp
    | succ K ih => rw [Nat.mul_succ, sum_range_add, ih, zero_add, hz]
  have hJ : J = v*(J/v)+J%v := by
    simpa only [Nat.add_comm] using (Nat.mod_add_div J v).symm
  conv_lhs => rw [hJ, sum_range_add, hb, zero_add]

/-- Exact finite coefficient estimate for any admissible period witness.
No CRT: Parseval is taken over ALL numerators modulo d after cancellation
on the reduced numerators. The two witness conditions are purely arithmetic
for v=d/gcd(d,m), not assumptions about primes or GRH. -/
theorem stride_row_energy_of_period (d m J v : ℕ) (hd : 0 < d) (hv : 0 < v)
    (hzero : ∀ a ∈ reducedNumerators d, ∀ x,
      (∑ j ∈ range v, wave d a (m*(x+j+1))) = 0)
    (hinj : Set.InjOn (fun j : ℕ => (m*(v*(J/v)+j+1))%d)
      (↑(range (J%v)) : Set ℕ)) :
    (∑ a ∈ reducedNumerators d, ‖strideCharacterSum d a m J‖^2) ≤ (d : ℝ)*(J : ℝ) := by
  let f (j : ℕ) := (m*(v*(J/v)+j+1))%d
  let B := range (J%v)
  letI : NeZero d := ⟨hd.ne'⟩
  have hrem (a : ℕ) (ha : a ∈ reducedNumerators d) :
      strideCharacterSum d a m J = ∑ j ∈ B, (1 : ℂ)*wave d (f j) a := by
    unfold strideCharacterSum
    have hz := zero_blocks_remainder (fun j => wave d a (m*(j+1))) J v hv
      (fun x => by simpa only [Nat.add_assoc] using hzero a ha x)
    rw [hz]
    apply sum_congr rfl; intro j _
    simp only [f, one_mul, wave_std, ZMod.natCast_mod, mul_comm]
  have henergy := indexed_parseval d hd B f (fun _ => (1 : ℂ))
    (fun j _ => Nat.mod_lt _ hd) hinj
  have he : (∑ a ∈ range d, ‖∑ j ∈ B, (1 : ℂ)*wave d (f j) a‖^2) =
      (d : ℝ)*((J%v : ℕ) : ℝ) := by
    simpa [B] using henergy
  calc
    _ = ∑ a ∈ reducedNumerators d, ‖∑ j ∈ B, (1 : ℂ)*wave d (f j) a‖^2 := by
      apply sum_congr rfl; intro a ha; rw [hrem a ha]
    _ ≤ ∑ a ∈ range d, ‖∑ j ∈ B, (1 : ℂ)*wave d (f j) a‖^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := he
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast Nat.mod_le J v

/-- The remainder positions have distinct residues modulo d. -/
theorem stride_remainder_injective (d m J : ℕ) (hd : 0 < d) :
    let v := d / d.gcd m
    Set.InjOn (fun j : ℕ => (m*(v*(J/v)+j+1))%d)
      (↑(range (J%v)) : Set ℕ) := by
  dsimp only
  let v := d / d.gcd m
  intro i hi j hj hij
  have hi' : i < J%v := mem_range.mp hi
  have hj' : j < J%v := mem_range.mp hj
  have h : Nat.ModEq d (m*(v*(J/v)+i+1)) (m*(v*(J/v)+j+1)) := hij
  have hc : Nat.ModEq v (v*(J/v)+i+1) (v*(J/v)+j+1) :=
    Nat.ModEq.cancel_left_div_gcd hd h
  have h' : Nat.ModEq v (v*(J/v)+1+i) (v*(J/v)+1+j) := by
    simpa only [Nat.add_assoc, Nat.add_comm i 1, Nat.add_comm j 1] using hc
  have h'' := Nat.ModEq.add_left_cancel' (v*(J/v)+1) h'
  have hv : 0 < v := Nat.div_pos (Nat.gcd_le_left m hd) (Nat.gcd_pos_of_pos_left m hd)
  exact h''.eq_of_lt_of_lt (hi'.trans (Nat.mod_lt _ hv)) (hj'.trans (Nat.mod_lt _ hv))

/-- Every complete reduced period cancels if d does not divide m. -/
theorem stride_reduced_period_zero (d m a x : ℕ) (hd : 0 < d)
    (hnd : ¬ d ∣ m) (ha : d.Coprime a) :
    (∑ j ∈ range (d / d.gcd m), wave d a (m*(x+j+1))) = 0 := by
  let g := d.gcd m
  let v := d/g
  let u := m/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left m hd
  have hdg : v*g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d m)
  have hmg : u*g = m := Nat.div_mul_cancel (Nat.gcd_dvd_right d m)
  have hv : 0 < v := Nat.div_pos (Nat.gcd_le_left m hd) hg
  have hv1 : 1 < v := by
    by_contra! h
    have hv' : v = 1 := by omega
    have he : g = d := by simpa [hv'] using hdg
    exact hnd (he ▸ Nat.gcd_dvd_right d m)
  have hvd : v ∣ d := ⟨g,hdg.symm⟩
  have hca : v.Coprime a := Nat.Coprime.of_dvd_left hvd ha
  have hcu : v.Coprime u := Nat.coprime_div_gcd_div_gcd hg
  have hprod : v.Coprime (u*a) := Nat.Coprime.mul_right hcu hca
  have hn : ¬ v ∣ u*a := by
    intro h
    have h1 : v ∣ 1 := by simpa [hprod.gcd_eq_one] using (Nat.dvd_gcd (dvd_refl v) h)
    exact (not_le_of_gt hv1) (Nat.le_of_dvd (by decide) h1)
  have hphase (k : ℕ) : wave d a (m*k) = wave v (u*a) k := by
    rw [wave_exp, wave_exp]
    have hdgR : (v : ℝ)*(g : ℝ) = (d : ℝ) := by exact_mod_cast hdg
    have hmgR : (u : ℝ)*(g : ℝ) = (m : ℝ) := by exact_mod_cast hmg
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have hv0 : (v : ℝ) ≠ 0 := by positivity
    have hp : (((m*k : ℕ) : ℝ)*a/d) = ((k : ℝ)*((u*a : ℕ) : ℝ)/v) := by
      push_cast
      apply (div_eq_div_iff hd0 hv0).2
      rw [←hdgR, ←hmgR]
      ring
    rw [hp]
  change (∑ j ∈ range v, wave d a (m*(x+j+1))) = 0
  simp_rw [hphase]
  have hshift (j : ℕ) : wave v (u*a) (x+j+1) =
      wave v (u*a) (x+1)*wave v (u*a) j := by
    rw [show x+j+1 = x+1+j by omega, quarter_wave_add hv]
  simp_rw [hshift, ←mul_sum]
  letI : NeZero v := ⟨hv.ne'⟩
  have hsym (j : ℕ) : wave v (u*a) j = wave v j (u*a) := by
    simp only [wave_std, mul_comm]
  have hz : (∑ j ∈ range v, wave v (u*a) j) = 0 := by
    simp_rw [hsym]
    rw [full_wave_sum v (u*a) hv, if_neg hn]
  rw [hz, mul_zero]

/-- Unconditional finite row bound, including arbitrary J. -/
theorem stride_row_energy (d m J : ℕ) (hd : 0 < d) (hnd : ¬ d ∣ m) :
    (∑ a ∈ reducedNumerators d, ‖strideCharacterSum d a m J‖^2) ≤ (d : ℝ)*(J : ℝ) := by
  let v := d / d.gcd m
  have hv : 0 < v := Nat.div_pos (Nat.gcd_le_left m hd) (Nat.gcd_pos_of_pos_left m hd)
  apply stride_row_energy_of_period d m J v hd hv
  · intro a ha x
    exact stride_reduced_period_zero d m a x hd hnd (mem_filter.mp ha).2
  · exact stride_remainder_injective d m J hd

/-- Nondividing rows, with no squarefree filter needed because μ vanishes. -/
def nondivRows (m D : ℕ) : Finset ℕ := (Icc 1 D).filter (fun d => ¬ d ∣ m)

def nondivPairs (m D : ℕ) : Finset (ℕ × ℕ) :=
  (nondivRows m D ×ˢ range D).filter (fun p => p.2 < p.1 ∧ p.1.Coprime p.2)

def nondivModel (m D x : ℕ) : ℂ :=
  ∑ d ∈ nondivRows m D, moebiusWeight d * ramanujan d x

def nondivCoeff (m J : ℕ) (p : ℕ × ℕ) : ℂ :=
  moebiusWeight p.1 * strideCharacterSum p.1 p.2 m J

theorem mem_nondivPairs (m D : ℕ) (p : ℕ × ℕ) :
    p ∈ nondivPairs m D ↔ p.1 ∈ nondivRows m D ∧ p.2 ∈ reducedNumerators p.1 := by
  simp only [nondivPairs, reducedNumerators, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨hb, _⟩, ha, hc⟩; exact ⟨hb, ha, hc⟩
  · rintro ⟨hb, ha, hc⟩
    have hD := (mem_Icc.mp (mem_filter.mp hb).1).2
    exact ⟨⟨hb,ha.trans_le hD⟩,ha,hc⟩

/-- Exact Fourier expansion of the nondividing prefix. -/
theorem nondiv_prefix_expansion (m D J x : ℕ) :
    (∑ j ∈ range J, nondivModel m D (x+m*(j+1))) =
      ∑ p ∈ nondivPairs m D, nondivCoeff m J p * wave p.1 p.2 x := by
  unfold nondivModel
  rw [sum_comm, Finset.sum_finset_product (nondivPairs m D) (nondivRows m D)
    reducedNumerators (mem_nondivPairs m D)]
  apply sum_congr rfl; intro d hd
  have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  simp only [ramanujan, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro a _
  simp only [nondivCoeff, strideCharacterSum, Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl; intro j _
  rw [quarter_wave_add hd0]
  ring

/-- Concrete nondividing prefix estimate from row-energy bounds. -/
theorem nondiv_prefix_energy_of_rows (m D J s N : ℕ)
    (hrow : ∀ d ∈ nondivRows m D,
      (∑ a ∈ reducedNumerators d, ‖strideCharacterSum d a m J‖^2) ≤ (d : ℝ)*(J : ℝ)) :
    (∑ x ∈ range N, ‖∑ j ∈ range J, nondivModel m D (s+x+m*(j+1))‖^2) ≤
      ((N : ℝ)+(D : ℝ)^4)*((J : ℝ)*
        ∑ d ∈ nondivRows m D, (d : ℝ)*‖moebiusWeight d‖^2) := by
  simp_rw [nondiv_prefix_expansion]
  have hA : ∀ p ∈ nondivPairs m D,
      0 < p.1 ∧ p.1 ≤ D ∧ p.2 < p.1 ∧ p.2.Coprime p.1 := by
    intro p hp
    obtain ⟨hd, ha⟩ := (mem_nondivPairs m D p).mp hp
    have hD := mem_Icc.mp (mem_filter.mp hd).1
    have hnum := mem_filter.mp ha
    exact ⟨hD.1,hD.2,mem_range.mp hnum.1,hnum.2.symm⟩
  have h := quarter_rational_sieve (nondivPairs m D) D s N (nondivCoeff m J) hA
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_finset_product (nondivPairs m D) (nondivRows m D)
    reducedNumerators (mem_nondivPairs m D)]
  simp only [nondivCoeff, norm_mul, mul_pow, ← mul_sum]
  calc
    _ ≤ ∑ d ∈ nondivRows m D, ‖moebiusWeight d‖^2*((d : ℝ)*(J : ℝ)) := by
      apply sum_le_sum; intro d hd
      exact mul_le_mul_of_nonneg_left (hrow d hd) (sq_nonneg _)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl; intro d _; ring

/-- T263-D: unconditional finite nondividing prefix bound. -/
theorem nondiv_prefix_energy (m D J s N : ℕ) :
    (∑ x ∈ range N, ‖∑ j ∈ range J, nondivModel m D (s+x+m*(j+1))‖^2) ≤
      ((N : ℝ)+(D : ℝ)^4)*((J : ℝ)*
        ∑ d ∈ nondivRows m D, (d : ℝ)*‖moebiusWeight d‖^2) := by
  apply nondiv_prefix_energy_of_rows
  intro d hd
  exact stride_row_energy d m J (mem_Icc.mp (mem_filter.mp hd).1).1
    (mem_filter.mp hd).2

end Horizon.Ramanujan
