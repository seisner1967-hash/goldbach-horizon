/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach.tech / CGandGameEngineLearner/goldbach-proofs contributors,
lean/Conjectures/Goldbach/DyadicExceptionLittleOSqrt.lean,
revision 2aff6265af6c0060b2ee34550e0ac418d99ac450.
Changes: independent namespace, character defined using Mathlib, general support.
Candidate; not kernel checked.
-/
import Mathlib

open Finset Complex
open scoped BigOperators Classical ComplexConjugate
noncomputable section
namespace Horizon.Fourier

/-- Totalized at zero; Fourier theorems below only use positive moduli. -/
def wave (d a k : ℕ) : ℂ :=
  if hd : d = 0 then 1 else
    letI : NeZero d := ⟨hd⟩
    ZMod.stdAddChar ((a : ZMod d)*(k : ZMod d))

theorem wave_std {d : ℕ} [NeZero d] (a k : ℕ) :
    wave d a k = ZMod.stdAddChar ((a : ZMod d)*(k : ZMod d)) := by
  simp [wave, NeZero.ne d]

theorem norm_wave (d a k : ℕ) : ‖wave d a k‖=1 := by
  by_cases hd : d = 0
  · simp [wave, hd]
  · letI : NeZero d := ⟨hd⟩
    rw [wave_std, ZMod.stdAddChar_apply]
    exact Circle.norm_coe _

private theorem translated_wave {d : ℕ} [NeZero d] (a x m j : ℕ) :
    wave d a (x+m*j)=wave d a x*(wave d a m)^j := by
  simp only [wave_std,Nat.cast_add,Nat.cast_mul,mul_add,AddChar.map_add_eq_mul]
  rw [←AddChar.map_nsmul_eq_pow]; congr 2; rw [nsmul_eq_mul]; ring

private theorem wave_power {d : ℕ} [NeZero d] (a j : ℕ) : wave d a j=(wave d a 1)^j := by
  simpa only [one_mul,zero_add,show wave d a 0=1 by rw [wave_std,Nat.cast_zero,mul_zero,AddChar.map_zero_eq_one],one_mul] using translated_wave (d:=d) a 0 1 j

theorem wave_orthogonal {d : ℕ} (hd : 0 < d) {a b : ℕ} (ha : a<d) (hb : b<d) :
    (∑ k ∈ range d,wave d a k*conj (wave d b k))=if a=b then (d : ℂ) else 0 := by
  by_cases hab : a=b
  · subst b; simp only [Complex.mul_conj',norm_wave,Complex.ofReal_one,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,ite_true]
  let _ : NeZero d := ⟨hd.ne'⟩
  let z := wave d a 1*conj (wave d b 1)
  have hn : z≠1 := by
    dsimp only [z]; rw [←Complex.inv_eq_conj (norm_wave ..),←div_eq_mul_inv,Ne,div_eq_one_iff_eq ((norm_ne_zero_iff.mp (by rw [norm_wave]; norm_num)))]
    intro he; simp only [wave_std,Nat.cast_one,mul_one,ZMod.injective_stdAddChar.eq_iff] at he
    exact hab (by simpa only [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using congrArg ZMod.val he)
  have hpow (a : ℕ) : (wave d a 1)^d=1 := by rw [←wave_power,wave_std,ZMod.natCast_self,mul_zero,AddChar.map_zero_eq_one]
  have hp : z^d=1 := by dsimp only [z]; rw [mul_pow,←map_pow,hpow,hpow,map_one,mul_one]
  have hz (k : ℕ) : wave d a k*conj (wave d b k)=z^k := by rw [wave_power (j:=k),wave_power (a:=b) (j:=k),map_pow]; exact (mul_pow ..).symm
  simp only [hz,geom_sum_eq hn,hp,sub_self,zero_div,ite_eq_right hab]

/-- Parseval for distinct natural residues. -/
theorem finite_parseval {d : ℕ} (hd : 0 < d) (A : Finset ℕ) (hA : A ⊆ range d) (f : ℕ → ℂ) :
    (∑ k ∈ range d,‖∑ a ∈ A,f a*wave d a k‖^2)=(d : ℝ)*∑ a ∈ A,‖f a‖^2 := by
  let F (k : ℕ) := ∑ a ∈ A,f a*wave d a k
  have hpoint (k : ℕ) : F k*conj (F k)=∑ a ∈ A,∑ b ∈ A,(f a*conj (f b))*(wave d a k*conj (wave d b k)) := by
    dsimp only [F]; simp only [map_sum,map_mul,Finset.sum_mul_sum]; apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; ring
  have he : (∑ k ∈ range d,F k*conj (F k))=(d : ℂ)*∑ a ∈ A,f a*conj (f a) := by
    simp only [hpoint]; rw [sum_comm,Finset.mul_sum]; apply sum_congr rfl; intro a ha
    rw [sum_comm]; simp_rw [←mul_sum]; apply (sum_eq_single_of_mem a ha ?_).trans
    · rw [wave_orthogonal hd (mem_range.mp (hA ha)) (mem_range.mp (hA ha)),ite_eq_left rfl]; ring
    · intro b hb hba; rw [wave_orthogonal hd (mem_range.mp (hA ha)) (mem_range.mp (hA hb)),ite_eq_right hba.symm,mul_zero]
  have hc := congrArg Complex.re he
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re,←Complex.ofReal_sum,←Complex.ofReal_natCast,←Complex.ofReal_mul] at hc
  exact hc

private theorem frequency_add {P : ℕ} [NeZero P] (i j a : ℕ) : wave P (i+j) a=wave P i a*wave P j a := by
  simp only [wave_std,Nat.cast_add,add_mul,AddChar.map_add_eq_mul]

def productCoeff (S : Finset ℕ) (I J : ℕ) (f g : ℕ → ℕ → ℂ) (u : ℕ) :=
  ∑ x ∈ S,∑ i ∈ range I,∑ j ∈ range J, if i+j=u then f x i*g x j else 0

theorem convolution_bessel (S : Finset ℕ) (I J P : ℕ) (hP : 0 < P) (hJ : J ≤ P)
    (hspan : ∀ i ∈ range I,∀ j ∈ range J,i+j<P) (f g : ℕ → ℕ → ℂ) {W : ℝ}
    (h : ∀ a ∈ range P,(∑ x ∈ S,‖∑ i ∈ range I,f x i*wave P i a‖^2) ≤ W) :
    (∑ u ∈ range P,‖productCoeff S I J f g u‖^2) ≤ W*(∑ x ∈ S,∑ j ∈ range J,‖g x j‖^2) := by
  let _ : NeZero P := ⟨hP.ne'⟩
  let F (x a : ℕ) := ∑ i ∈ range I,f x i*wave P i a
  let G (x a : ℕ) := ∑ j ∈ range J,g x j*wave P j a
  have hp (a : ℕ) : (∑ u ∈ range P,productCoeff S I J f g u*wave P u a)=∑ x ∈ S,F x a*G x a := by
    simp only [productCoeff,Finset.sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro x _
    dsimp only [F,G]; rw [sum_mul_sum,sum_comm]; apply sum_congr rfl; intro i hi; rw [sum_comm]; apply sum_congr rfl; intro j hj
    rw [sum_eq_single_of_mem (i+j) (mem_range.mpr (hspan i hi j hj)) (fun u _ hne => by rw [ite_eq_right hne.symm,zero_mul]),ite_eq_left rfl,frequency_add]; ring
  have hpoint (a : ℕ) (ha : a ∈ range P) : ‖∑ x ∈ S,F x a*G x a‖^2 ≤ W*∑ x ∈ S,‖G x a‖^2 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (fun x => F x a*G x a)) 2
    simp only [norm_mul] at hh
    exact hh.trans ((sum_mul_sq_le_sq_mul_sq S (fun x => ‖F x a‖) (fun x => ‖G x a‖)).trans (mul_le_mul_of_nonneg_right (h a ha) (sum_nonneg fun _ _ => sq_nonneg _)))
  have henergy : (∑ a ∈ range P,∑ x ∈ S,‖G x a‖^2)=(P : ℝ)*(∑ x ∈ S,∑ j ∈ range J,‖g x j‖^2) := by
    rw [sum_comm,Finset.mul_sum]; exact sum_congr rfl fun x _ => finite_parseval hP (range J) (range_mono hJ) (g x)
  apply le_of_mul_le_mul_left (a:=(P : ℝ)) _ (Nat.cast_pos.mpr hP)
  rw [←finite_parseval hP (range P) Subset.rfl]; simp only [hp]
  apply (sum_le_sum hpoint).trans_eq; rw [←mul_sum,henergy]; ring


noncomputable def reflected (K : Finset ℕ) (h : ℕ → ℂ) (a b x : ℕ) : ℂ :=
  if a-(x+b) ∈ K then h (a-(x+b)) else 0

noncomputable def corr (K : Finset ℕ) (f h : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ r ∈ K, f (n-r)*h r

/-- The finite change of variables, including the exclusion of truncated zero. -/
theorem reindex {M : Type*} [AddCommMonoid M] (K : Finset ℕ) (a b : ℕ)
    (hK : ∀ r ∈ K, 0 < r ∧ r+b ≤ a) (V : ℕ → ℕ → M) :
    (∑ x ∈ (range (a+1)).filter (fun x => a-(x+b) ∈ K), V x (a-(x+b))) =
      ∑ r ∈ K, V (a-(r+b)) r := by
  classical
  apply sum_bij' (fun x _ => a-(x+b)) (fun r _ => a-(r+b))
  · intro x hx
    exact (mem_filter.mp hx).2
  · intro r hr
    obtain ⟨hr0, hrb⟩ := hK r hr
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), ?_⟩
    rw [show a-(a-(r+b)+b)=r by omega]
    exact hr
  · intro x hx
    have hp := (hK _ (mem_filter.mp hx).2).1
    omega
  · intro r hr
    have hb := (hK r hr).2
    omega
  · intro x hx
    have hp := (hK _ (mem_filter.mp hx).2).1
    rw [show a-(a-(x+b)+b)=x by omega]

/-- Exact population energy; no Mangoldt factor is used. -/
theorem reflected_energy (K : Finset ℕ) (h : ℕ → ℂ) (a b : ℕ)
    (hK : ∀ r ∈ K, 0 < r ∧ r+b ≤ a) :
    (∑ x ∈ range (a+1), ‖reflected K h a b x‖^2) = ∑ r ∈ K, ‖h r‖^2 := by
  classical
  rw [←reindex K a b hK (fun _ r => ‖h r‖^2), sum_filter]
  apply sum_congr rfl
  intro x hx
  unfold reflected
  split_ifs <;> simp

/-- Each reflected row is the desired convolution. -/
theorem entry (K : Finset ℕ) (f h : ℕ → ℂ) (a b z : ℕ)
    (hK : ∀ r ∈ K, 0 < r ∧ r+b ≤ a) :
    (∑ x ∈ range (a+1), f (x+b+z)*reflected K h a b x) = corr K f h (a+z) := by
  classical
  have he := reindex K a b hK (fun x r => f (x+b+z)*h r)
  rw [sum_filter] at he
  calc
    _ = ∑ x ∈ range (a+1), if a-(x+b) ∈ K then f (x+b+z)*h (a-(x+b)) else 0 := by
      simp only [reflected, mul_ite, mul_zero]
    _ = _ := he
    _ = _ := by
      unfold corr
      apply sum_congr rfl
      intro r hr
      have hb := (hK r hr).2
      rw [show a-(r+b)+b+z=a+z-r by omega]

/-- General finite reflection, using the upstream DFT contraction directly.
The input spectrum is the actual finite Fourier polynomial, not a Parseval axiom. -/
theorem reflected_square_any (K : Finset ℕ) (f h : ℕ → ℂ) (a q H : ℕ)
    (hH : 0 < H) (hK : ∀ r ∈ K, 0 < r ∧ r+q*H ≤ a)
    (W : ℝ) (hW : 0 ≤ W)
    (hs : ∀ v ∈ range (4*H),
      (∑ x ∈ range (a+1), ‖∑ i ∈ range (2*H), f (x+q*i)*wave (4*H) i v‖^2) ≤ W) :
    (H : ℝ)^2 * (∑ k ∈ range H, ‖corr K f h (a+q*k)‖^2) ≤
      W * ((H : ℝ) * ∑ r ∈ K, ‖h r‖^2) := by
  classical
  let S := range (a+1)
  let F (x i : ℕ) := f (x+q*i)
  let G (x j : ℕ) := reflected K h a (q*(H-1-j)) x
  let D := productCoeff S (2*H) H F G
  have hb (j : ℕ) (r : ℕ) (hr : r ∈ K) : 0 < r ∧ r+q*(H-1-j) ≤ a := by
    exact ⟨(hK r hr).1, (Nat.add_le_add_left (Nat.mul_le_mul_left q (by omega : H-1-j ≤ H)) r).trans (hK r hr).2⟩
  have hDFT := convolution_bessel S (2*H) H (4*H) (by omega) (by omega)
    (fun i hi j hj => by have hi' := mem_range.mp hi; have hj' := mem_range.mp hj; omega) F G hs
  have hg : (∑ x ∈ S, ∑ j ∈ range H, ‖G x j‖^2) = (H : ℝ)*∑ r ∈ K, ‖h r‖^2 := by
    rw [sum_comm]
    calc
      _ = ∑ _j ∈ range H, ∑ r ∈ K, ‖h r‖^2 := by
        apply sum_congr rfl
        intro j hj
        exact reflected_energy K h a (q*(H-1-j)) (hb j)
      _ = _ := by simp [nsmul_eq_mul]
  have hd (k : ℕ) (hk : k ∈ range H) : D (H-1+k) = (H : ℂ)*corr K f h (a+q*k) := by
    have hk' := mem_range.mp hk
    unfold D productCoeff
    calc
      _ = ∑ x ∈ S, ∑ j ∈ range H, F x (H-1-j+k)*G x j := by
        apply sum_congr rfl
        intro x hx
        rw [sum_comm]
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        rw [sum_eq_single_of_mem (H-1-j+k) (mem_range.mpr (by omega))]
        · rw [if_pos (by omega : H-1-j+k+j=H-1+k)]
        · intro i hi hn
          rw [if_neg (by omega : ¬ i+j=H-1+k)]
      _ = ∑ _j ∈ range H, corr K f h (a+q*k) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j hj
        dsimp [F,G,S]
        simp only [Nat.mul_add, ←Nat.add_assoc]
        exact entry K f h a (q*(H-1-j)) (q*k) (hb j)
      _ = _ := by simp [nsmul_eq_mul]
  have hin : Set.InjOn (fun k : ℕ => H-1+k) (range H : Set ℕ) :=
    fun _ _ _ _ hh => Nat.add_left_cancel hh
  have hsub : (range H).image (fun k => H-1+k) ⊆ range (4*H) := by
    intro u hu
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
    have hh := mem_range.mp hk
    exact mem_range.mpr (by omega)
  have hle := sum_le_sum_of_subset_of_nonneg (f:=fun u => ‖D u‖^2) hsub (fun _ _ _ => sq_nonneg _)
  rw [sum_image hin] at hle
  have htotal : (∑ u ∈ range (4*H), ‖D u‖^2) ≤ W * ((H : ℝ)*∑ r ∈ K, ‖h r‖^2) := by
    change (∑ u ∈ range (4*H), ‖productCoeff S (2*H) H F G u‖^2) ≤ _
    exact hDFT.trans (by rw [hg])
  apply le_trans _ (hle.trans htotal)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro k hk
  rw [hd k hk, norm_mul, Complex.norm_natCast, mul_pow]


end Horizon.Fourier
