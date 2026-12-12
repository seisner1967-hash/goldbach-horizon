/- SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach.tech contributors, CGandGameEngineLearner/goldbach-proofs,
commit 2aff6265af6c0060b2ee34550e0ac418d99ac450,
lean/Conjectures/Goldbach/GrhGoldbachExceptionDensity.lean, lines 4958–5046.
Changes: bridge to Horizon's positive Fourier phase and historical truncatedSingular;
remove the auxiliary arc integral I; add wider-prime-cutoff Rankin estimate.
The original pinned file is unmodified. Candidate, not compiled. -/
import HorizonRamanujanL1

open Finset Complex ArithmeticFunction
open scoped BigOperators Classical ComplexConjugate
noncomputable section
namespace Horizon.SingularBridge
open Horizon.Ramanujan Horizon.Fourier Horizon.Frequency Horizon.DampedModel
open GoldbachDensity

/-- Positive and negative rational phases are complex conjugates. -/
theorem rationalPhase_conj (n q a : ℕ) :
    GoldbachDensity.rationalPhase n q a = conj (wave q a n) := by
  rw [wave_phase, ← Horizon.ChannelMain.phase_neg_conj]
  unfold GoldbachDensity.rationalPhase phase
  congr 1
  push_cast
  ring

/-- The public upstream squarefree Ramanujan identity also holds with our sign. -/
theorem positive_ramanujan_support (n : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ramanujan (modulusOf S) n = ∏ p ∈ S, ((if p ∣ n then (p : ℂ) else 0) - 1) := by
  have h := GoldbachDensity.squarefree_ramanujan_sum S hS n
  change (∑ a ∈ (range (modulusOf S)).filter (fun a => a.Coprime (modulusOf S)),
    GoldbachDensity.rationalPhase n (modulusOf S) a) = _ at h
  have he : (range (modulusOf S)).filter (fun a => a.Coprime (modulusOf S)) = reducedNumerators (modulusOf S) := by
    ext a
    simp only [reducedNumerators, mem_filter, Nat.coprime_comm]
  rw [he] at h
  simp_rw [rationalPhase_conj] at h
  rw [← map_sum] at h
  have hh := congrArg (fun z : ℂ => conj z) h
  have hh' : (∑ a ∈ reducedNumerators (modulusOf S), wave (modulusOf S) a n) =
      conj (∏ p ∈ S, ((if p ∣ n then (p : ℂ) else 0) - 1)) := by simpa using hh
  unfold ramanujan
  rw [hh', map_prod]
  -- Conjugation fixes each real factor.
  apply prod_congr rfl
  intro p hp
  split_ifs <;> simp

/-- The actual summand used in Horizon's complex truncation. -/
def coeff (n q : ℕ) : ℂ :=
    moebiusWeight q * ((ArithmeticFunction.moebius q : ℂ)/(q.totient : ℂ)) * ramanujan q n

theorem totient_primeSupport {S : Finset ℕ} (hS : ∀ p∈S, Nat.Prime p) :
    (modulusOf S).totient = ∏ p∈S,(p-1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [modulusOf]
  | insert p S hp ih =>
    have hP := hS p (mem_insert_self ..)
    have hS' q hq := hS q (mem_insert_of_mem hq)
    change (∏ q ∈ insert p S,q).totient = _
    rw [prod_insert hp,prod_insert hp,Nat.totient_mul,Nat.totient_prime hP,← ih hS']
    · rfl
    · apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hP (hS' q hq)).mpr (fun e => hp (e ▸ hq))

theorem coeff_support (n : ℕ) {S : Finset ℕ} (hS : ∀ p∈S, Nat.Prime p) :
    coeff n (modulusOf S) = (localProduct n S : ℂ) := by
  let q := modulusOf S
  have hF : q.primeFactors = S := Nat.primeFactors_prod hS
  have hsquare : Squarefree q := by
    have hh := Nat.squarefree_prod_primeFactors q
    rw [hF] at hh
    exact hh
  have hμ : (((moebius q:ℤ):ℂ))^2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree hsquare
  have hφ : (q.totient:ℂ) = ∏ p∈S, ((p:ℂ)-1) := by
    rw [show q.totient = ∏ p∈S,(p-1) from totient_primeSupport hS,Nat.cast_prod]
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (hS p hp).one_le,Nat.cast_one]
  have hR : ramanujan q n =
      ∏ p ∈ S, ((if p ∣ n then (p : ℂ) else 0)-1) := positive_ramanujan_support n S hS
  change coeff n q = _
  unfold coeff moebiusWeight
  rw [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast, ← pow_two,
    div_pow, hμ, hR, hφ, ← Finset.prod_pow]
  unfold localProduct
  push_cast
  rw [one_div_mul_eq_div,← Finset.prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  by_cases h : p∣n
  · simp [localTerm,h,field]
  · simp [localTerm,h]

theorem coeff_nonSquarefree (n : ℕ) {q : ℕ} (h : ¬Squarefree q) :
    coeff n q = 0 := by
  simp [coeff,moebiusWeight,moebius_eq_zero_of_not_squarefree h]

theorem sum_moduli_by_support (n P : ℕ) (I : ℕ → ℂ) :
    (∑ q ∈ Icc 1 P, coeff n q * I q) =
      ∑ s ∈ (primesThrough P).powerset, if modulusOf s ≤ P then
        (localProduct n s : ℂ)*I (modulusOf s) else 0 := by
  classical
  let T := (Icc 1 P).filter Squarefree
  let U := ((primesThrough P).powerset).filter (fun s => modulusOf s ≤ P)
  have hprime {s : Finset ℕ} (hs : s ∈ U) : ∀ p∈s,Nat.Prime p :=
    fun p hp => (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hs).1) hp)).2
  have hF {s : Finset ℕ} (hs : s ∈ U) : (modulusOf s).primeFactors = s :=
    Nat.primeFactors_prod (hprime hs)
  have heq : T = U.image modulusOf := by
    ext q
    constructor
    · intro h
      obtain ⟨hi,hsq⟩ := mem_filter.mp h
      obtain ⟨hql,hqu⟩ := mem_Icc.mp hi
      have he : modulusOf q.primeFactors = q := Nat.prod_primeFactors_of_squarefree hsq
      refine mem_image.mpr ⟨q.primeFactors,mem_filter.mpr ⟨mem_powerset.mpr ?_,by rwa [he]⟩,he⟩
      intro p hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hqu)),
        (Nat.mem_primeFactors.mp hp).1⟩
    · intro h
      obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      have hsqp := Nat.squarefree_prod_primeFactors (modulusOf s)
      rw [hF hs] at hsqp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨prod_pos (fun p hp => (hprime hs p hp).pos),
        (mem_filter.mp hs).2⟩,hsqp⟩
  have hinj : Set.InjOn modulusOf (U:Set (Finset ℕ)) := by
    intro s hs t ht he
    exact (hF hs).symm.trans ((congrArg Nat.primeFactors he).trans (hF ht))
  calc
    _ = ∑ q ∈ T, coeff n q * I q := by
      symm
      apply sum_subset (filter_subset ..)
      intro q hq hnq
      have hs : ¬Squarefree q := fun h => hnq (mem_filter.mpr ⟨hq,h⟩)
      simp [coeff_nonSquarefree n hs]
    _ = ∑ s ∈ U, coeff n (modulusOf s) * I (modulusOf s) := by
      rw [heq,sum_image hinj]
    _ = ∑ s ∈ U, (localProduct n s:ℂ)*I (modulusOf s) :=
      sum_congr rfl (fun s hs => by rw [coeff_support n (hprime hs)])
    _ = _ := sum_filter ..

/-- Exact bridge, with the two argument orders and the real/complex cast explicit. -/
theorem truncatedSingular_eq_upstream (D N : ℕ) :
    Horizon.ChannelMain.truncatedSingular D N = (GoldbachDensity.truncatedSingular N D : ℂ) := by
  have h := sum_moduli_by_support N D (fun _ => (1 : ℂ))
  simp only [mul_one] at h
  unfold Horizon.ChannelMain.truncatedSingular GoldbachDensity.truncatedSingular
  push_cast
  change (∑ d ∈ Icc 1 D, coeff N d) = _
  rw [h]
  apply sum_congr rfl
  intro s _
  split_ifs <;> simp

/-- The certified Rankin error is now a bound on the historical truncation. -/
theorem truncatedSingular_finite_error {eps : ℝ} (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N D : ℕ), 0 < N → 0 < D →
      ‖(((∏ p ∈ primesThrough D, (1+localTerm N p)) : ℝ) : ℂ) -
        Horizon.ChannelMain.truncatedSingular D N‖ ≤ C*(N : ℝ)^eps/Real.sqrt D := by
  obtain ⟨C,hC,h⟩ := GoldbachDensity.truncated_singular_error heps
  refine ⟨C,hC,?_⟩
  intro N D hN hD
  rw [truncatedSingular_eq_upstream, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h N D hN hD

/-- Positivity of the denominator truncation with an explicit small-tail condition.
    No requirement N ≤ D^4 (which fails at the Horizon cutoff). -/
theorem truncatedSingular_lower (D N : ℕ) (hD : 2 ≤ D) (hN : Even N)
    (E : ℝ) (he : |(∏ p ∈ primesThrough D, (1+localTerm N p)) -
        GoldbachDensity.truncatedSingular N D| ≤ E) :
    1-E ≤ (Horizon.ChannelMain.truncatedSingular D N).re := by
  have h := GoldbachDensity.singular_product_lower hN D hD
  have hd0 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hd : 0 < (D : ℝ)-1 := sub_pos.mpr hd0
  have h1 : (1 : ℝ) ≤ (D : ℝ)/((D : ℝ)-1) := (le_div_iff₀ hd).2 (by linarith)
  rw [truncatedSingular_eq_upstream, Complex.ofReal_re]
  linarith [le_abs_self ((∏ p ∈ primesThrough D, (1+localTerm N p)) - GoldbachDensity.truncatedSingular N D)]

/-- The same Rankin proof works with a prime cutoff P independent of D.
    This is useful when taking the limit P → ∞ at fixed D. -/
def supportTrunc (N D P : ℕ) : ℝ :=
  ∑ s ∈ (primesThrough P).powerset, if modulusOf s ≤ D then localProduct N s else 0

theorem supportTrunc_stable (N D P : ℕ) (hDP : D ≤ P) :
    supportTrunc N D P = GoldbachDensity.truncatedSingular N D := by
  unfold supportTrunc GoldbachDensity.truncatedSingular
  symm
  apply sum_subset
  · apply powerset_mono.mpr
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp (mem_filter.mp hp).1; omega), (mem_filter.mp hp).2⟩
  · intro s hs hnot
    have hprime : ∀ p ∈ s, Nat.Prime p := fun p hp => (mem_filter.mp ((mem_powerset.mp hs) hp)).2
    have hpos : 0 < modulusOf s := prod_pos fun p hp => (hprime p hp).pos
    have hbig : ¬ modulusOf s ≤ D := by
      intro hsmall
      apply hnot
      apply mem_powerset.mpr
      intro p hp
      have hdvd : p ∣ modulusOf s := dvd_prod_of_mem id hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd hpos hdvd).trans hsmall)), hprime p hp⟩
    simp [hbig]

theorem wider_rankin_error {eps : ℝ} (heps : 0 < eps) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N D P : ℕ), 0 < N → 0 < D → D ≤ P →
      |(∏ p ∈ primesThrough P, (1+localTerm N p)) - GoldbachDensity.truncatedSingular N D|
        ≤ C*(N : ℝ)^eps/Real.sqrt D := by
  obtain ⟨C,hC,hbound⟩ := GoldbachDensity.weighted_euler_bound heps
  refine ⟨C,hC,?_⟩
  intro N D P hN hD hDP
  have hs : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  rw [← supportTrunc_stable N D P hDP, supportTrunc, Finset.prod_one_add, ← sum_sub_distrib]
  apply (le_div_iff₀' hs).2
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) hs.le)
  rw [mul_sum]
  apply le_trans _ ((GoldbachDensity.weighted_singular_sum N P).le.trans (hbound N P hN))
  apply sum_le_sum
  intro s hsm
  split_ifs with h
  · simp only [localProduct, sub_self, abs_zero, mul_zero]; positivity
  · rw [sub_zero]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast (not_le.mp h).le)) (abs_nonneg _)

end Horizon.SingularBridge
