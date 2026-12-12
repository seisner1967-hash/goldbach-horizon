/- SPDX-License-Identifier: Apache-2.0
Derived from Goldbach.tech contributors, CGandGameEngineLearner/goldbach-proofs,
commit 2aff6265af6c0060b2ee34550e0ac418d99ac450,
lean/Conjectures/Goldbach/GrhGoldbachExceptionDensity.lean, lines 6119–6233 and 6324–6340.
Changes (HORIZON, 2026-12-11): preserve the logarithmic loss rather than X^eta;
require GRH only for primitive characters; rename the two declarations and put
in Horizon.LogArcs. Original source and provenance remain unmodified in upstream/.
Candidate, not compiled in the author environment. See LICENSE and upstream/ORIGIN.txt.
-/
import upstream.GrhGoldbachExceptionDensity
import HorizonGlobalNorm
import HorizonStrideModel
import HorizonQuarterArithmetic

open scoped BigOperators Classical
noncomputable section
namespace Horizon.LogArcs
open Complex Real ArithmeticFunction GoldbachDensityCircle GoldbachDensity

theorem additive_dirichlet_arc_log_bound
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      χ.IsPrimitive → 0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2) :
    ∃ C : ℝ, 0<C ∧ ∀ {X : ℝ} {q : ℕ} [NeZero q] {b : ℝ}, 256≤X →
      (q:ℝ)≤Real.sqrt X → |b| ≤ (2/Real.sqrt X)/q → ∀ g : ZMod q → ℂ, (∀ u, ‖g u‖=1) →
      let z : ℂ := ((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*I
      ‖(∑' n : ℕ, g (n:ZMod q)*((vonMangoldt n:ℂ)*Complex.exp (-(z*n)))) -
        charCoefficient (fun u : (ZMod q)ˣ => g (u:ZMod q)) 1*z⁻¹‖ ≤ C*(X^(3/4:ℝ)*(1+Real.log X)) := by
  obtain ⟨C,hC,hprimitive⟩ := primitive_smoothedTwist_bound
  let J := Real.log (3+4*Real.pi)+3
  let A := 20/Real.log 2
  let K := Real.sqrt (1+4*Real.pi)
  have hJ₀ : 0≤Real.log (3+4*Real.pi) := Real.log_nonneg (by linarith [Real.pi_pos])
  have hJ : 0<J := by dsimp [J]; positivity
  have hA : 0<A := by dsimp [A]; positivity [Real.log_pos (by norm_num : (1:ℝ)<2)]
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨2*A+C*K*J,by positivity,?_⟩
  intro X q _ b hX hqs hb g hg
  let z : ℂ := ((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*I
  let T := ‖z‖/z.re
  let U := ‖z‖^(-(1/2):ℝ)*T
  let L := Real.log ((q:ℝ)*(2+T))+2
  let P := X^(1/4:ℝ)
  let V := 1+Real.log X
  have hX₁ : 1≤X := by linarith
  have hx : 0<X := by linarith
  have hq : 1≤(q:ℝ) := by exact_mod_cast NeZero.one_le (n:=q)
  have hqp : 0<(q:ℝ) := by linarith
  have hP : 1≤P := Real.one_le_rpow hX₁ (by norm_num)
  have hV : 1≤V := by dsimp [V]; linarith [Real.log_nonneg hX₁]
  have hroot : 16≤Real.sqrt X := (Real.le_sqrt (by norm_num) hx.le).2 (by norm_num; linarith)
  have hrootX : Real.sqrt X ≤ X := by
    rw [Real.sqrt_eq_rpow]
    simpa using Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num : (1/2:ℝ)≤1)
  have hz : z.re=X⁻¹ := by simp [z,Complex.mul_re,Complex.mul_im]
  have hzpos : 0<z.re := hz ▸ inv_pos.mpr hx
  have hzbd : ‖z‖≤1 := by
    have hab : |b| ≤ 1/8 := calc
      _ ≤ (2/Real.sqrt X)/q := hb
      _ ≤ 2/Real.sqrt X := div_le_self (by positivity) hq
      _ ≤ _ := (div_le_iff₀ (by linarith : 0<Real.sqrt X)).mpr (by linarith)
    have hi : X⁻¹≤1/256 := by
      rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hX
    have hn : ‖z‖ ≤ X⁻¹+2*Real.pi*|b| := by
      apply (norm_sub_le _ _).trans_eq
      simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,abs_of_pos Real.pi_pos]
    nlinarith only [hn,hi,mul_le_mul_of_nonneg_left hab (show 0≤2*Real.pi by positivity),Real.pi_lt_d2]
  have hT : 1≤T := (one_le_div hzpos).2 (Complex.re_le_norm z)
  have hU : 0≤U := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by linarith)
  have hL : 0≤L := by
    have h := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith : 1≤2+T))
    dsimp [L]; linarith
  have hmain := mellin_scale_on_dirichlet_arc hX₁ (NeZero.pos q) hqs hb
  change Real.sqrt q * U ≤ K*X^(3/4:ℝ) ∧ (q:ℝ)*(2+T)≤(3+4*Real.pi)*Real.sqrt X at hmain
  have hlog : L ≤ J*V := by
    have h0 : 0<(q:ℝ)*(2+T) := mul_pos hqp (by linarith)
    have hfac : 0<3+4*Real.pi := by positivity
    have hh := Real.log_le_log h0 (hmain.2.trans (mul_le_mul_of_nonneg_left hrootX hfac.le))
    rw [Real.log_mul hfac.ne' hx.ne'] at hh
    have hlogX₀ : 0 ≤ Real.log X := Real.log_nonneg hX₁
    have hprod := mul_nonneg hJ₀ hlogX₀
    dsimp only [J,L,V]
    nlinarith only [hh,hJ₀,hlogX₀,hprod]
  have hφ : Real.sqrt q.totient ≤ Real.sqrt q := Real.sqrt_le_sqrt (by exact_mod_cast Nat.totient_le q)
  have hsP : Real.sqrt q ≤ P := by
    apply (Real.sqrt_le_sqrt hqs).trans_eq
    dsimp [P]; simp_rw [Real.sqrt_eq_rpow]; rw [← Real.rpow_mul hx.le]; norm_num
  have hmass : badMass q X ≤ A*P^2 := by
    have hlogq := Real.log_le_log hqp (hqs.trans hrootX)
    have H := Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ)<1/4)
    have hlogX : Real.log X≤4*P := by simpa only [P,div_div_eq_mul_div,div_one,mul_comm] using H
    have hl₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
    have hlex : Real.log X+1 ≤ 5*P := by linarith
    apply (badMass_bound q hX₁).trans
    apply (mul_le_mul (div_le_div_of_nonneg_right (hlogq.trans hlogX) hl₂.le) hlex
      (by linarith [Real.log_nonneg hX₁]) (by positivity)).trans_eq
    dsimp [A]; ring
  let w := fun n : ℕ => (vonMangoldt n:ℂ)*Complex.exp (-(z*n))
  have hw (n : ℕ) : ‖w n‖ = ‖mangoldtWeight X n‖ := by
    simp only [w,norm_mul,Complex.norm_exp,damped_norm,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg vonMangoldt_nonneg,Complex.neg_re]
    rw [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero,hz]
    congr 2; ring
  have hprim (d : ℕ) [NeZero d] (hd : d ∣ q) (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive) :
      ‖sequenceTwist χ w-(if χ=1 then z⁻¹ else 0)‖ ≤ C*U*L := by
    have heq : sequenceTwist χ w = smoothedTwist χ z := by
      simp only [sequenceTwist,smoothedTwist,w,mul_assoc]
    rw [heq]
    have hdl : 0<(d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
    have hdq : (d:ℝ)≤q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) hd
    apply (hprimitive d χ hp (fun s hs ht hzero => hGRH d χ s hp hs ht hzero) z hzpos hzbd).trans
    exact mul_le_mul_of_nonneg_left (add_le_add (Real.log_le_log (mul_pos hdl (by linarith : 0<2+T))
      (mul_le_mul_of_nonneg_right hdq (by linarith))) (le_refl 2)) (mul_nonneg hC.le hU)
  have hsum := additive_from_primitive q g hg hX₁ w hw z⁻¹ (C*U*L) (by positivity) hprim
  have hbad₀ : 0≤badMass q X := tsum_nonneg fun n => by split_ifs <;> positivity [vonMangoldt_nonneg (n:=n)]
  have hP3 : P^3 = X^(3/4:ℝ) := by
    dsimp [P]; rw [← Real.rpow_mul_natCast hx.le]; norm_num
  have hsmall : (1+Real.sqrt q.totient)*badMass q X ≤ 2*A*X^(3/4:ℝ) := by
    have hbound : 1+Real.sqrt q.totient ≤ 2*P := by linarith [hφ.trans hsP]
    apply (mul_le_mul hbound hmass hbad₀ (by linarith)).trans_eq
    rw [← hP3]; ring
  have hbig : Real.sqrt q.totient*(C*U*L) ≤ C*K*J*(X^(3/4:ℝ)*V) := by
    have hbase := (mul_le_mul_of_nonneg_right hφ hU).trans hmain.1
    calc
      _ = C*((Real.sqrt q.totient*U)*L) := by ring
      _ ≤ C*((K*X^(3/4:ℝ))*(J*V)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hbase hlog hL (mul_pos hK (Real.rpow_pos_of_pos hx _)).le) hC.le
      _ = _ := by ring
  apply hsum.trans
  calc
    _ = (1+Real.sqrt q.totient)*badMass q X+Real.sqrt q.totient*(C*U*L) := by ring
    _ ≤ 2*A*X^(3/4:ℝ)+C*K*J*(X^(3/4:ℝ)*V) := add_le_add hsmall hbig
    _ ≤ (2*A+C*K*J)*(X^(3/4:ℝ)*V) := by
      nlinarith only [mul_le_mul_of_nonneg_left hV (show 0≤2*A*X^(3/4:ℝ) by positivity)]
    _ = _ := rfl


theorem rational_arc_log_error (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    χ.IsPrimitive → 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2) :
    ∃ C : ℝ, 0<C ∧ ∀ (X : ℝ) (i : ℕ × ℕ) (b : ℝ), 256 ≤ X → 0 < i.1 → i.2.Coprime i.1 →
      (i.1:ℝ) ≤ Real.sqrt X → |b| ≤ (2/Real.sqrt X)/i.1 →
      ‖positiveFrequencySeries (mangoldtWeight X) ((b+arcCenter i:ℝ):AddCircle (1:ℝ)) -
        majorProfile X i.1 b‖ ≤ C * (X^(3/4:ℝ)*(1+Real.log X)) := by
  obtain ⟨C,hC,H⟩ := additive_dirichlet_arc_log_bound hGRH
  refine ⟨C,hC,?_⟩
  rintro X ⟨q,a⟩ b hX hq hcop hqs hb
  have : NeZero q := ⟨hq.ne'⟩
  have h := H hX hqs hb (rationalAdditivePhase q a) (norm_rationalAdditivePhase q a)
  dsimp only at h ⊢
  rw [rationalAdditive_principal q a hcop] at h
  rw [local_mangoldt_sum,majorProfile,div_eq_mul_inv _ (((X⁻¹:ℝ):ℂ)-2*(Real.pi:ℂ)*(b:ℂ)*I)]
  exact h


/-- Elementary logarithmic totient ratio, with no Mertens theorem. -/
theorem totient_ratio_log (q : ℕ) (hq : 0 < q) :
    (q : ℝ)/(q.totient : ℝ) ≤ Real.exp 6*(1+Real.log (q : ℝ)) := by
  classical
  rw [← Horizon.Ramanujan.sum_moebius_sq_div_totient]
  apply le_trans _ (Horizon.Ramanujan.full_model_coeff_sum_le q hq)
  have hsub : q.divisors ⊆ Finset.Icc 1 q := by
    intro d hd
    obtain ⟨hdq, _⟩ := Nat.mem_divisors.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdq hq, Nat.le_of_dvd hq hdq⟩
  calc
    _ = ∑ d ∈ q.divisors, (d.totient : ℝ)*‖Horizon.Ramanujan.moebiusWeight d‖^2 := by
      apply Finset.sum_congr rfl
      intro d hd
      exact (Horizon.Ramanujan.moebiusWeight_energy
        (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hq)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by
      intro d hd hnot
      positivity)

/-- Large-denominator (or far-center) arc profile with explicit logarithmic loss. -/
theorem minor_profile_log {X : ℝ} {q Q : ℕ} {b : ℝ} (hX : 0 < X)
    (hq : 0 < q) (hQ : 0 < Q) (hmin : Q < q ∨ (Q : ℝ) < (q : ℝ)*X*|b|) :
    ‖majorProfile X q b‖ ≤ (Real.exp 6*(1+Real.log (q : ℝ)))*(X/(Q : ℝ)) := by
  exact (minor_profile_le_ratio hX hq hQ hmin).trans
    (mul_le_mul_of_nonneg_right (totient_ratio_log q hq) (by positivity))

end Horizon.LogArcs
