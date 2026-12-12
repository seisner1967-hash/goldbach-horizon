/- SPDX-License-Identifier: Apache-2.0
T263-F2: uniform finite frequency bound from the certified prefix theorem.
Candidate, not compiled in the authoring environment. -/
import HorizonBlockAssembly
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.Frequency
open Horizon.Ramanujan Horizon.Prachar

def residual (D n : ℕ) : ℂ := mangoldtC n-fullModel D n

def middleScale (X : ℕ) : ℕ := X+X/2

def shiftStart (q r b x : ℕ) : ℕ := x+q*b-q*r

def prefixBudget (C : ℝ) (Y D R : ℕ) (δ : ℝ) : ℝ :=
  4*((∑ Z ∈ fourScales Y,C*(Z : ℝ)*(R : ℝ)*(1+Real.log (Z : ℝ))^4)+
    (R : ℝ)^2*defectEnergy Y)+12*(R : ℝ)^2*(Y : ℝ)*δ+
    2*((2*(Y : ℝ)+1)+(D : ℝ)^4)*((R : ℝ)*(Real.exp 6*(1+Real.log (D : ℝ))))

theorem prefixBudget_nonneg (C δ : ℝ) (Y D R : ℕ) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hD : 1 ≤ D) : 0 ≤ prefixBudget C Y D R δ := by
  have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  unfold prefixBudget defectEnergy
  positivity

/-- A single enlarged scale covers both forward and backward shifts. -/
theorem shiftStart_bounds (X q T r b x : ℕ) (hr : r ≤ T) (hb : b ≤ T)
    (hsmall : 100*(q*T) ≤ X) (hx : X/5 ≤ x) (hx' : x ≤ 2*X) :
    q*r ≤ x ∧ middleScale X/8 ≤ shiftStart q r b x ∧
      shiftStart q r b x ≤ 2*middleScale X := by
  have hqr : q*r ≤ q*T := Nat.mul_le_mul_left q hr
  have hqb : q*b ≤ q*T := Nat.mul_le_mul_left q hb
  unfold middleScale shiftStart
  omega

theorem shiftStart_sum (S : Finset ℕ) (f : ℕ → ℂ) (q r b j : ℕ)
    (hx : ∀ x ∈ S, q*r ≤ x) :
    energy S (fun x => partialSum (fun i => f (x+q*(b+r*i))) j) =
      energy (S.image (shiftStart q r b))
        (fun y => ∑ i ∈ range j,f (y+(q*r)*(i+1))) := by
  have hi : Set.InjOn (shiftStart q r b) (S : Set ℕ) := by
    intro x hx' y hy' hxy
    have h1 := hx x hx'
    have h2 := hx y hy'
    change x+q*b-q*r = y+q*b-q*r at hxy
    omega
  unfold energy
  rw [sum_image hi]
  apply sum_congr rfl
  intro x hxs
  have he : partialSum (fun i => f (x+q*(b+r*i))) j =
      ∑ i ∈ range j,f (shiftStart q r b x+(q*r)*(i+1)) := by
    unfold partialSum
    apply sum_congr rfl
    intro i _
    show f (x+q*(b+r*i)) = f (shiftStart q r b x+(q*r)*(i+1))
    congr 1
    have hh : q*r ≤ x+q*b := (hx x hxs).trans (Nat.le_add_right _ _)
    have hshift : shiftStart q r b x+q*r=x+q*b := Nat.sub_add_cancel hh
    calc
      _ = x+q*b+(q*r)*i := by ring
      _ = (shiftStart q r b x+q*r)+(q*r)*i := by rw [hshift]
      _ = _ := by ring
  dsimp only
  rw [he]

/-- Uniformising the finite budget only requires δ ≥ the tail at the actual stride. -/
theorem prefixBudget_mono (C δ : ℝ) (m D J Y R : ℕ) (hC : 0 ≤ C)
    (hD : 1 ≤ D) (hJ : J ≤ R) (hδ : delta m D ≤ δ) :
    4*((∑ Z ∈ fourScales Y,C*(Z : ℝ)*(J : ℝ)*(1+Real.log (Z : ℝ))^4)+
      (J : ℝ)^2*defectEnergy Y)+12*(J : ℝ)^2*(Y : ℝ)*delta m D+
      2*((2*(Y : ℝ)+1)+(D : ℝ)^4)*((J : ℝ)*(Real.exp 6*(1+Real.log (D : ℝ))))
      ≤ prefixBudget C Y D R δ := by
  have hJR : (J : ℝ) ≤ R := by exact_mod_cast hJ
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg J) hJR 2
  have hd : 0 ≤ delta m D := delta_nonneg m D
  have hdef : 0 ≤ defectEnergy Y := by unfold defectEnergy; positivity
  have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  have hsum : (∑ Z ∈ fourScales Y,C*(Z : ℝ)*(J : ℝ)*(1+Real.log (Z : ℝ))^4) ≤
      ∑ Z ∈ fourScales Y,C*(Z : ℝ)*(R : ℝ)*(1+Real.log (Z : ℝ))^4 := by
    apply sum_le_sum
    intro Z hZ
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJR (by positivity)) (by positivity)
  have htail : 12*(J : ℝ)^2*(Y : ℝ)*delta m D ≤ 12*(R : ℝ)^2*(Y : ℝ)*δ := by
    calc
      _ ≤ 12*(R : ℝ)^2*(Y : ℝ)*delta m D := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity)) hd
      _ ≤ _ := mul_le_mul_of_nonneg_left hδ (by positivity)
  have hnondiv : 2*((2*(Y : ℝ)+1)+(D : ℝ)^4)*((J : ℝ)*(Real.exp 6*(1+Real.log (D : ℝ)))) ≤
      2*((2*(Y : ℝ)+1)+(D : ℝ)^4)*((R : ℝ)*(Real.exp 6*(1+Real.log (D : ℝ)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJR (by positivity)) (by positivity)
  unfold prefixBudget
  linarith [mul_le_mul_of_nonneg_right hs hdef]

/-- Finite T263-F: arbitrary frequency, every shorter prefix, either indexing offset.
The only analytic parameter is PracharReducedPrefix. δ is an explicit uniform
upper bound for the omitted divisors at steps ≤ qR, not an analytic axiom. -/
theorem frequency_energy_four_windows (h : PracharReducedPrefix) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q T R D N ε : ℕ) (δ α : ℝ) (S : Finset ℕ),
      0 < q → 0 < R → R*R ≤ T → N ≤ T → ε ≤ 1 → 100*(q*T) ≤ X → 1 ≤ D →
      0 ≤ δ → (∀ m : ℕ, 0 < m → m ≤ q*R → delta m D ≤ δ) →
      (∀ x ∈ S, X/5 ≤ x ∧ x ≤ 2*X) →
      (R : ℝ)^2*energy S (fun x => ∑ t ∈ range N,residual D (x+q*(t+ε))*phase ((t : ℝ)*α)) ≤
      4*(T : ℝ)^2*(2*(1+(2*Real.pi)^2)*prefixBudget C (middleScale X) D R δ) := by
  obtain ⟨C,hC,hvar⟩ := fullPrefix_energy_four_windows h
  refine ⟨C,hC,?_⟩
  intro X q T R D N ε δ α S hq hR hRR hN hε hsmall hD hδ htail hS
  obtain ⟨r,c,hr,hrR,hγ⟩ := dirichlet_phase_step α R hR
  let Y := middleScale X
  let U := prefixBudget C Y D R δ
  have hU : 0 ≤ U := prefixBudget_nonneg C δ Y D R hC.le hδ hD
  have hRT : R ≤ T := (by simpa using Nat.mul_le_mul_left R (show 1 ≤ R by omega) : R ≤ R*R).trans hRR
  have hrT : r ≤ T := hrR.trans hRT
  have hm : 0 < q*r := Nat.mul_pos hq hr
  letI : NeZero (q*r) := ⟨hm.ne'⟩
  have hp : ∀ b ∈ blockRect r R N, ∀ j ≤ blockLen r R N b,
      energy S (fun x => partialSum (fun i => residual D (x+q*(blockBase r R b+ε+r*i))) j) ≤ U := by
    intro b hb j hj
    by_cases hj0 : j=0
    · subst j
      simpa [energy,partialSum] using hU
    have hjp : 1 ≤ j := by omega
    have hjR := hj.trans (blockLen_le r R N b)
    have hbN : blockBase r R b < N := by
      by_contra hn
      have hz : blockLen r R N b=0 := by simp [blockLen,hn]
      omega
    have hbT : blockBase r R b+ε ≤ T := by omega
    have hstep : 3*(q*r)*j ≤ Y/8 := by
      have hrj : r*j ≤ T := (Nat.mul_le_mul hrR hjR).trans hRR
      have hqj : q*(r*j) ≤ q*T := Nat.mul_le_mul_left q hrj
      change 3*(q*r)*j ≤ middleScale X/8
      rw [Nat.mul_assoc 3 (q*r) j, Nat.mul_assoc q r j]
      unfold middleScale
      omega
    let S' := S.image (shiftStart q r (blockBase r R b+ε))
    have hS' : ∀ y ∈ S', Y/8 ≤ y ∧ y ≤ 2*Y := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (shiftStart_bounds X q T r (blockBase r R b+ε) x hrT hbT hsmall (hS x hx).1 (hS x hx).2).2
    rw [shiftStart_sum S (residual D) q r (blockBase r R b+ε) j
      (fun x hx => (shiftStart_bounds X q T r (blockBase r R b+ε) x hrT hbT hsmall (hS x hx).1 (hS x hx).2).1)]
    change (∑ y ∈ S', ‖fullPrefix (q*r) D j y‖^2) ≤ U
    exact (hvar (q*r) D j Y hD hjp hstep S' hS').trans
      (prefixBudget_mono C δ (q*r) D j Y R hC.le hD hjR (htail _ hm (Nat.mul_le_mul_left q hrR)))
  have hv := twisted_energy_of_blocks S (residual D) q N R r ε α c U hr hR hU hγ hp
  have hrt : r*R ≤ T := (Nat.mul_le_mul_right R hrR).trans hRR
  have hsum : (N : ℝ)+(r : ℝ)*(R : ℝ) ≤ 2*(T : ℝ) := by
    exact_mod_cast (show N+r*R ≤ 2*T by omega)
  have hs := pow_le_pow_left₀ (show 0 ≤ (N : ℝ)+(r : ℝ)*(R : ℝ) by positivity) hsum 2
  calc
    _ ≤ ((N : ℝ)+(r : ℝ)*(R : ℝ))^2*(2*(1+(2*Real.pi)^2)*U) := hv
    _ ≤ (2*(T : ℝ))^2*(2*(1+(2*Real.pi)^2)*U) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

end Horizon.Frequency
