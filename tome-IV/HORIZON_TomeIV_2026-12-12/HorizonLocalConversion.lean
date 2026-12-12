/- SPDX-License-Identifier: Apache-2.0
T265-A1. Uniform finite numerical conversion of the local budget.
Candidate; no kernel check in the authoring environment. -/
import HorizonStructureRarity
import HorizonDivisorGrowth

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Horizon.LocalConversion
open Horizon.Ramanujan Horizon.Frequency Horizon.TwoChannels Horizon.StructureRarity

/-- A sufficient uniform tail criterion, independent of q and h. -/
def tailCriterion (X D : ℕ) : Prop :=
  (divisorGrowthConstant 18 : ℝ)^8 * (X : ℝ)^17 ≤ ((D : ℝ)+1)^72

theorem sqrt_parameters (h : ℕ) (hh : 0 < h) :
    0 < h.sqrt ∧ h.sqrt*h.sqrt ≤ h ∧ h.sqrt ≤ h ∧
    Real.sqrt (h:ℝ) ≤ 2*(h.sqrt:ℝ) := by
  have hr : 0 < h.sqrt := Nat.sqrt_pos.mpr hh
  have hs : h.sqrt^2 ≤ h := Nat.sqrt_le' h
  have ht : h < (h.sqrt+1)^2 := Nat.lt_succ_sqrt' h
  have hr' : (1:ℝ) ≤ (h.sqrt:ℝ) := by exact_mod_cast hr
  have ht' : (h:ℝ) < ((h.sqrt:ℝ)+1)^2 := by exact_mod_cast ht
  refine ⟨hr,by simpa [pow_two] using hs,Nat.sqrt_le_self h,?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity : 0 ≤ 2*(h.sqrt:ℝ))
  rw [Real.sq_sqrt (by positivity : 0 ≤ (h:ℝ))]
  nlinarith only [ht',hr',mul_nonneg (show 0 ≤ (h.sqrt:ℝ)-1 by linarith) (show 0 ≤ (h.sqrt:ℝ) by positivity)]

/-- The ninth-power divisor bound suffices uniformly even when h^4 <= X. -/
theorem uniform_tail_nine (X D R m : ℕ) (hR : 0 < R)
    (hRX : R^8 ≤ X) (hm : 0 < m) (hmX : m ≤ X)
    (hcrit : tailCriterion X D) : delta m D ≤ 1/(R:ℝ) := by
  let C : ℝ := (divisorGrowthConstant 18 : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  have hRX' : (R:ℝ)^8 ≤ (X:ℝ) := by exact_mod_cast hRX
  have hmX' : (m:ℝ) ≤ (X:ℝ) := by exact_mod_cast hmX
  have hpower : (C*(X:ℝ)*(R:ℝ)^9)^8 ≤ ((D:ℝ)+1)^72 := by
    calc
      _ = C^8*(X:ℝ)^8*((R:ℝ)^8)^9 := by ring
      _ ≤ C^8*(X:ℝ)^8*(X:ℝ)^9 := by gcongr
      _ = C^8*(X:ℝ)^17 := by ring
      _ ≤ _ := hcrit
  have h9 : C*(X:ℝ)*(R:ℝ)^9 ≤ ((D:ℝ)+1)^9 := by
    apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity)
    calc
      _ ≤ ((D:ℝ)+1)^72 := hpower
      _ = (((D:ℝ)+1)^9)^8 := by ring
  have hd := delta_scaled_pow_le m D 9 hm (by decide)
  change (((D:ℝ)+1)*delta m D)^9 ≤ C*(m:ℝ) at hd
  have hprod : (((D:ℝ)+1)*delta m D*(R:ℝ))^9 ≤ ((D:ℝ)+1)^9 := by
    calc
      _ = (((D:ℝ)+1)*delta m D)^9*(R:ℝ)^9 := by ring
      _ ≤ C*(m:ℝ)*(R:ℝ)^9 := mul_le_mul_of_nonneg_right hd (by positivity)
      _ ≤ C*(X:ℝ)*(R:ℝ)^9 := by gcongr
      _ ≤ _ := h9
  have hlin : ((D:ℝ)+1)*delta m D*(R:ℝ) ≤ (D:ℝ)+1 :=
    le_of_pow_le_pow_left₀ (by decide : 9 ≠ 0) (by positivity) hprod
  apply (le_div_iff₀ hr).2
  apply le_of_mul_le_mul_left _ (show 0 < (D:ℝ)+1 by positivity)
  calc
    _ = ((D:ℝ)+1)*delta m D*(R:ℝ) := by ring
    _ ≤ _ := by simpa using hlin

/-- Uniform choice for the local theorem. -/
theorem local_tail_choice (X D q h : ℕ) (hh : 0 < h) (hspan : q*h ≤ X)
    (hmax : h^4 ≤ X) (hcrit : tailCriterion X D) :
    let R := h.sqrt
    0 < R ∧ R*R ≤ 2*h ∧ 0 ≤ 1/(R:ℝ) ∧
      (∀ m : ℕ, 0 < m → m ≤ q*R → delta m D ≤ 1/(R:ℝ)) := by
  dsimp only
  obtain ⟨hr,hrs,hrh,_⟩ := sqrt_parameters h hh
  have hp : h.sqrt^2 ≤ h := Nat.sqrt_le' h
  have h8 : h.sqrt^8 ≤ X := by
    calc
      _ = (h.sqrt^2)^4 := by rw [← pow_mul]
      _ ≤ h^4 := Nat.pow_le_pow_left hp 4
      _ ≤ X := hmax
  refine ⟨hr,by omega,by positivity,?_⟩
  intro m hm hmr
  exact uniform_tail_nine X D h.sqrt m hr h8 hm
    (hmr.trans ((Nat.mul_le_mul_left q hrh).trans hspan)) hcrit

/-- Sum over at most four scales. The zero scale contributes zero. -/
theorem four_scale_sum_le (C L : ℝ) (Y R : ℕ) (hC : 0 ≤ C)
    (hY : 1 ≤ Y) (hL : 1 ≤ L) (hlog : 1+Real.log (Y:ℝ) ≤ L) :
    (∑ Z ∈ fourScales Y, C*(Z:ℝ)*(R:ℝ)*(1+Real.log (Z:ℝ))^4) ≤
      4*C*(Y:ℝ)*(R:ℝ)*L^4 := by
  have hc : (fourScales Y).card ≤ 4 := by
    unfold fourScales
    exact Finset.card_le_four
  have hz : ∀ Z ∈ fourScales Y, Z ≤ Y := by
    intro Z hZ
    simp only [fourScales,mem_insert,mem_singleton] at hZ
    rcases hZ with rfl|rfl|rfl|rfl <;> omega
  calc
    _ ≤ ∑ _Z ∈ fourScales Y, C*(Y:ℝ)*(R:ℝ)*L^4 := by
      apply sum_le_sum
      intro Z hZ
      by_cases h0 : Z = 0
      · simp [h0]; positivity
      · have hp : (0:ℝ) < Z := by exact_mod_cast Nat.pos_of_ne_zero h0
        have h1 : (1:ℝ) ≤ Z := by exact_mod_cast (show 1 ≤ Z by omega)
        have hll := Real.log_le_log hp (show (Z:ℝ) ≤ (Y:ℝ) by exact_mod_cast hz Z hZ)
        have hn := Real.log_nonneg h1
        have hh : 1+Real.log (Z:ℝ) ≤ L := by linarith
        have hz' : (Z:ℝ) ≤ (Y:ℝ) := by exact_mod_cast hz Z hZ
        gcongr
    _ = ((fourScales Y).card:ℝ)*(C*(Y:ℝ)*(R:ℝ)*L^4) := by simp [nsmul_eq_mul]
    _ ≤ 4*C*(Y:ℝ)*(R:ℝ)*L^4 := by
      calc
        _ ≤ (4:ℝ)*(C*(Y:ℝ)*(R:ℝ)*L^4) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
        _ = _ := by ring

/-- A finite scalar majorant for the historical prefix budget. -/
def prefixConstant (C F : ℝ) : ℝ := 32*C+4*F+24+12*Real.exp 6

theorem prefix_conversion (X Y D R : ℕ) (C F L : ℝ)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hYX : Y ≤ 2*X) (hD : 1 ≤ D)
    (hD4 : D^4 ≤ X) (hR : 0 < R) (hC : 0 ≤ C) (hF : 0 ≤ F) (hL : 1 ≤ L)
    (hlogY : 1+Real.log (Y:ℝ) ≤ L) (hlogD : 1+Real.log (D:ℝ) ≤ L)
    (hdef : (R:ℝ)*defectEnergy Y ≤ F*(X:ℝ)*L^4) :
    prefixBudget C Y D R (1/(R:ℝ)) ≤ prefixConstant C F*(X:ℝ)*(R:ℝ)*L^4 := by
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hy : (Y:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hYX
  have hd4 : (D:ℝ)^4 ≤ (X:ℝ) := by exact_mod_cast hD4
  have hl4 : (1:ℝ) ≤ L^4 := by simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hL 4
  have hll4 : L ≤ L^4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hL 3
    have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ L by linarith)
    calc
      L = L*1 := by ring
      _ ≤ L*L^3 := by simpa only [one_pow] using ht
      _ = L^4 := by ring
  have hs := four_scale_sum_le C L Y R hC hY hL hlogY
  have hs' : (∑ Z ∈ fourScales Y, C*(Z:ℝ)*(R:ℝ)*(1+Real.log (Z:ℝ))^4) ≤
      8*C*(X:ℝ)*(R:ℝ)*L^4 := by
    refine hs.trans ?_
    calc
      _ ≤ 4*C*(2*(X:ℝ))*(R:ℝ)*L^4 := by gcongr
      _ = _ := by ring
  have hdef' : (R:ℝ)^2*defectEnergy Y ≤ F*(X:ℝ)*(R:ℝ)*L^4 := by
    have ht := mul_le_mul_of_nonneg_left hdef hr.le
    convert ht using 1 <;> ring
  have htail : 12*(R:ℝ)^2*(Y:ℝ)*(1/(R:ℝ)) ≤ 24*(X:ℝ)*(R:ℝ)*L^4 := by
    calc
      _ = 12*(R:ℝ)*(Y:ℝ) := by field_simp [hr.ne'] <;> ring
      _ ≤ 12*(R:ℝ)*(2*(X:ℝ))*L^4 := by
        calc
          _ ≤ 12*(R:ℝ)*(2*(X:ℝ)) := by gcongr
          _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hl4 (show 0 ≤ 12*(R:ℝ)*(2*(X:ℝ)) by positivity)
      _ = _ := by ring
  have hbase : 2*(Y:ℝ)+1+(D:ℝ)^4 ≤ 6*(X:ℝ) := by linarith
  have hlognn : 0 ≤ 1+Real.log (D:ℝ) := by
    have h := Real.log_nonneg (by exact_mod_cast hD : (1:ℝ) ≤ D)
    linarith
  have hlast : 2*(2*(Y:ℝ)+1+(D:ℝ)^4)*((R:ℝ)*(Real.exp 6*(1+Real.log (D:ℝ)))) ≤
      12*Real.exp 6*(X:ℝ)*(R:ℝ)*L^4 := by
    calc
      _ ≤ 2*(6*(X:ℝ))*((R:ℝ)*(Real.exp 6*L^4)) := by
        have hlog4 := hlogD.trans hll4
        gcongr
      _ = _ := by ring
  unfold prefixBudget prefixConstant
  linarith only [hs',hdef',htail,hlast]

/-- Factor from the certified reflection identity. -/
def reflectionConstant (C F c : ℝ) : ℝ :=
  64*(1+c^2)*(1+(2*Real.pi)^2)*prefixConstant C F

theorem reflection_conversion (X D R H : ℕ) (C F c L : ℝ)
    (hpre : prefixBudget C (middleScale X) D R (1/(R:ℝ)) ≤
      prefixConstant C F*(X:ℝ)*(R:ℝ)*L^4) :
    reflectionBudget C (1/(R:ℝ)) c X D R H ≤
      reflectionConstant C F c*(H:ℝ)^2*(X:ℝ)*(R:ℝ)*L^4 := by
  unfold reflectionBudget reflectionConstant
  push_cast
  calc
    _ ≤ 2*(1+c^2)*(4*(2*(H:ℝ))^2*(2*(1+(2*Real.pi)^2)*
        (prefixConstant C F*(X:ℝ)*(R:ℝ)*L^4))) := by gcongr
    _ = _ := by ring

/-- Scalar cancellation in the local count. L is a positive log scale;
    M is the coefficient of the channel mass bound, not a population size. -/
theorem rarity_numeric (X R H : ℕ) (A : ℕ) (L M F : ℝ) (B : ℝ)
    (hX : 0 < X) (hR : 0 < R) (hH : 0 < H) (hL : 1 ≤ L)
    (hM : 0 ≤ M) (hF : 0 ≤ F) (hB : 0 ≤ B)
    (hroot : Real.sqrt (H:ℝ) ≤ 2*(R:ℝ))
    (hmass : B ≤ M*(X:ℝ)/L) :
    (F*(H:ℝ)^2*(X:ℝ)*(R:ℝ)*L^4)*((H:ℝ)*B) ≤
      (R:ℝ)^2*((H:ℝ)^2*((8*F*M*L^(2*A+3)*Real.sqrt (H:ℝ))*(((X:ℝ)/L^A)/2)^2)) := by
  have hl : 0 < L := by linarith
  have hs : 0 ≤ Real.sqrt (H:ℝ) := Real.sqrt_nonneg _
  have hs2 := Real.sq_sqrt (show 0 ≤ (H:ℝ) by positivity)
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  have hhs : (H:ℝ) ≤ 2*(R:ℝ)*Real.sqrt (H:ℝ) := by
    have ht := mul_le_mul_of_nonneg_right hroot hs
    nlinarith only [ht,hs2]
  calc
    _ ≤ (F*(H:ℝ)^2*(X:ℝ)*(R:ℝ)*L^4)*((H:ℝ)*(M*(X:ℝ)/L)) := by gcongr
    _ = F*M*(H:ℝ)^2*(X:ℝ)^2*(R:ℝ)*L^3*(H:ℝ) := by field_simp [hl.ne'] <;> ring
    _ ≤ F*M*(H:ℝ)^2*(X:ℝ)^2*(R:ℝ)*L^3*(2*(R:ℝ)*Real.sqrt (H:ℝ)) := by gcongr
    _ = _ := by
      rw [show 2*A+3 = A*2+3 by omega, pow_add,pow_mul]
      have hn : L^A ≠ 0 := pow_ne_zero _ hl.ne'
      field_simp [hn] <;> ring

/-- Uniform defect bound on the enlarged scale. -/
theorem defect_scaled_le (X Y R : ℕ) (L : ℝ)
    (hX : 1 ≤ X) (hY : 1 ≤ Y) (hYX : Y ≤ 2*X) (hR : R^2 ≤ X)
    (hL : 1 ≤ L) (hlog : 1+Real.log (6*(X:ℝ)) ≤ L) :
    (R:ℝ)*defectEnergy Y ≤ (3/Real.log 2)*(X:ℝ)*L^4 := by
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hy : (1:ℝ) ≤ Y := by exact_mod_cast hY
  have hyx : (Y:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hYX
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR' : (R:ℝ)^2 ≤ (X:ℝ) := by exact_mod_cast hR
  have hsX := Real.sq_sqrt (show 0 ≤ (X:ℝ) by positivity)
  have hRroot : (R:ℝ) ≤ Real.sqrt (X:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.sqrt_nonneg _)
    rw [hsX]
    exact hR'
  have hroot : Real.sqrt (3*(Y:ℝ)) ≤ 3*Real.sqrt (X:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [Real.sq_sqrt (by positivity : 0 ≤ 3*(Y:ℝ))]
    nlinarith only [hsX,hyx,hx]
  have hlogY : Real.log (3*(Y:ℝ)) ≤ L := by
    have ht := Real.log_le_log (show 0 < 3*(Y:ℝ) by positivity)
      (show 3*(Y:ℝ) ≤ 6*(X:ℝ) by linarith)
    linarith
  have hlognn : 0 ≤ Real.log (3*(Y:ℝ)) := Real.log_nonneg (by linarith)
  have hlogb : Real.logb 2 (3*(Y:ℝ)) ≤ L/Real.log 2 := by
    unfold Real.logb
    exact div_le_div_of_nonneg_right hlogY hl2.le
  have hbnn : 0 ≤ Real.logb 2 (3*(Y:ℝ)) := by
    unfold Real.logb
    positivity
  have hdef := defectEnergy_real_le Y hY
  push_cast at hdef
  have hdef' : defectEnergy Y ≤ (3*Real.sqrt (X:ℝ))*(L/Real.log 2)*L^2 := by
    refine hdef.trans ?_
    gcongr
  have hdn : 0 ≤ defectEnergy Y := by unfold defectEnergy; positivity
  have hLp : (0:ℝ) ≤ L := by linarith
  have hL3 : L^3 ≤ L^4 := by
    calc
      _ = L^3*1 := by ring
      _ ≤ L^3*L := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = _ := by ring
  calc
    _ ≤ Real.sqrt (X:ℝ)*((3*Real.sqrt (X:ℝ))*(L/Real.log 2)*L^2) := by gcongr
    _ = (3/Real.log 2)*(X:ℝ)*L^3 := by
      calc
        _ = (3/Real.log 2)*(Real.sqrt (X:ℝ))^2*L^3 := by ring
        _ = _ := by rw [hsX]
    _ ≤ _ := by gcongr

/-- All q,h-dependent numerical hypotheses in localCap_of_prachar follow
from one cutoff criterion, the dyadic mass bound, and elementary scale bounds. -/
theorem local_numeric_uniform (X D V Hmax : ℕ) (A : ℕ) (C c L M : ℝ)
    (ch : Channel) (hX : 1 ≤ X) (hD : 1 ≤ D) (hD4 : D^4 ≤ X)
    (hV : V ≤ X) (hmax : Hmax^4 ≤ X) (hcrit : tailCriterion X D)
    (hC : 0 ≤ C) (hL : 1 ≤ L) (hlog : 1+Real.log (6*(X:ℝ)) ≤ L)
    (hM : 0 ≤ M) (hmass : ∀ a ∈ Icc X (2*X), mass ch a ≤ M*(X:ℝ)/L) :
    ∀ (a q h : ℕ), a ∈ Icc X (2*X) → 0 < q → 0 < h → h ≤ Hmax → q*h ≤ V →
      ∃ (R : ℕ) (δ : ℝ), 0 < R ∧ R*R ≤ 2*h ∧ 0 ≤ δ ∧
        (∀ m : ℕ, 0 < m → m ≤ q*R → delta m D ≤ δ) ∧
        reflectionBudget C δ c X D R h*((h:ℝ)*mass ch a) ≤
          (R:ℝ)^2*((h:ℝ)^2*((8*reflectionConstant C (3/Real.log 2) c*M*L^(2*A+3)*
            Real.sqrt (h:ℝ))*(((X:ℝ)/L^A)/2)^2)) := by
  intro a q h ha hq hh hhmax hs
  have h4 : h^4 ≤ X := (Nat.pow_le_pow_left hhmax 4).trans hmax
  have hhX : h ≤ X := by
    have ht : h^1 ≤ h^4 := Nat.pow_le_pow_right hh (by decide)
    simpa using ht.trans h4
  let R := h.sqrt
  obtain ⟨hr,hrr,hd,htail⟩ := local_tail_choice X D q h hh (hs.trans hV) h4 hcrit
  change 0 < R at hr
  change R*R ≤ 2*h at hrr
  change 0 ≤ 1/(R:ℝ) at hd
  change ∀ m : ℕ, 0 < m → m ≤ q*R → delta m D ≤ 1/(R:ℝ) at htail
  refine ⟨R,1/(R:ℝ),hr,hrr,hd,htail,?_⟩
  have hY : 1 ≤ middleScale X := by unfold middleScale; omega
  have hYX : middleScale X ≤ 2*X := by unfold middleScale; omega
  have hRX : R^2 ≤ X := (Nat.sqrt_le' h).trans hhX
  have hlogY : 1+Real.log (middleScale X:ℝ) ≤ L := by
    have hp : (0:ℝ) < middleScale X := by exact_mod_cast (show 0 < middleScale X by omega)
    have ht : (middleScale X:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hYX
    have h := Real.log_le_log hp (show (middleScale X:ℝ) ≤ 6*(X:ℝ) by linarith)
    linarith
  have hDX : D ≤ X := by
    have ht : D^1 ≤ D^4 := Nat.pow_le_pow_right (show 0 < D by omega) (by decide)
    simpa using ht.trans hD4
  have hlogD : 1+Real.log (D:ℝ) ≤ L := by
    have hp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have ht : (D:ℝ) ≤ (X:ℝ) := by exact_mod_cast hDX
    have h := Real.log_le_log hp (show (D:ℝ) ≤ 6*(X:ℝ) by linarith)
    linarith
  have hf : 0 ≤ 3/Real.log 2 := by have := Real.log_pos (show (1:ℝ) < 2 by norm_num); positivity
  have hdef := defect_scaled_le X (middleScale X) R L hX hY hYX hRX hL hlog
  have hpre := prefix_conversion X (middleScale X) D R C (3/Real.log 2) L
    hX hY hYX hD hD4 hr hC hf hL hlogY hlogD hdef
  have href := reflection_conversion X D R h C (3/Real.log 2) c L hpre
  have hf' : 0 ≤ reflectionConstant C (3/Real.log 2) c := by
    unfold reflectionConstant prefixConstant
    positivity
  have hmass0 : 0 ≤ mass ch a := by unfold mass; positivity
  have hroot : Real.sqrt (h:ℝ) ≤ 2*(R:ℝ) := (sqrt_parameters h hh).2.2.2
  exact (mul_le_mul_of_nonneg_right href (by positivity)).trans
    (rarity_numeric X R h A L M (reflectionConstant C (3/Real.log 2) c) (mass ch a)
      (by omega) hr hh hL hM hf' hmass0 hroot (hmass a ha))

/-- The local cap with no existential numerical witness left to supply.
    Remaining hypotheses are uniform in X, D, V and the dyadic population. -/
theorem localCap_explicit (hp : Horizon.Prachar.PracharReducedPrefix) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∀ (S : Finset ℕ) (X D T V Hmax A : ℕ)
      (ch : Channel) (L M : ℝ),
      1 ≤ X → 1 ≤ D → D^4 ≤ X → 0 < T → T^3 ≤ X → 200*V ≤ X →
      Hmax^4 ≤ X → tailCriterion X D → 1 ≤ L → 1+Real.log (6*(X:ℝ)) ≤ L →
      0 ≤ M → S ⊆ Icc X (2*X) →
      (∀ a ∈ Icc X (2*X), mass ch a ≤ M*(X:ℝ)/L) →
      (∀ n ∈ S, (X:ℝ)/L^A ≤ |Horizon.TwoChannels.residual singularSeries ch n|) →
      (∀ n ∈ S, ‖((Horizon.TwoChannels.residual singularSeries ch n : ℝ) : ℂ) -
        Horizon.CompleteMain.channelCorrelation ch X n D‖ ≤ ((X:ℝ)/L^A)/4) →
      Horizon.Global.globalBudget D (2*X+1)*(Horizon.GridFreeze.changeBudget X V T:ℝ) ≤
        (((X:ℝ)/L^A)/4)^2 →
      LocalCap S V Hmax (8*reflectionConstant C (3/Real.log 2) c*M*L^(2*A+3)) := by
  obtain ⟨C,c,hC,hc,hcap⟩ := localCap_of_prachar hp
  refine ⟨C,c,hC,hc,?_⟩
  intro S X D T V Hmax A ch L M hX hD hD4 hT hT3 hV hmax hcrit hL hlog hM hS hmass hlarge hmain hfreeze
  have hlam : 0 < (X:ℝ)/L^A := by
    have hxp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hlp : 0 < L := by linarith
    positivity
  apply hcap S X D T V Hmax ch ((X:ℝ)/L^A)
    (8*reflectionConstant C (3/Real.log 2) c*M*L^(2*A+3)) hS hD hT hT3 hlam hV hlarge hmain hfreeze
  intro a q h ha hq hh hhmax hspan
  exact local_numeric_uniform X D V Hmax A C c L M ch hX hD hD4 (by omega) hmax hcrit
    hC.le hL hlog hM hmass a q h (hS ha) hq hh hhmax hspan

end Horizon.LocalConversion
