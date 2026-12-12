/- SPDX-License-Identifier: Apache-2.0
T265-B1. Finite diameter/density/rarity interface. No structural theorem assumed silently. -/
import HorizonStructureInput
import HorizonCompactReflection

open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
namespace Horizon.StructureRarity
open Horizon.StructureInput Horizon.DenseTranslate

/-- The entire doubled difference set lies in [-2X,2X]. -/
theorem double_diff_bounds (A : Finset ℤ) (X : ℕ)
    (hA : ∀ a ∈ A, (X:ℤ) ≤ a ∧ a ≤ 2*(X:ℤ)) :
    ∀ z ∈ (2:ℕ) • A - (2:ℕ) • A, -(2*(X:ℤ)) ≤ z ∧ z ≤ 2*(X:ℤ) := by
  intro z hz
  have htwo : (2:ℕ) • A = A+A := by rw [two_nsmul]
  rw [htwo] at hz
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hu
  obtain ⟨c,hc,d,hd,rfl⟩ := mem_add.mp hv
  obtain ⟨ha1,ha2⟩ := hA a ha
  obtain ⟨hb1,hb2⟩ := hA b hb
  obtain ⟨hc1,hc2⟩ := hA c hc
  obtain ⟨hd1,hd2⟩ := hA d hd
  constructor <;> linarith

/-- The direction starts at zero, so even the one-sided bound is sufficient. -/
theorem direction_span_in_dyadic (S : Finset ℕ) (A : Finset ℤ) (X q M : ℕ)
    (hS : S ⊆ Icc X (2*X)) (hA : A ⊆ integerImage S)
    (hM : 1 ≤ M) (hdir : direction q M ⊆ (2:ℕ) • A - (2:ℕ) • A) :
    q*(M-1) ≤ 2*X := by
  have hab : ∀ a ∈ A, (X:ℤ) ≤ a ∧ a ≤ 2*(X:ℤ) := by
    intro a ha
    obtain ⟨n,hn,rfl⟩ := (mem_integerImage S a).mp (hA ha)
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hS hn)
    constructor
    · exact_mod_cast hl
    · exact_mod_cast hu
  have hm : M-1 ∈ range M := mem_range.mpr (by omega)
  have hend : (q:ℤ)*((M-1:ℕ):ℤ) ∈ direction q M := mem_image.mpr ⟨M-1,hm,rfl⟩
  have hupper := (double_diff_bounds A X hab _ (hdir hend)).2
  exact_mod_cast hupper

/-- Convert hits in an integer direction into natural indices, retaining every hit. -/
theorem indexed_hits (A : Finset ℤ) (q h : ℕ) (t : ℤ) (hq : 0 < q) :
    ((range h).filter (fun j : ℕ => t+(q:ℤ)*(j:ℤ) ∈ A)).card =
      (hitIndices A (direction q h) t).card := by
  let B := (range h).filter (fun j : ℕ => t+(q:ℤ)*(j:ℤ) ∈ A)
  have he : B.image (fun j : ℕ => (q:ℤ)*(j:ℤ)) = hitIndices A (direction q h) t := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨hj1,hj2⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_image.mpr ⟨j,hj1,rfl⟩,hj2⟩
    · intro hx
      obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx1
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hx2⟩,rfl⟩
  rw [← he,card_image_of_injOn (direction_injective q hq).injOn]

/-- An admissible short direction gives an anchored dense progression of hits in S. -/
theorem anchored_dense_direction (S : Finset ℕ) (A : Finset ℤ) (K q h : ℕ)
    (hA : A.Nonempty) (hAS : A ⊆ integerImage S)
    (hK : (A+A).card ≤ K*A.card) (hq : 0 < q) (hh : 0 < h)
    (hdir : direction q h ⊆ (2:ℕ) • A - (2:ℕ) • A) :
    ∃ a ∈ S, ∃ B : Finset ℕ, B ⊆ range h ∧
      (∀ j ∈ B, a+q*j ∈ S) ∧ h ≤ K^5*B.card := by
  have hQ : (direction q h).Nonempty := card_pos.mp (by rw [direction_card q h hq]; exact hh)
  obtain ⟨t,ht⟩ := dense_translate_small_doubling A (direction q h) K hA hQ hK hdir
  rw [direction_card q h hq] at ht
  let B := (range h).filter (fun j : ℕ => t+(q:ℤ)*(j:ℤ) ∈ A)
  have hcard : h ≤ K^5*B.card := by
    rw [show B.card = (hitIndices A (direction q h) t).card from indexed_hits A q h t hq]
    exact ht
  have hB : B.Nonempty := by
    apply card_pos.mp
    by_contra hn
    have hz : B.card = 0 := by omega
    simp [hz] at hcard
    omega
  have hhit : ∀ j ∈ B, ∃ n ∈ S, t+(q:ℤ)*(j:ℤ) = (n:ℤ) := by
    intro j hj
    exact (mem_integerImage S _).mp (hAS (mem_filter.mp hj).2)
  obtain ⟨a,ha,C,hC,hsub,hmem⟩ := reanchor_in_set S B t q h
    (filter_subset _ _) hB hhit
  exact ⟨a,ha,C,hsub,hmem,by rw [hC]; exact hcard⟩

/-- The analytic input needed from T264-D3, abstracted as a finite local cap.
    It is deliberately a hypothesis here, not a uniform asymptotic claim. -/
def LocalCap (S : Finset ℕ) (V Hmax : ℕ) (L : ℝ) : Prop :=
  ∀ (a q h : ℕ) (B : Finset ℕ), a ∈ S → 0 < q → 0 < h → h ≤ Hmax → q*h ≤ V →
    B ⊆ range h → (∀ j ∈ B, a+q*j ∈ S) → (B.card:ℝ) ≤ L*Real.sqrt (h:ℝ)

/-- Finite bottleneck, with integer-valued span and no loss in density. -/
theorem direction_local_obstruction (S : Finset ℕ) (A : Finset ℤ) (X K q M h V Hmax : ℕ)
    (L : ℝ) (hS : S ⊆ Icc X (2*X)) (hA : A.Nonempty) (hAS : A ⊆ integerImage S)
    (hK : (A+A).card ≤ K*A.card) (hq : 0 < q) (hM : 1 < M)
    (hh : 0 < h) (hhM : h ≤ M) (hhmax : h ≤ Hmax) (hshort : h*(2*X) ≤ V*(M-1))
    (hdir : direction q M ⊆ (2:ℕ) • A - (2:ℕ) • A)
    (hlocal : LocalCap S V Hmax L) :
    Real.sqrt (h:ℝ) ≤ (K:ℝ)^5*L := by
  have hspan := direction_span_in_dyadic S A X q M hS hAS hM.le hdir
  have hqspan := direction_span q M h (2*X) V hM hspan hshort
  obtain ⟨a,ha,B,hsub,hmem,hdense⟩ := anchored_dense_direction S A K q h hA hAS hK hq hh
    ((direction_mono q h M hhM).trans hdir)
  have hl := hlocal a q h B ha hq hh hhmax hqspan hsub hmem
  have hd : (h:ℝ) ≤ (K:ℝ)^5*(B.card:ℝ) := by exact_mod_cast hdense
  have hcomb : (h:ℝ) ≤ (K:ℝ)^5*(L*Real.sqrt (h:ℝ)) :=
    hd.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have hs : 0 < Real.sqrt (h:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hh)
  have hsq := Real.sq_sqrt (show 0 ≤ (h:ℝ) by positivity)
  apply le_of_mul_le_mul_right _ hs
  calc
    _ = (h:ℝ) := by nlinarith only [hsq]
    _ ≤ _ := by simpa only [mul_assoc] using hcomb

/-- Combine the two externally sourced interfaces. This is a conditional
    theorem, with hypotheses explicit in the declaration, not an axiom. -/
theorem structural_direction (hbsg : BSGPolynomial) (hsanders : SandersDirection) :
    ∃ b : ℕ, 1 ≤ b ∧ ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (P K : ℕ),
      S.Nonempty → 2 ≤ K → (∀ i ∈ S, ∀ j ∈ S, i+j < P) →
      (S.card:ℝ)^3 ≤ (K:ℝ)*Horizon.FiniteEnergy.additiveEnergy P S →
      ∃ (A : Finset ℤ) (q M : ℕ), A.Nonempty ∧ A ⊆ integerImage S ∧
        S.card ≤ K^b*A.card ∧ (A+A).card ≤ K^b*A.card ∧
        0 < q ∧ 1 ≤ M ∧ direction q M ⊆ (2:ℕ) • A - (2:ℕ) • A ∧
        Real.log (A.card:ℝ) ≤ C*(Real.log (2*((K^b:ℕ):ℝ)))^4*
          (Real.log (M:ℝ)+Real.log (2*Real.log (2*((K^b:ℕ):ℝ)))) := by
  obtain ⟨b,hb,hB⟩ := hbsg
  obtain ⟨C,hC,hD⟩ := hsanders
  refine ⟨b,hb,C,hC,?_⟩
  intro S P K hS hK hspan he
  obtain ⟨A,hA,hAS,hsize,hsmall⟩ := hB S P K hS hK hspan he
  have hKb : 2 ≤ K^b := by
    calc
      2 ≤ K := hK
      _ = K^1 := by simp
      _ ≤ K^b := Nat.pow_le_pow_right (show 0 < K by omega) hb
  obtain ⟨q,M,hq,hM,hdir,hlog⟩ := hD A (K^b) hA hKb hsmall
  exact ⟨A,q,M,hA,hAS,hsize,hsmall,hq,hM,hdir,hlog⟩

/-- Normalize a global energy inequality to the BSG input, without dividing by a possibly zero energy. -/
theorem energy_to_BSG_input (S : Finset ℕ) (P K : ℕ) (G : ℝ)
    (hne : S.Nonempty)
    (henergy : (S.card:ℝ)^4 ≤ G*Horizon.FiniteEnergy.additiveEnergy P S)
    (hG : G ≤ (K:ℝ)*(S.card:ℝ)) :
    (S.card:ℝ)^3 ≤ (K:ℝ)*Horizon.FiniteEnergy.additiveEnergy P S := by
  have hs : 0 < (S.card:ℝ) := by exact_mod_cast hne.card_pos
  have he : 0 ≤ Horizon.FiniteEnergy.additiveEnergy P S := by
    unfold Horizon.FiniteEnergy.additiveEnergy
    positivity
  apply le_of_mul_le_mul_right _ hs
  calc
    _ = (S.card:ℝ)^4 := by ring
    _ ≤ G*Horizon.FiniteEnergy.additiveEnergy P S := henergy
    _ ≤ ((K:ℝ)*(S.card:ℝ))*Horizon.FiniteEnergy.additiveEnergy P S :=
      mul_le_mul_of_nonneg_right hG he
    _ = _ := by ring

/-- The only numerical obligation left in applying the local estimate:
    its right side is at most the prefactor times L*sqrt(h).
    Hmax is independent of V: the length must remain in the range of the tail estimate. -/
theorem localCap_of_prachar (hp : Horizon.Prachar.PracharReducedPrefix) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧ ∀ (S : Finset ℕ) (X D T V Hmax : ℕ)
      (ch : Horizon.TwoChannels.Channel) (lam L : ℝ),
      S ⊆ Icc X (2*X) → 1 ≤ D → 0 < T → T^3 ≤ X → 0 < lam →
      200*V ≤ X →
      (∀ n ∈ S, lam ≤ |Horizon.TwoChannels.residual Horizon.TwoChannels.singularSeries ch n|) →
      (∀ n ∈ S, ‖((Horizon.TwoChannels.residual Horizon.TwoChannels.singularSeries ch n : ℝ) : ℂ) -
        Horizon.CompleteMain.channelCorrelation ch X n D‖ ≤ lam/4) →
      Horizon.Global.globalBudget D (2*X+1)*(Horizon.GridFreeze.changeBudget X V T:ℝ) ≤ (lam/4)^2 →
      (∀ (a q h : ℕ), a ∈ S → 0 < q → 0 < h → h ≤ Hmax → q*h ≤ V →
        ∃ (R : ℕ) (δ : ℝ), 0 < R ∧ R*R ≤ 2*h ∧ 0 ≤ δ ∧
          (∀ m : ℕ, 0 < m → m ≤ q*R → Horizon.Ramanujan.delta m D ≤ δ) ∧
          Horizon.Frequency.reflectionBudget C δ c X D R h*((h:ℝ)*Horizon.TwoChannels.mass ch a) ≤
            (R:ℝ)^2*((h:ℝ)^2*((L*Real.sqrt (h:ℝ))*(lam/2)^2))) →
      LocalCap S V Hmax L := by
  obtain ⟨C,c,hC,hc,hcount⟩ := Horizon.CompactReflection.moving_progression_bad_count hp
  refine ⟨C,c,hC,hc,?_⟩
  intro S X D T V Hmax ch lam L hS hD hT hT3 hlam hV hlarge hmain hfreeze hnum
  intro a q h B ha hq hh hhmax hspan hB hhit
  obtain ⟨R,δ,hR,hRR,hδ,htail,hnum'⟩ := hnum a q h ha hq hh hhmax hspan
  obtain ⟨ha1,ha2⟩ := mem_Icc.mp (hS ha)
  have hsmall : 100*(q*(2*h)) ≤ X := by
    calc
      _ = 200*(q*h) := by ring
      _ ≤ 200*V := Nat.mul_le_mul_left _ hspan
      _ ≤ X := hV
  have hfreeze' : Horizon.Global.globalBudget D (2*X+1)*
      (Horizon.GridFreeze.changeBudget X (q*h) T:ℝ) ≤ (lam/4)^2 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Horizon.GridFreeze.changeBudget_mono X (q*h) V T hspan)
      (Horizon.GridFreeze.globalBudget_nonneg X D hD)).trans hfreeze
  have hhcount := hcount X a q h R D T δ lam ch B hq hh hR hRR hsmall ha1 ha2 hD hT hT3 hδ htail
    hlam.le hB (fun k hk => (mem_Icc.mp (hS (hhit k hk))).2)
    (fun k hk => hlarge _ (hhit k hk)) (fun k hk => hmain _ (hhit k hk)) hfreeze'
  have hhcount' := hhcount.trans hnum'
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have hfactor : 0 < (R:ℝ)^2*(h:ℝ)^2*(lam/2)^2 := by positivity
  apply le_of_mul_le_mul_left _ hfactor
  calc
    _ = (R:ℝ)^2*((h:ℝ)^2*((B.card:ℝ)*(lam/2)^2)) := by ring
    _ ≤ (R:ℝ)^2*((h:ℝ)^2*((L*Real.sqrt (h:ℝ))*(lam/2)^2)) := hhcount'
    _ = _ := by ring

end Horizon.StructureRarity
