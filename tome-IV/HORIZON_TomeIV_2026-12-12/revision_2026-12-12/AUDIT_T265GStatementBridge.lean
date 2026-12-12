/- Contre-audit du 12/12/2026 (audit seulement, hors racines lake).
   Vérifie, dans l'environnement certifié HORIZON (Lean 4.36.0, Mathlib fc4f59e5),
   que l'énoncé amont de grh-lean implique PrimitiveGRH, et réciproquement.
   Énoncé amont copié mot pour mot de lsernau/grh-lean@72fead10,
   grh-compact/src/Statements.lean (fichier qui n'importe que Mathlib). -/
import HorizonGoldbachExceptions

namespace Horizon.GRHStatementBridge
open Horizon.UniformSpectrum Horizon.PracharBridge Horizon.PublishedStructure
open Horizon.GoldbachExceptions

/-- Copie verbatim de `PrimitiveDirichletLZerosOnLine` (grh-lean). -/
def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Copie verbatim de `DirichletLZerosOnLine` (grh-lean), forme utilisée par Alpha et Droll. -/
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Même terme de preuve que T265GBridge.lean (permutation d'arguments). -/
theorem primitiveGRH_of_upstream (h : PrimitiveDirichletLZerosOnLine) : PrimitiveGRH := by
  intro Q inst χ s hprim h0 h1 hz
  exact h Q χ hprim s h0 h1 hz

theorem upstream_of_primitiveGRH (h : PrimitiveGRH) : PrimitiveDirichletLZerosOnLine := by
  intro N inst χ hprim s h0 h1 hz
  exact h N χ s hprim h0 h1 hz

theorem primitiveGRH_iff_upstream : PrimitiveGRH ↔ PrimitiveDirichletLZerosOnLine :=
  ⟨upstream_of_primitiveGRH, primitiveGRH_of_upstream⟩

theorem primitiveGRH_of_all (h : DirichletLZerosOnLine) : PrimitiveGRH := by
  intro Q inst χ s _ h0 h1 hz
  exact h Q χ s h0 h1 hz

/-- Variance de Prachar sans prémisse GRH (définition identique à T265GBridge.lean). -/
def PracharVariance : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q X h : ℕ) [NeZero q], 2 ≤ X → q ≤ X →
    q ≤ h → h ≤ X → integralVariance q X h ≤ C*X*h*(Real.log ((q:ℝ)*X))^2

theorem dyadic_goldbach_of_upstream_statement (hgrh : PrimitiveDirichletLZerosOnLine)
    (hp : PracharVariance) (hb : BSGTwoSet) (hs : SandersProperGAP) :
    ∀ β : ℝ, 0 < β → β < 1/5 →
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        ((exceptions X).card:ℝ) ≤ C*Real.sqrt (X:ℝ)*Real.exp (-(Real.log (X:ℝ))^β) :=
  dyadic_goldbach_of_published_inputs (primitiveGRH_of_upstream hgrh) (fun _ => hp) hb hs

end Horizon.GRHStatementBridge

#print axioms Horizon.GRHStatementBridge.primitiveGRH_iff_upstream
#print axioms Horizon.GRHStatementBridge.primitiveGRH_of_all
#print axioms Horizon.GRHStatementBridge.dyadic_goldbach_of_upstream_statement
