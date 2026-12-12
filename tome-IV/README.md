# HORIZON, Volume IV (T265, 12 December 2026)

**Report (19 pages):** [`HORIZON_Tome_IV_Complete_Report.pdf`](HORIZON_Tome_IV_Complete_Report.pdf)
**Lean sources (full tree):** [`HORIZON_TomeIV_2026-12-12/`](HORIZON_TomeIV_2026-12-12/)
**Archive:** `HORIZON_TomeIV_2026-12-12.zip` (SHA-256 in `SHA256SUMS.txt`)

## Certified statement (Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842)

`Horizon.GoldbachExceptions.dyadic_goldbach_of_published_inputs`

```
(hGRH : PrimitiveGRH) (hp : PracharIntegralRestricted)
(hb : BSGTwoSet) (hs : SandersProperGAP) :
∀ β : ℝ, 0 < β → β < 1/5 →
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ((exceptions X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X)^β)
```

`exceptions X` is the set of even integers in (X, 2X] that are not a sum of two primes.

- The four hypotheses are explicit propositions passed as arguments. They are not axioms, and they are not proved here.
- `#print axioms` reports only the three standard axioms: `propext`, `Classical.choice`, `Quot.sound`.
- `leanchecker` accepts the final module (exit code 0).
- 575 declarations certified by counter-audit; 81 project modules, 13,088 lines.
- The semantic trusted base has 16 constants outside Lean and Mathlib (13 definitions), computed by `AUDIT_BaseConfiance_T265E.lean`.

## Sources of the hypotheses

| Hypothesis | Source |
|---|---|
| `PrimitiveGRH` | GRH for primitive Dirichlet characters (Mathlib's `DirichletCharacter.LFunction`). Proved equivalent to the statement of the formal GRH proof `lsernau/grh-lean` in `revision_2026-12-12/AUDIT_T265GStatementBridge.lean`; that proof is not imported. |
| `PracharIntegralRestricted` | Goldston–Yıldırım, Canad. J. Math. 50 (1998), (1.1)–(1.4), after Prachar (1974) |
| `BSGTwoSet` | Two-set Balog–Szemerédi–Gowers, Zhao, *Graph Theory and Additive Combinatorics*, Thm. 7.13.7 |
| `SandersProperGAP` | Sanders, Analysis & PDE 5 (2012), Thm. 11.3 |

## Positioning

This work claims neither a record nor priority. A bound of the same shape with β < 1/4 appears in Aquila, hexagon:2611.01316 (2026). Power-saving bounds are announced by Alpha Squared Labs and by Droll. The contribution of Volume IV is an independent Lean formalization of the additive-energy method, with explicit hypotheses and a small, explicit trusted base. See the report and `revision_2026-12-12/`.

## Reproduction

From `HORIZON_TomeIV_2026-12-12/`, with the pinned toolchain and manifest:

```
lake exe cache get
lake build
lake env lean T265ECheck.lean
lake env lean AUDIT_BaseConfiance_T265E.lean
lake env lean revision_2026-12-12/AUDIT_T265GStatementBridge.lean
lake env leanchecker HorizonGoldbachExceptions
```

## Authorship and AI use

Serge Durand (independent researcher). The Lean development, the text and the audits were produced with AI systems (ChatGPT, OpenAI; Claude, Anthropic) under the author's direction. The formal claims rest on kernel checking. The work has not been reviewed by an independent human expert; review is welcome.

---

*Résumé en français :* formalisation Lean 4 (575 déclarations certifiées) d'une borne conditionnelle de l'ensemble exceptionnel de Goldbach binaire, √X·exp(−(log X)^β) pour β < 1/5, sous quatre antécédents explicites (GRH primitive, Prachar, BSG, Sanders). Rapport complet dans le PDF ci-dessus.
