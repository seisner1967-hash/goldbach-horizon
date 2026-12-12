# HORIZON — Tome IV (T265, 12 décembre 2026)

Archive complète : `HORIZON_TomeIV_2026-12-12.zip` (empreinte SHA-256 dans `SHA256SUMS.txt`).

## Énoncé certifié (Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842)

`Horizon.GoldbachExceptions.dyadic_goldbach_of_published_inputs`

```
(hGRH : PrimitiveGRH) (hp : PracharIntegralRestricted)
(hb : BSGTwoSet) (hs : SandersProperGAP) :
∀ β : ℝ, 0 < β → β < 1/5 →
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ((exceptions X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X)^β)
```

`exceptions X` désigne les entiers pairs de ]X, 2X] qui ne sont pas somme de deux nombres premiers.

- Les quatre antécédents sont des propositions explicites. Ce ne sont pas des axiomes.
- `#print axioms` ne renvoie que les trois axiomes standards : propext, Classical.choice et Quot.sound.
- leanchecker renvoie 0.
- Le compteur s'élève à 575 déclarations certifiées par contre-audit.
- La base de confiance sémantique compte 16 constantes hors Mathlib (`AUDIT_BaseConfiance_T265E.lean`).

## Sources des antécédents

| Antécédent | Source |
|---|---|
| `PrimitiveGRH` | GRH pour les caractères primitifs (fonction `DirichletCharacter.LFunction` de Mathlib) |
| `PracharIntegralRestricted` | Goldston–Yıldırım, Canad. J. Math. 50 (1998), éq. (1.3)–(1.4), d'après Prachar (1974) |
| `BSGTwoSet` | Balog–Szemerédi–Gowers à deux ensembles, Zhao, *Graph Theory and Additive Combinatorics*, th. 7.13.7 |
| `SandersProperGAP` | Sanders, Analysis & PDE 5 (2012), th. 11.3 |

## Positionnement

Ce travail ne revendique ni record ni priorité. Une borne de même forme, avec β < 1/4, figure dans Aquila, hexagon:2611.01316 (2026). Des bornes en puissance de X sont annoncées par Alpha Squared Labs et par Droll. La contribution du Tome IV est une formalisation Lean indépendante de la méthode par l'énergie additive, avec des antécédents explicites. Voir `revision_2026-12-12/ETAT_ART_ET_AUDIT.md` et `revision_2026-12-12/AUDIT_REVISION_2026-12-12.txt`.

## Reproduction

```
lake build
lake env lean T265ECheck.lean
lake env lean AUDIT_BaseConfiance_T265E.lean
lake env leanchecker HorizonGoldbachExceptions
```

Auteur : Serge Durand (chercheur indépendant), avec Claude (Anthropic).
