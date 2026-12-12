# HORIZON — fiche de relecture indépendante
**Tome IV | T265-E | Révision du 12 décembre 2026**

**Statut.** 575 déclarations certifiées selon les journaux fournis. T265-E a compilé sans correction (18 498 tâches), leanchecker code 0, trois axiomes standards. Le présent audit relit les sources et le journal et rejoue Python, mais ne recompile pas Lean. Ni record ni priorité revendiqués.

**Énoncé.** Pour tout réel 0 < β < 1/5, il existe C > 0 et X₀ ∈ ℕ tels que, pour X ≥ X₀, le nombre d'entiers pairs N ∈ (X,2X] non représentables comme p+q avec p,q premiers (égaux autorisés) est ≤ C√X exp(−(log X)^β). `Horizon.GoldbachExceptions.dyadic_goldbach_of_published_inputs`.

| Antécédent explicite | Source / portée |
|---|---|
| `PrimitiveGRH` | Zéros de LFunction des caractères primitifs dans la bande ouverte. La preuve publiée d'Alpöge et sa réécriture Sernau ont passé des contrôles indépendants, mais ne sont pas importées dans HORIZON. |
| `PracharIntegralRestricted` | Sous PrimitiveGRH, variance intégrée sur [X,2X], sommée sur les classes réduites, ≤ CXh log²(qX) pour 1 ≤ q ≤ h ≤ X, X ≥ 2. Goldston–Yıldırım, CJM 50 (1998), 563–580, (1.3)–(1.4), [DOI](https://doi.org/10.4153/CJM-1998-031-9). Texte primaire non consulté. |
| `BSGTwoSet` | BSG à deux ensembles : tailles ≤ n, énergie ≥ n³/K, sous-ensembles de taille ≥ n/K^c et somme ≤ K^c n. Zhao, *Graph Theory and Additive Combinatorics*, th. 7.13.7, p. 265. |
| `SandersProperGAP` | GAP propre symétrique dans (A−A)+(S−S), rang O(log⁴(2K)), volume ≥ card(A+S) exp(−O(log⁴(2K) log(2 log(2K)))). Sanders, Analysis & PDE 5 (2012), th. 11.3 p. 649, [DOI](https://doi.org/10.2140/apde.2012.5.627). |

**Base de confiance sémantique.** Le journal dénombre 16 constantes hors bibliothèques de référence dans la clôture des types/définitions de l'énoncé (dont trois obligations automatiques `_proof_1`). Voir `AUDIT_BaseConfiance_T265E.lean`. Ce comptage est un audit du sens de l'énoncé, pas le nombre de dépendances de sa preuve ; il suppose les bibliothèques exclues fiables et le parcours complet. Les définitions d'exception, des quatre interfaces et de la variance sont reproduites dans `revision_2026-12-12/BASE_SEMANTIQUE_T265E.txt`.

**Positionnement.** Aquila, [hexagon:2611.01316v2](https://hexagonmath.org/2611.01316v2), annonce β<1/4. Alpha Squared Labs, [Lean-Goldbach](https://github.com/alpha-squared-labs/Lean-Goldbach), annonce 69/200+ε, avec instance GRH importée dans sa version actuelle. Droll, [hexagon:2611.01394v1](https://hexagonmath.org/2611.01394v1) et [goldbach-frontier](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier), annonce θ>29/225 ; le dépôt affiche des théorèmes sans hypothèses et rapporte des contrôles. Ces deux dépôts Goldbach n'ont pas été recompilés ici. Voir la note bibliographique détaillée pour les différences de niveau de preuve.

**Reproductibilité.** Lean v4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. `lake build`, `lake env lean T265ECheck.lean`, `lake env lean AUDIT_BaseConfiance_T265E.lean`, `lake env leanchecker HorizonGoldbachExceptions` (si l'exécutable est installé). Vérifier les axiomes et l'énoncé élaboré. Les trois interfaces publiées et GRH restent des arguments, pas des axiomes ; pas de preuve de Goldbach. La contribution est la chaîne indépendante d'énergie et sa traçabilité, pas une meilleure borne.
