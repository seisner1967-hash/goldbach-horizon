> **Mise à jour du 10/12/2026 (contre-audit)** : projet compilé avec Lean 4.36.0 et Mathlib fc4f59e5 après sept corrections locales (neuf endroits), toutes tactiques et sans changement d'énoncé (voir `CORRECTIONS.patch`). `lake build` réussit ; les 26 théorèmes publics ne dépendent que de `propext`, `Classical.choice` et `Quot.sound` (voir `COMPILATION.txt`). `AuditCheck.lean` établit en outre que la nouvelle `wave` coïncide partout avec la définition amont. Le statut « non compilé » ci-dessous ne vaut que pour la version d'origine.

# HORIZON — Jalon Mathlib autonome (T261–T265, révision extraction)

**Statut : candidats Lean non compilés.** Aucun nouveau certificat noyau. Ce projet ne modifie aucun dépôt et ne dépend ni de GRH ni du dépôt Goldbach.tech à la compilation.

## Construction

Dans un terminal situé dans ce dossier, avec Elan installé :

```sh
elan toolchain install leanprover/lean4:v4.36.0
lake update
lake exe cache get
lake build
```

Conserver le `lake-manifest.json` produit. Pour auditer les axiomes :

```sh
lake env lean HorizonJalon.lean
```

Examiner les erreurs du compilateur dans l'ordre Fourier, Ramanujan, SingularSeries, Normalization, TwoChannels. Ne pas remplacer les preuves qui échouent par `sorry` ou des axiomes. Les déclarations imprimées doivent être contrôlées, notamment l'absence de `sorryAx` et d'axiomes analytiques. Le projet n'inclut pas les preuves de T263–T265 dépendant de GRH ou de Sanders.

## Contenu et limites

- `HorizonFourier.lean` : extraction transcrite des déclarations publiques accessibles dans le fichier source (déclarations privées dans leur espace initial), adaptation de `wave` via `ZMod.stdAddChar`, et fragment de réflexion de T261 avec les corrections bêta et `split_ifs`. Le choix `wave 0 a k = 1` totalise la définition ; seules les valeurs à module positif sont utilisées. Le fichier reprend le support suffisant `r+q*H ≤ a`.
- `HorizonRamanujan.lean` : conserve l'injectivité arithmétique, ajoute Parseval pour une indexation finie injective et son application aux couples (d,a). Il reste à instancier le coefficient de Möbius et à regrouper par dénominateur avec la cardinalité φ(d), pour obtenir l'identité Δ sous sa forme finale. Aucun axiome de Parseval n'est ajouté.
- `HorizonSingularSeries.lean` : définitions déplacées sans changement mathématique, indépendantes de TwoChannels et de l'amont.
- `HorizonNormalization.lean` : candidats pour convergence, `HasProd`, minoration télescopique et série singulière ≥ 1. Le passage à la limite est explicite et n'est pas remplacé par la seule multipliabilité.
- `HorizonTwoChannels.lean` : définitions et cibles, sans imports amont devenus inutiles. La cible quantitative n'est pas un théorème prouvé.
- `HorizonJalon.lean` : agrégateur et `#print axioms`.

## Provenance et licence

Goldbach.tech, dépôt CGandGameEngineLearner/goldbach-proofs, commit `2aff6265af6c0060b2ee34550e0ac418d99ac450`, fichier `lean/Conjectures/Goldbach/DyadicExceptionLittleOSqrt.lean` :
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2aff6265af6c0060b2ee34550e0ac418d99ac450/lean/Conjectures/Goldbach/DyadicExceptionLittleOSqrt.lean

Les déclarations Fourier ont été transcrites à partir du texte consultable en ligne et adaptées ; il ne s'agit pas d'une extraction automatisée byte-for-byte du clone. Le téléchargement brut vers le conteneur a échoué et le clone n'y est pas disponible. Comparer les blocs avec le clone épinglé pour l'audit. Licence Apache-2.0, copie standard incluse. Les modifications sont signalées dans l'en-tête du fichier. Conserver les notices du dépôt amont s'il en contient d'autres lors d'une redistribution.

Mathlib est épinglée sur `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. La compatibilité effective des signatures ne sera établie qu'après compilation avec cette version.
