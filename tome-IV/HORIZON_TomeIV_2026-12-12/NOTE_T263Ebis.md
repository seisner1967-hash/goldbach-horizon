> **Mise à jour du 10/12/2026 (contre-audit)** : les deux modules compilent tels quels avec Lean 4.36.0 et Mathlib fc4f59e5 ; `lake build`, rejeu `leanchecker` et `#print axioms` passent (axiomes standards uniquement). Journal : `COMPILATION_T263Ebis.txt`. Le fichier amont `GrhGoldbachExceptionDensity.lean` (épinglé, avec provenance et journal de compilation) est fourni dans `upstream/`.

# T263-E bis — Deux raccords élémentaires

Base: Horizon_T263E_compile.zip. Le journal fourni atteste 116 théorèmes publics selon le registre du projet, plus le corollaire d'audit. Aucune nouvelle compilation n'a été effectuée dans cet environnement.

## 1. Puissances propres
Pour Y=3X, le support de Λ−θ sur [0,Y] est inclus dans l'image de [1,⌊√Y⌋] × [1,⌊log₂ Y⌋] par (p,k)↦p^k. En effet, si Λ−θ est non nul, n=p^k, p premier et k≥2. Donc p²≤Y et 2^k≤Y. L'image a cardinal au plus le cardinal du rectangle; aucune injectivité n'est nécessaire. La valeur absolue du défaut est au plus log Y. Pour X≥1, on obtient

    defectEnergy X ≤ floor(sqrt(3X)) floor(log₂(3X)) log²(3X)
                   ≤ sqrt(3X) logb(2,3X) log²(3X).

HorizonPrimeDefect.lean contient cinq preuves candidates, utilisant les définitions déjà compilées. Le passage de logb à log/log 2 donne O(sqrt X log³ X).

## 2. Quatre fenêtres
Pour m≥1, J≥1, D≥1 et 3mJ≤floor(X/8), S⊂[floor(X/8),2X], appliquer reduced_energy_four_windows à PracharReducedPrefix puis fullPrefix_energy_of_reduced. La condition implique X/8>0 et mJ≤X. Le résultat est

    sum_{x∈S} |fullPrefix(m,D,J,x)|²
      ≤ 4(P4 + J² defectEnergy X) + 12 J² X delta(m,D)
        + 2(2X+1+D⁴)J e⁶(1+log D),
    P4 = sum_{Y∈fourScales X} C Y J (1+log Y)^4.

Chaque Y est positif et ≤X. Sur papier, P4≤(15/8) C X J (1+log X)^4 puisque la somme des échelles distinctes est ≤ X/8+X/4+X/2+X. L'archive formalise le résultat avec la somme exacte et la substitution du majorant du défaut; la simplification scalaire de P4 n'est pas encore codée. Pour D⁴≤X, cela donne la borne de T258 (sous Prachar), avec L³ dans le défaut. L'absorption uniforme de delta pour la coupure D=floor(X^(1/4)/log^B X) reste à formaliser asymptotiquement.

## 3. T264
L'audit utilisateur rapporte que GrhGoldbachExceptionDensity.lean, compilation isolée contre la même Mathlib, fournit primitive_smoothedTwist_bound sans axiome supplémentaire, avec GRH pour le caractère primitif comme antécédent. Ce fichier n'est pas joint à l'archive reçue: pas de vérification indépendante de sa compilation dans ce cycle. Le raccord futur doit épingler le blob exact, préserver licence et attribution, puis reconstruire rational_error et l'évaluation du modèle. Le fait que ce théorème soit disponible n'élimine pas les autres obligations de T264. La décharge de Prachar et GRH reste séparée.

## 4. Statut
7 nouvelles déclarations candidates. Aucun sorry, admit ou axiom ajouté. Les tests Python vérifient le support, les cardinaux, une énergie de substitution exacte, l'énergie logarithmique en décimales à 50 chiffres (non preuve rigoureuse par intervalles) et la couverture. Pas de compilation Lean ici. Les sources historiques sont conservées; seule la configuration Lake est étendue.
