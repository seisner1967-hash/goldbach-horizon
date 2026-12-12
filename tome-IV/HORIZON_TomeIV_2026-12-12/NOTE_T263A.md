> **Mise à jour du 10/12/2026 (contre-audit)** : `HorizonTailBound.lean` compile tel quel avec Lean 4.36.0 et Mathlib fc4f59e5 ; `lake build`, rejeu `leanchecker` et `#print axioms` passent (propext, Classical.choice, Quot.sound uniquement). Journal : `COMPILATION_T263A.txt`. La mention « candidat » ci-dessous ne vaut que pour l'état avant audit.

# HORIZON — T263-A : fermeture arithmétique de la queue

Base : Horizon_T262R_compile.zip fourni par l'auditeur. Le journal COMPILATION_T262R.txt rapporte lake build, leanchecker et 8 nouveaux théorèmes sans axiome non standard. Les sources historiques et le manifeste sont conservés à l'identique ; seuls les roots du lakefile sont étendus. Aucune recompilation n'est revendiquée ici.

## Énoncé exact
Pour m ≥ 1 et D ≥ 0, Δ_m(D) = Σ_{d|m, d>D} μ(d)^2/φ(d) satisfait

    0 ≤ Δ_m(D) ≤ #{d|m:d>D} · (m/φ(m))/(D+1)
               ≤ τ(m) · (m/φ(m))/(D+1).

Le dénominateur D+1 est valable y compris pour D=0. Pour d|m, φ(m) ≤ (m/d)φ(d) car chaque classe réduite modulo d a au plus m/d relèvements réduits modulo m. La preuve Lean candidate utilise Nat.Ico_filter_coprime_le sur [1,m) si m>1 : (m-1)/d+1 ≤ m/d. Le cas m=1 est séparé. Puis d φ(m) ≤ m φ(d), et D+1 ≤ d. Chaque terme est donc ≤ m/(φ(m)(D+1)), car μ²≤1. L'identité déjà compilée divisorTail_mean_energy donne le même majorant pour l'énergie moyenne exacte.

Pour D=floor(X^(1/4)/(log X)^B), D+1 > X^(1/4)/(log X)^B. Les bornes classiques τ(m) ≪ε m^ε et m/φ(m) ≪ log log(3m) impliquent, uniformément pour 1≤m≤X, Δ_m(D) ≪ X^(-1/4+ε) (log X)^B log log(3X). Si T≤X^(1/2-η), ε=η/4 permet d'absorber la queue dans T^(-1/2). Cette conséquence asymptotique est sur papier uniquement ; aucune formalisation de ces deux estimations classiques n'est ajoutée.

## Compilation dans l'environnement d'audit
Depuis la racine du dossier :

    lake exe cache get
    lake build
    lake env lean T263ACheck.lean
    python test_tail_bound.py

La commande de rejeu leanchecker dépend de l'installation locale ; utiliser la même procédure que pour T262-R. Pour un audit minimal sans téléchargement, copier HorizonTailBound.lean et T263ACheck.lean dans le projet déjà compilé, ajouter leurs roots au lakefile puis compiler. Le fichier historique README.md est conservé.

Les huit déclarations de HorizonTailBound.lean sont candidates : aucun compilateur Lean ni Lake n'est disponible ici. Le test Python indépendant utilise des rationnels exacts et ne constitue pas une preuve. Voir TEST_T263A.txt.

## Architecture adoptée
1. Noyau autonome Mathlib : T261, T262, T263-A, puis démonstrations conditionnelles utilisant des hypothèses explicites de distribution, de variance et de sommes tordues. Les hypothèses doivent porter sur les poids et les paramètres réellement utilisés, et non postuler directement le résultat final. Ne pas introduire de nouvelles déclarations `axiom`.
2. Raccord analytique séparé à Goldbach.tech, épinglé à la révision historique : instancier les hypothèses avec reduced_prefix_variance, primitive_smoothedTwist_bound et les autres lemmes nécessaires, après audit des interfaces et des axiomes transitifs. Aucune modification du dépôt amont.
3. T263-B : relier le modèle de Ramanujan aux classes réduites, étendre l'énergie sur une période aux intervalles de départs, établir la variance des autres fréquences par grand crible ; intégrer Prachar. T263-C : blocs de Dirichlet et transfert réfléchi. T264 : entrée globale. T265 : BSG–Sanders et cible normalisée. Les étapes analytiques et combinatoires restent à formaliser.

Ce découplage permet de vérifier le raisonnement conditionnel indépendamment d'une preuve de GRH, et ensuite de vérifier le raccord. Il ne constitue pas en soi une certification de T260 ou de Goldbach.
