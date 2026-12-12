> **Mise à jour du 11/12/2026 (contre-audit)** : les deux modules compilent avec Lean 4.36.0 et Mathlib fc4f59e5 après des corrections de forme (import manquant, nom ambigu, projections, cast, nom de lemme), sans changement d'énoncé (`CORRECTIONS_T264A.patch`). `lake build`, rejeu `leanchecker` et `#print axioms` passent (axiomes standards uniquement). Journal : `COMPILATION_T264A.txt`.

# T264-A — Norme globale et masses des canaux

Statut : preuves papier et 17 déclarations Lean candidates. Aucun compilateur Lean/Lake accessible à l'auteur. La base T263-F3 est certifiée selon COMPILATION_T263F3.txt, non rejouée ici.

## Norme globale

Poser C = log 4 + 4. Mathlib à fc4f59e5, Chebyshev.sum_range_vonMangoldt_le, donne ∑_{n<M} Λ(n) ≤ C M. Comme 0 ≤ Λ(n) ≤ log M pour M≥1 et n<M, ∑ Λ² ≤ C M log M. Avec fullModel_energy_le, on obtient

E(D,M) = 2 C M log M + 2(M+D⁴)e⁶(1+log D),

majorant de ∑_{n<M}|Λ(n)−F_D(n)|². Un poids de module ≤1 ne l'augmente pas. La réflexion n−r ne répète pas de terme si r≤n<M ; d'où le budget sur tout K respectant cette condition. Cette dernière condition est indispensable pour éviter la soustraction tronquée dans ℕ.

## Masses

Pour le canal premier, la population est incluse dans primesLE N. Chebyshev.pi_le_log4_mul_div donne la borne explicite π(N) ≤ log(4) N/log(√N)+√N (N>1).

Pour le canal semi, soit P(Y)={(p,q)∈ℕ² : p,q≥1,pq≤Y}. Ici p,q sont des entiers quelconques, pas nécessairement premiers. La bijection (p,q)↦(pq,p) avec les couples (n,d), n≤Y,d|n, donne

∑_{(p,q)∈P(Y)} Λ(p) = ∑_{n≤Y}∑_{d|n}Λ(d) = ∑_{n≤Y}log n ≤ Y log Y.

Puis ∑_{(p,q)∈P(Y)} Λ(p)Λ(q) ≤ C∑_{p≤Y} Λ(p)⌊Y/p⌋ ≤ C Y log Y, par Chebyshev.psi_le_const_mul_self et positivité.

Chaque r de la population semi a un témoin (p,q) premier satisfaisant N<p³, N<q³, pq=r≤N. On en choisit un ; l'injectivité résulte de pq=r, sans unicité de factorisation. Chaque poids vaut log p log q ≥ (log N/3)². Donc M_Q(N)(log N/3)² ≤ C N log N et pour N>1, M_Q(N)≤9C N/log N. Les carrés premiers sont comptés une seule fois. Les indicatrices ont exactement la masse comme norme quadratique. Ce sont des bornes supérieures, pas des asymptotiques ni des bornes inférieures.

## Analyse de l'amont pour T264-B

upstream/GrhGoldbachExceptionDensity.lean est conservé byte pour byte (SHA256 cdd98688f629374c4635eb35f2ff636c49e0569a23d755d9e511e1027d73a1f4). Le journal fourni certifie primitive_smoothedTwist_bound ; aucune compilation supplémentaire n'a été faite ici. La déclaration publique rational_arc_error (ligne 6324 dans le fichier numéroté à partir de 1) existe déjà, mais contient une perte X^η et porte sur une série exponentiellement amortie et un profil d'arc, et non sur notre résidu compact. Elle ne ferme donc pas T264-B. L'étape additive_dirichlet_arc_bound (ligne 6119) remplace le logarithme par une puissance dans hlog. On peut garder hlog ≤ log X + log(3+4π)+2 et conserver le majorant de badMass déjà établi pour obtenir sur papier O(X^(3/4)(1+log X)) pour l'erreur d'arc, conditionnellement à GRH. Réécriture et compilation à faire.

Pour comparer au modèle rationnel global, la queue d'arcs q>D coûte X/φ(q). Notre identité d'Euler et quarter_arithmetic_sum_le donnent q/φ(q)≤e⁶(1+log q) directement (on majore la somme sur les diviseurs par la somme entière). Les fréquences non coïncidentes doivent encore être contrôlées et le transfert de l'amortissement exponentiel au poids compact doit être prouvé. Un X^η fixe ne peut pas être absorbé par une économie exp(−L^β). Aucune borne globale spectrale du résidu n'est annoncée certifiée ici.

## Obligations restantes

- T264-B : arc logarithmique, comparaison à F_D, transfert au lissage compact, contrôle du sup Fourier.
- T264-C : évaluation du terme principal des deux canaux en progressions et série singulière ; énergie additive globale.
- T265 : comptage du changement de support, assemblage local/global, extraction BSG–Sanders, asymptotiques, décharge Prachar et GRH si possible.

Le Tome IV reste conditionnel tant que ces raccords ne sont pas vérifiés.
