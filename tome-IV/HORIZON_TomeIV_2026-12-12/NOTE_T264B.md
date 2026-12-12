> **Mise à jour du 11/12/2026 (contre-audit)** : HorizonLogArcs compile avec Lean 4.36.0 et Mathlib fc4f59e5 après une correction de forme (argument de positivité de `mul_le_mul` : `0 ≤ K·X^(3/4)` au lieu de `0 ≤ J·V`), sans changement d'énoncé (`CORRECTIONS_T264B.patch`). Le module amont, devenu racine du graphe, compile tel quel ; toutes les déclarations amont utilisées sont publiques. `lake build`, `leanchecker` (HorizonLogArcs et upstream.GrhGoldbachExceptionDensity) et `#print axioms` passent (axiomes standards uniquement). Total certifié : 197 déclarations (+ corollaire d'audit). Les sections C et D restent des preuves papier, relues et jugées correctes. Journal : `COMPILATION_T264B.txt`.

# T264-B — Arcs rationnels logarithmiques et stratégie de raccord global

## Statut
Base T264-A, 193 déclarations selon l'audit fourni (+ corollaire d'audit).
Quatre nouvelles déclarations **candidates**, pas de compilateur Lean/Lake disponible ici.
Le fichier amont original est conservé à l'identique. HorizonLogArcs.lean importe
`upstream.GrhGoldbachExceptionDensity` et dérive deux preuves de l'amont sous
Apache-2.0, commit et changements indiqués en en-tête. La racine amont est désormais
ajoutée à lakefile.toml pour le raccord. Aucun nouvel axiome déclaré.

## A. Audit du facteur logarithmique
Dans additive_dirichlet_arc_bound (ligne 6119), A=20/log 2, K=sqrt(1+4π),
P=X^(1/4). L'amont prouve badMass≤A P², 1+sqrt φ(q)≤2P et
sqrt φ(q) U≤K X^(3/4). La conversion log X≤4P ne sert qu'au premier terme:
il est borné par 2A X^(3/4), sans perte d'exposant.
Poser J=log(3+4π)+3, V=1+log X. On a
L=log(q(2+T))+2≤log(3+4π)+2+log X≤JV.
La seconde contribution est ≤ C K J X^(3/4) V. Comme V≥1, la somme est ≤
(2A+C K J) X^(3/4) V. Le caractère ne doit satisfaire GRH que s'il est primitif.
Le théorème rational_arc_log_error reprend l'identification du profil principal
par rationalAdditive_principal et local_mangoldt_sum.

## B. Raccord au totient
L'identité d'Euler de T263-B, l'inclusion des diviseurs dans Icc 1 q,
moebiusWeight_energy et full_model_coeff_sum_le impliquent
q/φ(q)≤exp(6)(1+log q). En utilisant minor_profile_le_ratio de l'amont,
on obtient |majorProfile X q b|≤ exp(6)(1+log q) X/Q
si Q<q ou Q<q X|b|. En particulier prendre Q=D pour les grands dénominateurs.

## C. Passage au modèle rationnel exponentiellement amorti (papier uniquement)
Soit e(t)=exp(2πit), X≥256, D≥1, 4D≤sqrt X.
Posons F_D(n)=Σ_{d≤D} μ(d)c_d(n)/φ(d), et
R_X(α)=Σ_{n≥0}(Λ(n)-F_D(n)) exp(-n/X)e(nα).
Les deux séries sont absolument convergentes (F_D est borné pour D fixé).
Dirichlet fournit α=a/q+b modulo 1, q≤sqrt X, (a,q)=1,
|b|≤2/(q sqrt X). On peut réduire la fraction et réduire a modulo q.
Développer F_D en fractions réduites t=A/d dans [0,1), d≤D;
le coefficient est μ(d)/φ(d), de module ≤1. Les fractions sont distinctes.
Chaque terme de la série amortie vaut ce coefficient fois
(1-exp(-1/X)e(α+t))^(-1).

Si q≤D, la seule fréquence résonante est t=-a/q modulo 1;
son coefficient vaut μ(q)/φ(q). Si q>D elle n'est pas présente.
Pour toutes les autres fréquences, distance circulaire ρ=||α+t||≥
1/(dq)-2/(q sqrt X)≥1/(2dq)≥1/(2Dq).
Les points α+t mod 1 sont séparés d'au moins 1/D² (Farey, y compris la distance circulaire).
Si ρ_1≤...≤ρ_M sont les distances non résonantes, une boule circulaire de rayon ρ_j
contient j points séparés, donc ρ_j≥(j-1)/(2D²) pour j≥2.
Comme M≤D², Σ 1/ρ_j ≤ 2Dq+2D² H_{M-1} ≪ Dq+D² log(2D).
Le cas M=0 est trivial. Le noyau géométrique vérifie
|1-r e(θ)|²=(1-r)²+4r sin²(πθ), r=exp(-1/X),
et |sin(πθ)|≥2||θ||. Ainsi son inverse est O(1/||θ||).

Pour la résonance z=1/X-2πib, |z|≤1 dans le domaine considéré;
1/(1-exp(-z))-1/z se prolonge analytiquement en z=0 et reste bornée
sur |z|≤1, car les autres zéros de 1-exp(-z) sont à 2πi k, k≠0.
La différence entre la contribution résonante et le profil est donc O(1).
Si q>D, le profil absent est O(X(1+log q)/D) par B.
Sous GRH primitive, on en déduit uniformément
sup_α |R_X(α)| ≪ X^(3/4)(1+log X) + X(1+log X)/D
                       + sqrt X D + D² log(2D).
Pour D=floor(X^(1/4)/(log X)^B), B≥0 fixé et X suffisamment grand,
4D≤sqrt X, D≥1, et la borne est O_B(X^(3/4)(1+log X)^(B+1)).

## D. Passage au poids compact (papier uniquement)
Soit W∈C_c²(R), support dans (1/4,3/2), W=1 sur [1/3,4/3].
Poser g(u)=exp(u) W(u). Sa transformée ghat(ξ)=∫g(u)e(-ξu)du
est L¹ (deux intégrations par parties). Inversion de Fourier et Fubini
(la série amortie est absolument sommable) donnent
Σ_{n≥0}(Λ-F_D)(n) W(n/X)e(nα)
=∫ ghat(ξ) R_X(α+ξ/X) dξ.
Norme sup ≤ ||ghat||₁ sup |R_X|. La constante dépend seulement de W.
Cette voie préserve l'exposant et tous les facteurs logarithmiques.
L'utilisation d'une simple sommation d'Abel sur le majorant fréquentiel
amorti ne suffirait pas à justifier ce transfert.

## E. Reste à formaliser
C et D ne sont pas dans le fichier Lean livré. Il faut formaliser la somme géométrique,
l'espacement circulaire et la borne du noyau, puis l'inversion Fourier L¹ du poids.
Le terme principal des deux canaux et le moment d'ordre 4, la concentration additive,
les conversions asymptotiques et le raccord effectif de Prachar restent à effectuer.
Le théorème final de Goldbach n'est pas démontré; GRH reste un antécédent explicite.

## F. Tests
43551 contrôles de régression: 42051 exacts (rationnels), 1500 flottants.
Ils ne testent ni la vérité de GRH ni la borne de von Mangoldt issue de l'amont.
Voir TEST_T264B.txt.
