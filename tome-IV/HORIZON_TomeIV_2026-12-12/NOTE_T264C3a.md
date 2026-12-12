> **Mise à jour du 11/12/2026 (contre-audit)** : les deux modules compilent avec Lean 4.36.0 et Mathlib fc4f59e5 après quatre corrections internes aux preuves (`CORRECTIONS_T264C3a.patch`), sans changement d'énoncé. `lake build`, `leanchecker` sur les deux modules et `#print axioms` passent (24 déclarations, axiomes standards uniquement). Total certifié : 393 déclarations (+ corollaire d'audit). Sont certifiés, sans condition : `finite_main_log_budgets`, `truncatedSingular_eq_upstream` (pont exact entre les deux définitions historiques) et `wider_rankin_error` (uniforme en P ≥ D). La section D (produit infini) reste sur papier. Journal : `COMPILATION_T264C3a.txt`.

# HORIZON — T264-C3a — poids de Ramanujan et pont eulérien

Statut : candidat Lean, non compilé par l'auteur. Base T264-C2f auditée : 369 déclarations + corollaire. Aucune nouvelle hypothèse analytique dans les deux modules.

## A. Poids finis
Pour d>0, τ(d)=card(d.divisors). La ligne historique shiftedRow d N b est signée. Pour b<d, la translation N→N+d est une période et permet d'appliquer la formule de Möbius à N+d−b, sans troncature de la soustraction. Pour e|d, la condition e|(N+d−b) implique b≡N+d (mod e). Chaque classe contient d/e entiers dans [0,d), et le lemme de C2a donne le majorant exact (d−1)/e+1=d/e. Par triangle et |μ|≤1, puis échange des sommes, Σ_b |shiftedRow|≤dτ(d). La restriction aux classes réduites ne peut augmenter la somme. Le théorème certifié totient_ratio_log donne w_d≤exp(6)(1+log d)τ(d).

Réindexer (n,e), e|n, 1≤n≤D par (e,n/e). Ainsi Στ(d)=Σ_{a≤D}⌊D/a⌋≤D H_D et Στ(d)/d=Σ_{ab≤D}1/(ab)≤H_D², avec H_D≤1+log D. Donc Σw_d≤exp(6) D(1+log D)^2 et Σw_d/d≤exp(6)(1+log D)^3. Le théorème finite_main_log_budgets consomme précisément une borne U+V/d des écarts de C2 et livre U exp(6)D(1+log D)^2+V exp(6)(1+log D)^3. Aucune majoration asymptotique de sharpAPBudget n'est revendiquée en Lean ici.

## B. Pont historique et signes
Le fichier amont épinglé contient squarefree_ramanujan_sum (public, l.4586), totient_primeSupport, ramanujanMass_support et sum_moduli_by_support (privés, vers l.4958–5046). Les preuves privées ont été adaptées dans un module Horizon distinct, avec attribution Apache-2.0 ; l'original reste intact. L'amont utilise exp(−2πina/q), notre wave utilise exp(+2πina/q). La conjugaison relie les deux et fixe les facteurs locaux réels. Pour un support S de premiers distincts, q=∏p∈S p est sans carré et μ(q)^2=1. Donc μ(q)^2 c_q(N)/φ(q)^2=∏p∈S localTerm(N,p). Si q n'est pas sans carré, le coefficient est nul. La bijection q↔primeFactors q donne exactement Horizon.ChannelMain.truncatedSingular D N = ↑(GoldbachDensity.truncatedSingular N D), y compris q=1 et D=0.

## C. Deux coupures distinctes (nouveau raccord)
Écrivons F_P(N)=∏_{p≤P}(1+localTerm(N,p)). Pour P≥D≥1, la somme sur les supports de premiers ≤P de produit ≤D ne dépend pas de P. Tout premier d'un tel support divise son produit, et est donc ≤D. Le développement du produit et Rankin donnent

|F_P(N)−S_D(N)| ≤ D^(−1/2) Σ_{S⊂primesThrough P} sqrt(∏S)|∏_{p∈S}localTerm(N,p)|
≤ C_eps N^eps/sqrt(D)

pour N>0, uniformément en P≥D, par weighted_singular_sum et weighted_euler_bound de l'amont. Cette version évite une seconde estimation de queue lorsque l'on passe P→∞. Les énoncés Lean de ce lot sont finis. La positivité de S_D suit de singular_product_lower et de E petit : Re S_D≥1−E. Ne pas utiliser truncated_singular_positive, dont N≤D^4 n'est pas compatible avec la coupure de HORIZON.

## D. Produit infini (preuve papier, prochaine formalisation)
Pour N>0 pair, le facteur à 2 vaut 2. Pour p>2, le facteur vaut b_p=1−1/(p−1)^2 si p ne divise pas N ; s'il divise N, il vaut b_p*(p−1)/(p−2). Les facteurs b_p sont strictement positifs et Σ(1−b_p) converge par comparaison avec Σ_{k≥2} k^(−2). Le produit converge ; le minorant télescopique ∏_{k=2}^{M−1}(1−1/k²)=M/(2(M−1)) donne C₂≥1/2. Les facteurs correctifs sont en nombre fini (N>0) et présents dès P≥N. Donc F_P(N)→2 C₂∏_{p|N,p>2}(p−1)/(p−2)=singularSeries N. Par continuité de la valeur absolue, la borne uniforme de C se transmet sans changement au produit infini. Pour eps=1/16 et D=floor(X^(1/4)L^(−B)), N∈[X,2X], la queue est O(X^(−1/16)L^(B/2)); multipliée par une masse O(X/L), elle est o(X/L^A) pour A,B fixes. Cette section n'est pas formalisée dans ce lot. Le cas N impair n'identifie pas la définition historique (facteur 2) et est exclu de cette conclusion.

## E. Suite
C3b : convergence HasProd, identification avec singularSeries, puis décomposition signal et budget total. T264-D : Parseval fini, Hölder, énergie additive. T265 : conversions asymptotiques des budgets de C2, gel des supports et BSG–Sanders. Le programme final conserve PrimitiveGRH et PracharReducedPrefix tant que Prachar n'est pas déchargé.

## Tests
Tests Python exacts (fractions), indépendants de Lean : comptage, périodicité, formule de Möbius, poids, bijection par supports, produits finis, et Rankin avec poids arrondis par excès à ceil(sqrt(m)). Le dernier test ne prouve pas la borne analytique uniforme C_eps N^eps ; celle-ci est reprise de l'amont. Aucun compilateur Lean disponible dans l'environnement auteur.
