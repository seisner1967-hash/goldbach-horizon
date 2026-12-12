> **Mise à jour du 11/12/2026 (contre-audit)** : HorizonChannelMain compile avec Lean 4.36.0 et Mathlib fc4f59e5 après deux corrections internes aux preuves (cast entier dans `shiftedRow_mod`, argument explicite de `W_plateau`), sans changement d'énoncé (`CORRECTIONS_T264C1.patch`). `lake build`, `leanchecker` et `#print axioms` passent (13 déclarations, axiomes standards uniquement). Total certifié : 276 déclarations (+ corollaire d'audit). Le module est inconditionnel. L'estimation en progressions de la section « Distribution des canaux » n'existe ni dans Mathlib ni dans l'amont (relevé dans `COMPILATION_T264C1.txt`). Journal : `COMPILATION_T264C1.txt`.

# HORIZON — T264-C1 : terme principal rationnel et signal central

## Statut
Base : Horizon_T264Bquater_compile.zip, 263 déclarations selon le journal de contre-audit, plus le corollaire d'audit. Les 13 déclarations nouvelles sont des candidats Lean non compilés dans l'environnement de livraison. Aucun nouvel axiome. Les hypothèses analytiques existantes restent PrimitiveGRH et PracharReducedPrefix, distinctes. Le présent module ne les utilise pas directement.

## Identité finie
Pour d>0, U_d={0≤b<d : gcd(b,d)=1}. Utiliser des arguments réels signés pour éviter N-b tronqué quand b>N. En développant c_d(N-b) et en échangeant les sommes, la somme intérieure sur b vaut conj(c_d(a))=μ(d) pour a réduit. Donc Σ_{b∈U_d} c_d(N-b)=μ(d)c_d(N), avec c_d étendu périodiquement aux entiers. Le cas d=1 est inclus.

Pour S⊂[0,N] réduit modulo chaque d≤D, écrire M=|S|, A_d(b)=#{r∈S:r≡b mod d}, ε_d≥max_{b∈U_d}|A_d(b)-M/φ(d)|. Le terme principal tronqué est S_D(N)=Σ_{d≤D} μ(d)^2 c_d(N)/φ(d)^2. Exactement :

Σ_{r∈S}F_D(N-r)−M S_D(N) = Σ_{d≤D} μ(d)/φ(d) Σ_{b∈U_d}(A_d(b)−M/φ(d)) c_d(N-b).

La norme est ≤ Σ_{d≤D} |μ(d)|/φ(d) ε_d Σ_{b∈U_d}|c_d(N-b)|. Ceci est un raccord algébrique, non un théorème de distribution.

## Estimation papier du budget L1 (à formaliser)
Par la formule de Möbius, Σ_{b mod d}|c_d(N-b)|≤Σ_{e|d} e |μ(d/e)| (d/e)≤d τ(d). Les classes réduites sont un sous-ensemble. Avec totient_ratio_log et Σ_{d≤D}τ(d)=Σ_{a≤D}⌊D/a⌋≤D(1+log D), le budget pondéré est ≤ e^6 D(1+log D)^2 max ε_d. Ce raccourci évite de devoir prouver d'abord l'identité exacte Σ|c_d|=φ(d)τ(d) pour d sans carré. Il coûte éventuellement un logarithme, acceptable en augmentant B.

## Distribution des canaux — obligation ouverte en Lean
Sous l'estimation classique GRH uniforme pour le comptage de premiers dans un intervalle et une classe réduite : π(v;d,b)−π(u;d,b)−(π(v)−π(u))/φ(d) = O(√v log²(2v d)), uniformément en u≤v. Cette estimation doit être importée ou prouvée sous une hypothèse explicite ; elle n'est pas un théorème nouveau du fichier C1.
Pour N∈(X,2X], D≤X^(1/4), X assez grand : tous les r du canal premier sont >D ; pour les semipremiers les deux facteurs sont >N^(1/3)>D. Pour P, ε_d=O(√X L²). Pour Q, fixer le plus petit facteur p≤√N, puis compter q premier dans l'intervalle [ceil(N/(3p)), floor(2N/(3p))] intersecté avec [p,∞) et q>N^(1/3). Chaque produit est compté une fois (carrés inclus). La congruence pq≡b est une classe réduite de q puisque p est inversible modulo d. L'erreur par p est O(√(N/p) L²). En sommant sur p≤√N, même en incluant tous les entiers, Σ p^(-1/2)≤2N^(1/4), donc ε_d=O(X^(3/4)L²). Ce raisonnement donne, pour les deux canaux, une erreur O(D X^(3/4)L^4). Avec D=floor(X^(1/4)L^(-B)), B>A+4 (et marge), cette erreur est o(X/L^A).

## Queue de la série singulière — preuve papier
Pour d sans carré, multiplicativité de c_d(N) en d (CRT), c_p(N)=p−1 si p|N et −1 sinon. Le produit absolu pondéré à l'exposant 1/2 est
∏_{p|N}(1+√p/(p−1)) ∏_{p∤N}(1+√p/(p−1)^2).
Le second est borné par convergence de Σ n^(−3/2). Le logarithme du premier est O(√log(3N)) : scinder à L=log(3N), sommer p^(-1/2) pour p≤L, et utiliser # facteurs premiers ≤log N/log 2 pour p>L. Rankin donne |S(N)−S_D(N)|≤D^(−1/2)exp(O(√L)). L'identification avec la série singulière historique (pour N pair) suit du produit non pondéré : facteur 2 pour p=2, 1−1/(p−1)^2 pour p impair ne divisant pas N, facteur p/(p−1) sinon. Cette identité et la queue restent à formaliser. La masse O(X/L) de T264-A rend la queue o(X/L^A).

## Signal et poids
Pour X≤N≤2X et r∈central N, X/3≤N−r≤4X/3. Le poids scaledWeight X vaut exactement 1 sur ces arguments. Le résidu est Λ−F_D ; primeDefect=Λ−θ. Le signal moins le modèle rationnel est exactement la corrélation du résidu lissé moins Σ primeDefect. La réflexion r↦N−r est injective sur r≤N. Les défauts non nuls sont dans powerRectangle N ; leur norme est ≤log N. Donc ||Σ primeDefect(N−r)||≤floor(sqrt N) floor(log₂ N) log N=O(√X L²). La borne L1 est plus fine ; Cauchy–Schwarz avec la masse O(X/L) et le budget quadratique O(√X L³) donnerait aussi O(X^(3/4)L), déjà suffisant asymptotiquement pour T264-C.

## Prochaine obligation
C2 : coprimalité spécifique aux canaux, norme L1 des lignes de Ramanujan, borne harmonique des diviseurs, estimation AP sous GRH, identification et queue du produit eulérien. Ensuite D : Parseval fini et Hölder 4/3 (le moment 4 du résidu seul ne suffit pas à obtenir l'énergie additive voulue sans inclure la transformée du canal). T265 : BSG–Sanders, gel effectif, conversions asymptotiques et décharge de Prachar. Aucun résultat de Goldbach universel n'est revendiqué.
