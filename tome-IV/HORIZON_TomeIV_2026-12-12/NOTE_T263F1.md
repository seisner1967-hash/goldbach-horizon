> **Mise à jour du 11/12/2026 (contre-audit)** : les deux modules compilent avec Lean 4.36.0 et Mathlib fc4f59e5 après deux corrections (le nom `partial`, mot-clé réservé, devient `partialSum` ; une injectivité), sans changement d'énoncé (`CORRECTIONS_T263F1.patch`). `lake build`, rejeu `leanchecker` et `#print axioms` passent (axiomes standards uniquement). Journal : `COMPILATION_T263F1.txt`.

# T263-F1 — noyau de variance fréquentielle

Base : Horizon_T263Eter_compile.zip (audit, 130 théorèmes publics + corollaire d'audit). Les nouveaux modules sont candidats non compilés ici. Le fichier upstream et le manifeste sont inchangés. Aucun nouvel axiome, sorry ou admit dans les nouveaux modules.

## Théorème fini sur papier

Soit T≥1, R=⌊√T⌋, q≥1, X≥100, qT≤X/100, S un ensemble fini de départs entiers dans [X/5,2X]. Soit f un poids complexe. Supposons A,B≥0 et, pour toutes les translations de départs requises ci-dessous et tous les préfixes j≤R de pas m=qr, une borne quadratique Aj+Bj² (après réunion des deux sous-ensembles de départs). Cette hypothèse intermédiaire doit être obtenue par les théorèmes de T263-E bis, pas ajoutée comme hypothèse analytique finale.

Dirichlet donne 1≤r≤R et c∈ℤ avec |γ|=|rα−c|≤1/(R+1). Écrire les indices t=0,…,T−1 comme t=a+r(bR+j), a=t mod r, b=(t div r) div R, j=(t div r) mod R. Les fibres de (a,b) sont des segments j=0,…,n_b−1 de longueur ≤R. Le nombre K de fibres non vides est ≤r(⌊T/(rR)⌋+1), donc KR≤T+rR. Aucun besoin de coprimalité de c et r.

Pour le premier indice effectif t₀=1+a+rbR d'un bloc, f(x+q(t₀+rj))=f(y+qr(j+1)), y=x+q(t₀−r), calculé dans ℤ puis reconnu positif. Le terme constant de phase est e(t₀α); le facteur variable e(jγ) remplace e(jrα) exactement.

Le raccord de géométrie exige deux échelles : si x≤X, alors y∈[⌊X/8⌋,2X]; si x>X, alors y∈[⌊2X/8⌋,4X]. En effet qT≤X/100, |y−x|≤qT et 3qrR≤3qT≤⌊X/8⌋ (la quantité à gauche est entière). Les translations sont injectives. Ainsi les budgets certifiés sur les échelles X et 2X peuvent être additionnés pour chaque bloc. Ne pas appliquer le budget à X seul aux départs proches de 2X. Pour le préfixe j=0, l'énergie est nulle. Pour f=fullModel−mangoldtC le signe est opposé à fullPrefix, sans effet sur les normes. Pour un poids supplémentaire de lissage, un raccord d'Abel distinct est requis, ou il faut expliciter son support et sa variation.

Poser P_j(x)=Σ_{i<j}z_i(x) sur un bloc. L'identité d'Abel (endpoint à n) est
Σ_{j<n}z_j w_j=P_n w_n+Σ_{j<n}P_{j+1}(w_j−w_{j+1}).
Si chaque P_j a énergie ≤U, |w_n|≤1 et |w_{j+1}−w_j|≤δ, Cauchy–Schwarz donne une énergie ≤2(1+n²δ²)U. Ici δ≤2π/R et U=AR+BR². Le coût par bloc est C₀ U, C₀=2(1+(2π)²). Cauchy–Schwarz sur les K blocs donne
V≤C₀ K²(AR+BR²).
Comme R=⌊√T⌋≥√T/2, K≤T/R+R≤3√T, donc
V≤9 C₀ (A T^{3/2}+B T²).
Cette preuve est valable pour tout α. L'énoncé fini avant racines est R² V≤C₀(T+rR)²(AR+BR²).

Pour les préfixes de T263-E bis et D⁴≤X, on peut prendre A≪X(1+log X)^4, B≪X·sup_{1≤m≤qR}Δ_m(D)+√X(1+log X)^3. Les constantes englobent le passage à 2X. Après division par XT², la variance vaut ≪(1+log X)^4/√T+sup Δ+X^{-1/2}(1+log X)^3. La majoration uniforme certifiée dans T263-E ter permet l'absorption des deux derniers termes dans le régime T≤X^{1/2−η}, D=⌊X^{1/4}/L^B₀⌋. Les conversions asymptotiques restent pour T265.

## Statut Lean précis

HorizonAbelEnergy.lean : 8 théorèmes candidats sur l'énergie, l'identité d'Abel et le contrôle d'un bloc. HorizonDirichletBlocks.lean : 14 théorèmes candidats sur les phases, Dirichlet, la reconstruction/injection des indices, le cardinal des blocs et l'assemblage d'une famille de blocs donnée. Les signatures de Dirichlet et de la borne trigonométrique ont été vérifiées dans les sources Mathlib à fc4f59e5. Les nouveaux modules ne déclarent aucun axiome.

Restent à coder : la description des fibres comme segments initiaux, l'identité de regroupement de la somme t<T, les translations injectives des départs et les deux budgets explicites issus de T263-E bis, puis l'interface avec reflected_square_any. L'existence de ces raccords est démontrée sur papier ici, pas prétendue certifiée. L'assemblage final sous Prachar ne figure pas encore dans ce candidat. Aucun outil Lean/Lake accessible ici. Les tests Python ne vérifient ni Prachar ni GRH, et les contrôles de phases utilisent des flottants (non rigoureux au sens des intervalles).

## Références techniques
- Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Mathlib/NumberTheory/DiophantineApproximation/Basic.lean : Real.exists_nat_abs_mul_sub_round_le.
- Même révision, Mathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.lean : Real.norm_exp_I_mul_ofReal_sub_one_le.
- Même révision, Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean : Complex.exp_int_mul_two_pi_mul_I.
- Upstream GrhGoldbachExceptionDensity.lean, conservé sans modification pour T264.
