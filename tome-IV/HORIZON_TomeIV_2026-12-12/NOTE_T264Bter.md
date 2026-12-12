> **Mise à jour du 11/12/2026 (contre-audit)** : les cinq modules compilent avec Lean 4.36.0 et Mathlib fc4f59e5. HorizonArcModelBound et HorizonCompactWeight passent tels quels ; corrections de forme ailleurs (liste simp de damped_inverse_le, parenthèses autour d'une valeur absolue imbriquée, jetons '|*' et '≤s' séparés par des espaces, Nat.one_le_pow au lieu d'un positivity), sans changement d'énoncé (`CORRECTIONS_T264Bter.patch`). `lake build`, `leanchecker` sur les cinq modules et `#print axioms` passent (28 déclarations, axiomes standards uniquement). Total certifié : 244 déclarations (+ corollaire d'audit). La borne globale sous GRH (section 3) reste sur papier, relue et jugée correcte. Journal : `COMPILATION_T264Bter.txt`.

# HORIZON T264-B ter — 11 décembre 2026

Statut : candidat non compilé. Base : Horizon_T264Bbis_compile.zip, 216 déclarations selon le journal d'audit, plus le corollaire. Aucune modification des sources Lean historiques, de Mathlib ou de l'amont. L'import WienerIkehara historique est conservé.

## 1. Noyau analytique
Pour 0<|z|≤1, Complex.exp_bound à n=2 donne |exp(-z)-1+z|≤3|z|²/4. La norme de 1-exp(-z) est ≥|z|/4, donc l'écart entre les inverses est ≤3. Pour t centré dans [-1/2,1/2), Jordan donne 4|t|≤|1-e(t)|. Le lemme damped_chord_le donne |1-r e(t)|≥2|t| (0≤r≤1). Aucun nouvel axiome.

## 2. Géométrie et modèle
On travaille au centre négatif : s=(q,v) réduit, alpha=b-v/q. Cela permet d'isoler s, sans introduire une seconde paire dans chaque preuve. Pour deux fractions réduites distinctes p,s, leur différence moins tout entier est de module ≥1/(p.1*s.1) (numérateur entier non nul). En particulier, pour |b|≤1/(2Dq), toutes les distances centrées hors s sont ≥1/(2Dq). Sur chacun des deux demi-cercles, les distances des points sont séparées de 1/D² ; appliquer twoSides_reciprocal_le. La somme des inverses est ≤4Dq+2D²(1+log D²).

Avec |mu(d)/phi(d)|≤1, le noyau amorti divise le budget par deux. Le théorème candidat model_arc_compare isole s par add_sum_erase si s est dans fullPairs D ; sinon il ne comporte aucune résonance. Avec r=exp(-1/X), z=1/X-2πib, X≥256, |b|≤1/8, on a z≠0, |z|≤1 et r e(b)=exp(-z). model_profile_arc_compare compare directement la série géométrique à majorProfile, en utilisant minor_profile_log pour q>D. Borne :

    2Dq + D²(1+log D²) + 3 + exp(6)(1+log q)X/D.

La dernière contribution est inutile lorsque q≤D mais reste positive et peut donc être gardée dans la borne uniforme.

## 3. Passage global sous GRH : preuve papier et obligations Lean
Pour chaque alpha, réduire modulo 1, puis appliquer Dirichlet avec floor(sqrt X). On obtient a/q réduit, q≤sqrt X, |b|≤2/(q sqrt X). Sous 4D≤sqrt X, |b|≤1/(2Dq). Pour travailler au centre négatif, poser v=(q-a) mod q ; si q=1, v=0. Les phases ne changent pas par translation entière. L'estimation certifiée rational_arc_log_error de T264-B s'applique au centre positif a/q. Le théorème model_profile_arc_compare s'applique au centre négatif -v/q. Les deux profils sont majorProfile X q b. Les termes n=0 de Lambda (nul) et F_D (en général non nul) restent inclus. Par différence, sous GRH primitive :

    sup_alpha |R_X(alpha)| ≤ C X^(3/4)(1+log X)
        + 2D sqrt X + D²(1+log D²) + 3
        + exp(6)(1+log X)X/D.

D=floor(X^(1/4)/log(X)^B) pour B≥0 fixé donne O_B(X^(3/4)(1+log X)^(B+1)). Ces dernières conversions sont reportées à T265.

Obligations Lean non livrées ici : sélection uniforme des arcs via Dirichlet et réduction modulo 1, identification de la série Mangoldt amont avec twistSeries, sommabilité absolue du résidu amorti et assemblage des deux estimations. Elles ne constituent pas de nouvelles hypothèses analytiques. Pour la sommabilité : mangoldtWeight_summable est publique ; |F_D(n)|≤card(fullPairs D) par le développement fini et les poids ≤1, donc domination géométrique. Le passage de r^n à exp(-n/X) est Real.exp_nat_mul.

## 4. Poids compact
W est le ContDiffBump de centre 5/6, rayon intérieur 1/2 et extérieur 13/24. 0≤W≤1, plateau [1/3,4/3], support fermé inclus dans [7/24,33/24]. g(u)=exp(u)W(u), vu comme complexe, est lisse et à support compact. compact_weight_transfer réutilise compact_transfer de T264-B bis. La constante ne dépend que du poids. Le passage de la série compacte à la somme finie et la Lipschitzianité uniforme nécessaire à T263-F3 restent à écrire. Sur papier, W' est continu à support compact, donc borné, d'où Lipschitzianité. Le résidu global compact possède la même borne O_B,W(X^(3/4)(1+log X)^(B+1)).

## 5. Limites
Les cinq modules et 28 théorèmes sont des candidats Lean, non vérifiés par le compilateur. Ils ne donnent pas encore un théorème Lean de borne globale sous GRH. Aucun sorry/admit/axiom ajouté. Les tests exacts concernent uniquement la géométrie rationnelle et la résonance, les essais en flottants ne certifient pas l'analyse.
