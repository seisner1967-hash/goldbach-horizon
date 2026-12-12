> **Mise à jour du 11/12/2026 (contre-audit)** : HorizonProgressionSmooth compile avec Lean 4.36.0 et Mathlib fc4f59e5 après deux corrections (`CORRECTIONS_T264C2a.patch`) : sens de réécriture de `sum_filter`, et qualification de `truncatedSingular` (ambigu avec la définition amont), seule modification du texte d'un énoncé, sans changement de sens. `lake build`, `leanchecker` et `#print axioms` passent (6 déclarations, axiomes standards uniquement). Total certifié : 282 déclarations (+ corollaire d'audit). L'estimation (★) reste une preuve papier, relue et jugée correcte. Journal : `COMPILATION_T264C2a.txt`.

# T264-C2a — Distribution par lissage à deux budgets

Base : Horizon_T264C1_compile.zip, 276 déclarations selon le journal fourni, hors corollaire d'audit. Ce dossier ajoute six théorèmes candidats, non compilés ici. Aucun axiome supplémentaire. La preuve analytique ci-dessous est une preuve papier, non la conclusion du module Lean.

## 1. Interface requise et paramètres

X entier tendant vers l'infini, N dans [X,2X], L=log X, A>0 fixé. Fixer K>A+5, δ=L^{-K}, puis B>A+K/2+6, D=floor(X^{1/4}L^{-B}). Les constantes peuvent dépendre de K,B et de la fonction de lissage fixe, mais pas de N,p,d,b. Les estimations sont pour X suffisamment grand. Les deux antécédents analytiques actuellement certifiés restent PrimitiveGRH et PracharReducedPrefix. On ne postule pas de troisième antécédent pour la preuve papier ci-dessous ; sa formalisation complète reste ouverte.

## 2. Sommes de caractères non principaux, à fréquence variable

Pour Y≥sqrt(X), Y≤2X, d≤D, χ non principal modulo d, posons a_n=χ(n)Λ(n)exp(-n/Y). Cette suite est absolument sommable (mangoldtWeight_summable et |χ|≤1). Posons z=(1+2πit)/Y. Alors twistSeries(a,-t/Y)=smoothedTwist χ z. Pour |t|≤Y/(8π), Y≥2, |z|≤1 et Re z=1/Y. Sous PrimitiveGRH, primitive_smoothedTwist_bound donne pour le caractère primitif induisant χ (qui n'est pas principal) :

    |smoothedTwist| ≤ C sqrt(Y) (1+|t|)^{1/2} log(2d(2+|t|)).

En effet |z|^{-1/2}(|z|/Re z)=sqrt(Y)(1+4π²t²)^{1/4}. Pour remonter au module d, appliquer directement sequenceTwist_changeLevel à w_n=Λ(n)exp(-n/Y)e(-nt/Y), dont la norme est celle de mangoldtWeight. Le coût badMass(d,Y) ≤ (log d/log 2)(1+log Y) est déjà prouvé en amont. Il ne faut PAS utiliser additive_from_primitive, qui introduit une perte sqrt(phi(d)) inutile ici. Le nouveau candidat nonprincipal_sequence_bound encapsule ce changement de niveau. Pour les grandes fréquences, le majorant trivial O(Y) découle de Chebyshev et d'une sommation par blocs de longueur ceil(Y) contre exp(-n/Y).

## 3. Lissage uniforme d'une fenêtre

Choisir une fonction κ≥0, C∞, support [-1,1], intégrale 1, fixe. κδ(u)=δ^{-1}κ(u/δ). Pour un intervalle normalisé [a,b]⊂[0,1] poser G=1_[a,b]*κδ. Alors 0≤G≤1, G est C∞ à support [-δ,1+δ] ; hors des deux voisinages de rayon δ des extrémités, G=1_[a,b]. Cela reste vrai pour un intervalle de longueur <2δ (les voisinages se recouvrent), et l'intervalle vide est traité par un poids nul. Poser g(u)=exp(u)G(u). Exactement : g=(exp(u)1_[a,b])*(exp(u)κδ(u)). La transformée inverse ψ de g vérifie uniformément en a,b et 0<δ≤1 :

    |ψ(t)| ≪ min(1,|t|^{-1}) min(1,(δ|t|)^{-2}).

Premier facteur : intégrale explicite de exp((1+2πit)u) sur [a,b], et majoration triviale. Second facteur : changer de variable u=δv, puis intégrer deux fois par parties sur le support fixe ; les dérivées de exp(δv)κ(v) sont uniformément bornées en L¹. Ce sont des estimations papier, non encore des lemmes Lean. Les conventions de signe de l'inversion sont celles de HorizonSchwartzTransfer.

En particulier ∫ (1+|t|)^{1/2}|ψ(t)| dt ≪ δ^{-1/2} : découper à 1 et δ^{-1}. Pour T≥1, ∫_{|t|>T}|ψ(t)| dt ≪ δ^{-2} T^{-2}. Par multiplier_identity, la somme lissée des χ(n)Λ(n) est l'intégrale du twist amorti contre ψ. Le nouveau candidat multiplier_envelope_bound permet de majorer cette intégrale par une enveloppe dépendant de t, sous une hypothèse d'intégrabilité explicite. Sur |t|≤Y/(8π), log(2d(2+|t|))≪ L ; au-delà, utiliser O(Y). On obtient

    |Σ χ(n)Λ(n)G(n/Y)| ≪ sqrt(Y) δ^{-1/2} L + L²(1+log(1/δ)) + δ^{-2}/Y.

Le terme logarithmique provient de badMass et de ∫|ψ| ; pour Y≥sqrt(X) et δ=L^{-K}, les deux derniers termes sont absorbés asymptotiquement par sqrt(Y)L^{K/2+2}. Cette majoration ne requiert pas une formule explicite à coupure nette.

## 4. Moyenne réduite et retour à la coupure nette

Pour chaque classe réduite, l'orthogonalité des caractères (coefficients de module 1/φ(d)) donne l'écart de la somme lissée à la moyenne des classes réduites ≤ le maximum des twists NON PRINCIPAUX. Le caractère principal s'annule exactement. Le cas d=1 est nul. Les lemmes publics amont charCoefficient_inversion et progression_error_of_character_error sont des modèles pour la formalisation ; le dernier concerne une coupure nette et un terme principal X, il ne doit pas être appliqué tel quel au poids G.

Passage Λ→θ : le poids G est ≤1 et les puissances propres dans [0,2Y] coûtent O(sqrt(Y)(1+log Y)^2) par le rectangle certifié de T263-E bis, en norme L¹. Le changement de classe à moyenne peut coûter deux fois ce budget.

Passage de G à 1_[a,b] : les deux bandes de longueur 2δY contiennent chacune O(δY/d+1) entiers d'une classe fixée, donc le coût pour θ est O((δY/d+1)log(2Y)). Le même coût uniforme vaut pour la moyenne des classes réduites, donc facteur 2 au plus. interval_class_card_le et centered_perturbation constituent les raccords finis proposés. Attention : majorer les bandes par leur cardinal total O(δY) ferait perdre la coupure au quart.

Pour passer aux premiers non pondérés, appliquer Abel à la fonction 1/log u aux sommes de θ sur tous les sous-intervalles initiaux de I⊂[sqrt(Y),Y], Y≥4. Les bornes sont uniformes dans les extrémités. Le facteur de variation totale, terme terminal compris, est au plus 1/log(sqrt(Y))=2/log Y ; ceci absorbe le log du budget des bandes. Aucun multiplicateur 1/log dépendant de X n'est nécessaire dans la transformée de Schwartz. On obtient (avec une marge dans l'exposant) :

    |π(I;d,b)−π_d(I)/φ(d)| ≪ sqrt(Y) L^{K/2+2}+δY/d+1.   (★)

Ici π_d compte seulement les premiers réduits ; la moyenne est exacte, non une approximation par Li. La restriction I⊂[sqrt(Y),Y] est suffisante pour les deux canaux. Elle est importante dans le passage d'Abel. Il n'est pas nécessaire d'établir (★) pour tous les intervalles commençant près de 1.

## 5. Semipremiers et moyenne sur les dénominateurs

Canal premier : Y=N, I=[N/3,2N/3]⊂[sqrt(N),N] pour N≥9. Pour le canal semi, chaque r a un unique couple de facteurs premiers ordonnés p≤q (y compris les carrés). Fixer N^(1/3)<p≤sqrt(2N/3), Y=N/p ; la fenêtre du second facteur est [max(p,N/(3p)),2N/(3p)]⊂[sqrt(Y),Y] puisque p³>N. Vider les intervalles inversés. Pour d≤D, p est premier avec d ; multiplier par p permute les classes réduites. La somme des moyennes par p est exactement M_Q/φ(d), car les semipremiers sont comptés une fois. En sommant (★), utiliser Σ_{p≤sqrt(N)} p^{-1/2}≤2N^{1/4} et Σ_{p≤sqrt(N)}1/p≤1+log N (sommes sur tous les entiers, sans Mertens). Le terme +1 coûte O(sqrt N). Ainsi pour les deux canaux, uniformément :

    ε_d ≤ U + V/d,  U≪X^{3/4}L^{K/2+2}, V≪δ X L.

Le nouveau candidat finite_main_two_budget sépare exactement les deux budgets dans le lemme certifié finite_main_error_le. Notons w_d=|μ(d)/φ(d)| Σ_{b réduit}|c_d(N−b)|. La formule de Möbius implique Σ_{b mod d}|c_d(N−b)|≤dτ(d), d'où w_d≤e^6(1+log d)τ(d) par totient_ratio_log. Les comptages élémentaires des couples donnent Σ_{d≤D}τ(d)≤D(1+log D) et Σ_{d≤D}τ(d)/d≤(1+log D)^2. Ces derniers raccords sont encore papier. Donc :

    erreur modèle ≤ U Σw_d + V Σ(w_d/d)
                 ≪ D U (1+log D)^2 + V(1+log D)^3
                 ≪ X L^{K/2+4−B}+X L^{4−K}=o(X/L^A).

Avec K>A+5 et B>A+K/2+6, les deux économies sont suffisantes. Il n'y a pas de dépendance circulaire entre K et B : K est choisi d'abord. Le reste des puissances premières et la queue de Rankin de la série singulière de C1 sont également o(X/L^A), sous les estimations papier précédentes. La formalisation de la queue, du produit eulérien et des conversions asymptotiques reste à faire.

## 6. Périmètre exact du module livré

HorizonProgressionSmooth.lean : six théorèmes candidats. Aucun ne prétend prouver (★) sous GRH. Il contient le contrôle fini d'une classe dans un intervalle, le changement de poids sur une bande, le contrôle de la moyenne centrée, le transfert Schwartz à enveloppe variable, le passage de caractère primitif non principal au module d et la séparation exacte des deux budgets. Les étapes suivantes sont : construction et majorants uniformes de ψδ, orthogonalité pondérée, passage Abel à 1/log, décomposition ordonnée des semipremiers, normes des lignes de Ramanujan et sommes de τ, queue singulière. Le théorème final ne pourra être annoncé sous PrimitiveGRH et PracharReducedPrefix seules qu'après la formalisation de ces raccords ; aucune hypothèse analytique supplémentaire n'est silencieusement déclarée. 
