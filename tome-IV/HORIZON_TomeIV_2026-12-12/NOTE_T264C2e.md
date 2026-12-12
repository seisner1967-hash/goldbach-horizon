> **Mise à jour du 11/12/2026 (contre-audit)** : les deux modules compilent avec Lean 4.36.0 et Mathlib fc4f59e5 après trois corrections internes aux preuves (`CORRECTIONS_T264C2e.patch`), sans changement d'énoncé. `lake build`, `leanchecker` sur les deux modules et `#print axioms` passent (17 déclarations, axiomes standards uniquement). Total certifié : 352 déclarations (+ corollaire d'audit). `sharp_prime_centered` est certifié avec PrimitiveGRH pour seul antécédent analytique : c'est la distribution des premiers non pondérés à coupure nette, en progressions, avec un budget fini explicite. Les simplifications asymptotiques (section 3) et l'agrégation semipremière (section 4) restent sur papier. Journal : `COMPILATION_T264C2e.txt`.

# HORIZON T264-C2e — fenêtres nettes et comptage des premiers

**Statut.** Base T264-C2d compilée selon le journal fourni : 335 déclarations et le corollaire d'audit. Les 17 théorèmes ajoutés ici sont des candidats, non compilés dans l'environnement de livraison. PrimitiveGRH est un antécédent explicite ; PracharReducedPrefix demeure distinct dans la branche locale. Aucun nouvel axiome déclaré. L'agrégation des semipremiers est prouvée ci-dessous sur papier et testée, pas encore raccordée au noyau.

## 1. Budget fini uniforme

Soient Y≥1, 0≤l≤u≤Y, 1≤H≤Y, d≥1, b<d avec gcd(b,d)=1. Poser δ=H/Y et S={0,…,2Y}. La fenêtre lisse certifiée G vaut 1 sur [l/Y,u/Y] et 0 hors de (l/Y−δ,u/Y+δ). La somme infinie contre χΛG se réduit donc exactement à S. La différence entre les poids nets et lissés est supportée sur

    E = [max(0,l−H),l] ∪ [u,u+H].

Pour chaque classe modulo d, la cardinalité d'une bande de longueur au plus H est ≤ H/d+2 : les quotients entiers des éléments d'une même classe sont injectifs, et leur plage est bornée par u/d+1−l/d (divisions entières). Le changement de poids dans une classe est donc au plus 2 log(2Y)(H/d+2). La moyenne réduite change au plus de la même quantité, car elle est exactement la moyenne des poids de ces classes. Le caractère principal disparaît par le théorème certifié `centered_weighted_class_le`.

Pour les constantes C,U du théorème `smooth_character_window_uniform`, définir

    BΛ(d,Y,H) = 16 [badMass(d,Y)+C sqrt(Y)(log(d(2+Y))+2)] U (Y/H) ∫ decayKernel
                + 4 log(2Y)(H/d+2).

`sharp_mangoldt_centered` propose exactement cette estimation du centrage net. Les constantes précèdent d,Y,l,u,H. L'intégrale du noyau est une constante indépendante de tous ces paramètres (elle vaut 2 sur papier).

## 2. Suppression des puissances propres et Abel

Pour n≤Y, le défaut Λ(n)−θ(n) est supporté dans `powerRectangle Y`, de cardinal ≤ floor(sqrt Y) floor(log₂Y), et son module est ≤ log Y. Ainsi le changement dans chaque classe est au plus

    P(Y)=log Y floor(sqrt Y) floor(log₂Y).

Après centrage, le budget Bθ=BΛ+2P est uniforme dans les extrémités. Pour l≥2, poser c(n)=1_{n mod d=b}−1_{gcd(n,d)=1}/φ(d), et z(k)=1_{l+k premier} c(l+k). Tous les préfixes ∑_{k<j} z(k) log(l+k) ont le même budget Bθ (le préfixe vide est nul). Abel monotone, appliqué à 1/log(l+k), donne

    |∑_{k<u+1−l} z(k)| ≤ Bθ/log l.

`sharp_prime_centered` propose ce résultat sur les poids indicateurs. Il n'y a aucune hypothèse de budget ni de distribution supplémentaire dans l'énoncé, seulement PrimitiveGRH. Le résultat porte sur la moyenne des premiers réduits, non sur Li(Y)/φ(d). L'inclusion des extrémités et d=1 sont explicites.

## 3. Choix entier de la transition (papier)

Fixer X grand, L=log X et δ₀=L^(−K), 0<δ₀≤1. A chaque échelle entière Y, prendre H=ceil(δ₀Y). Alors 1≤H≤Y, H/Y≥δ₀ et H≤δ₀Y+1. Il n'y a pas de perte si Y est petit : l'inverse de H/Y est ≤ δ₀⁻¹. En pratique Y est compris entre une constante fois sqrt(X) et 2X, d≤D≤X^(1/4), et l≥sqrt(Y) pour les intervalles utilisés, pour X assez grand.

`badMass_bound` donne badMass(d,Y)≤(log d/log 2)(log Y+1). En majorant tous les logarithmes par O(L), avec l≥sqrt Y, le théorème précédent donne (en gardant une marge de logarithmes)

    E(I;d,b) ≪ sqrt(Y) L^(K+2) + δ₀ Y/d + 1.

On utilise ici le quotient par log l : le facteur log(2Y) du bord est absorbé par log l. Le +1 couvre aussi l'arrondi de H. Cette simplification asymptotique n'est pas formalisée dans cette livraison.

## 4. Agrégation semipremière (preuve papier)

Pour N∈[X,2X], poser L_N=ceil(N/3), U_N=floor(2N/3). Les couples de premiers p,q, p≤q, p³>N, L_N≤pq≤U_N sont exactement

    p≤floor(sqrt U_N), p premier, p³>N,
    q premier dans [max(p,ceil(L_N/p)),floor(U_N/p)].

Les intervalles vides contribuent zéro. Chaque produit est unique par unicité de la factorisation première (y compris p=q) ; q³>N découle de q≥p. Avec Y_p=floor(N/p), le second facteur est ≤Y_p et ≥p>sqrt(Y_p). Si d≤D≤X^(1/4) et X suffisamment grand, p,q>d, donc tous les produits et facteurs sont réduits modulo d. La multiplication par p est une permutation des classes réduites. Pour chaque b réduit, la discrepancy du canal Q est exactement la somme des discrepancies des lignes aux classes b p⁻¹ mod d. Ainsi

    ε_d(Q) ≪ L^(K+2) sqrt N ∑_{p≤sqrt N} p^(−1/2)
              + δ₀ N/d ∑_{p≤sqrt N} 1/p + sqrt N
           ≪ X^(3/4)L^(K+2) + δ₀ XL/d.

Les sommes sont majorées par celles sur tous les entiers ; aucune utilisation de Mertens. Pour le canal P, prendre Y=N, [L_N,U_N], et utiliser le même budget majorant. Pour X grand, L_N≥sqrt N et L_N>D. Le cas des petits X relève des seuils asymptotiques.

## 5. Terme principal rationnel (papier)

Le budget précédent s'insère dans `finite_main_two_budget`. La borne élémentaire sur la ligne de Ramanujan est d τ(d), et d/φ(d)≤e⁶(1+log d). Les sommes correspondantes des poids sont O(D(1+log D)^2) et O((1+log D)^3) avec le facteur 1/d. Donc pour D=floor(X^(1/4)L^(−B)) (D≥1 asymptotiquement),

    erreur ≪ X L^(K+4−B) + X L^(4−K).

A=3,K=9,B=19 donnent XL^(−6)+XL^(−5)=o(XL^(−3)). Cette conclusion exige le raccord formel des lignes à `population .semi` et des poids de Ramanujan ; ni ces conversions ni la queue de série singulière C3 ne sont formalisées ici.

## 6. Registre

`HorizonSharpWindow.lean` (9 théorèmes) : comptage de classes, perturbation pondérée, regroupement des classes, bornes de bord, somme finie, distribution nette Λ.
`HorizonSharpPrime.lean` (8 théorèmes) : défaut, distribution θ, linéarisation du centrage, Abel logarithmique, réindexations, distribution nette des premiers.

Les tests Python sont des contrôles rationnels exacts. La fenêtre par morceaux linéaire et les poids monotones rationnels sont des substituts utilisés uniquement pour contrôler les identités finies, pas des preuves des estimations analytiques ni des propriétés de la fonction C∞. Le test des lignes semipremières porte sur des N finis et n'est pas un théorème Lean.

Suite : C2f (populations historiques, permutations réduites, agrégation et budgets de lignes), C3 (série singulière), D (Parseval/interpolation), T265. Conserver explicitement PrimitiveGRH et PracharReducedPrefix jusqu'à la décharge de ce dernier. 
