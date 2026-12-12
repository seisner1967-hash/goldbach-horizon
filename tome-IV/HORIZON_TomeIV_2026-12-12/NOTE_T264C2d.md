> **Mise à jour du 11/12/2026 (contre-audit)** : HorizonUniformDerivatives compile avec Lean 4.36.0 et Mathlib fc4f59e5 après trois corrections (`CORRECTIONS_T264C2d.patch`) : identifiant `hg∞` invalide renommé, annotation de type `((iteratedDeriv k f u : ℝ) : ℂ)` dans l'énoncé de `ofReal_iteratedDeriv` (qui ne typait pas ; sens inchangé), preuve explicite de `↑k < ∞`. `lake build`, `leanchecker` et `#print axioms` passent (12 déclarations, axiomes standards uniquement). Total certifié : 335 déclarations (+ corollaire d'audit). `smooth_character_window_uniform` est certifié sous PrimitiveGRH seule, sans hypothèse de budget : perte δ⁻¹, constantes quantifiées avant q, Y et la fenêtre. Journal : `COMPILATION_T264C2d.txt`.

# HORIZON — T264-C2d : budget uniforme de la fenêtre

Statut : démonstration papier et 12 déclarations Lean candidates, non compilées localement. Base : T264-C2c compilé, 323 déclarations + corollaire d'audit selon le journal fourni. Aucun énoncé historique modifié. Mathlib épinglée à fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

## A. Preuve uniforme

Soit s = Real.smoothTransition. Pour 1 ≤ j ≤ 3, s^(j) est continue, et nulle sur les ouverts (-∞,0) et (1,∞), par égalité locale avec une constante. Sur [0,1], elle est bornée par compacité. Pour j = 0, 0 ≤ s ≤ 1. On choisit C ≥ 1 uniformément pour les quatre ordres. Aucune constante n'est choisie après a,b,δ.

Soient 0 ≤ a ≤ b ≤ 1, 0 < δ ≤ 1, R = 1/δ ≥ 1. La fenêtre G = s((u-a+δ)/δ)s((b+δ-u)/δ) a pour facteurs f et h. Par la chaîne affine, |f^(j)|, |h^(j)| ≤ C R^j. Leibniz fournit |G^(j)| ≤ 2^j C² R^j ≤ 8 C² R^j pour j ≤ 3. En multipliant par exp(u), et en utilisant exp(u) ≤ exp(2) sur u ≤ 2, on obtient |g^(j)(u)| ≤ Q δ^(-j), Q = 64 exp(2) C². Le code choisit la constante 8 à chaque application de Leibniz pour uniformiser les ordres 0 à 3. Le passage de ℝ à ℂ commute avec les dérivées de la fonction réelle lisse et préserve la norme.

Sur le plateau ouvert (a,b), g^(j)=exp(u). Hors [a-δ,b+δ], g^(j)=0. Les deux bandes fermées [a-δ,a], [b,b+δ] couvrent les extrémités, y compris si a=b. Les intersections éventuelles aux points frontières ne posent aucun problème : la majoration est additive et les contributions sont non négatives. Avec P=exp(2), l'inégalité ponctuelle est :

    |g^(j)| ≤ P 1_[a,b] + Q δ^(-j) (1_[a-δ,a]+1_[b,b+δ]).

Intégration par derivative_band_l1 (certifié) :

    J_j = ∫ |g^(j)| ≤ (b-a)P + 2δ Q/δ^j.

Ainsi J_0,J_1 ≤ P+2Q et J_3 ≤ (P+2Q)δ^(-2). Comme (2π)^(-j) ≤ 1, le budget M_j = J_0 + (2π)^(-j)J_j vérifie M_1 ≤ U, M_3 ≤ U R² avec U=2(P+2Q)>0.

## B. Conséquence conditionnelle

Application directe de smooth_character_window_mixed (certifié dans C2c). Sous PrimitiveGRH, il existe C_analytic,U>0 tels que pour tout q≥1, χ non principal, Y≥1 et fenêtre admissible :

    |Σ χ(n)Λ(n)G(n/Y)| ≤ 16 [badMass(q,Y)+C_analytic√Y(log(q(2+Y))+2)] U δ^(-1) ∫ decayKernel.

Le noyau est intégrable et son intégrale vaut 2 sur papier. La constante U ne dépend d'aucun paramètre de la fenêtre ni de q,Y. Les hypothèses de budget explicites du théorème historique sont déchargées par uniform_window_budgets. Le nouvel énoncé est smooth_character_window_uniform, candidat. GRH reste un antécédent, non un axiome déclaré.

## C. Suite du programme

Retour à la fenêtre nette : centrer par la moyenne des classes réduites, contrôler les deux bandes par O(δY/d+1) entiers par classe, puis retirer les puissances propres et appliquer Abel à 1/log n sur [√Y,Y]. Agrégation des semipremiers par plus petit facteur p avec p³>N. Sur papier on conserve ε_d ≪ X^(3/4)L^(K+2)+δXL/d, puis erreur ≪ X L^(K+4−B)+X L^(4−K), avec δ=L^(-K). Pour A=3,K=9,B=19, les deux termes sont XL^(-6) et XL^(-5). Ce choix n'est pas encore un théorème Lean sur les populations nettes. La chaîne finale conserve PrimitiveGRH et PracharReducedPrefix tant que Prachar n'est pas déchargé.

## D. Références d'API vérifiées dans la révision épinglée

- Mathlib/Analysis/Calculus/IteratedDeriv/Defs.lean : ContDiff.continuous_iteratedDeriv, ContDiff.differentiable_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ.
- Mathlib/Analysis/Calculus/IteratedDeriv/Lemmas.lean : iteratedDeriv_comp_const_mul, iteratedDeriv_comp_add_const, Set.EqOn.iteratedDeriv_of_isOpen.
- Mathlib/Analysis/Calculus/ContDiff/Bounds.lean : norm_iteratedFDeriv_mul_le.
- Mathlib/Analysis/Normed/Group/Bounded.lean : IsCompact.exists_bound_of_continuousOn (to_additive).
- Mathlib/Analysis/Complex/RealDeriv.lean : HasDerivAt.ofReal_comp.
- Mathlib/Analysis/SpecialFunctions/ExpDeriv.lean : Real.iter_deriv_exp.

## E. Contrôles et limites

Le test Python emploie des fractions exactes et un substitut polynomial C^3 (smoothstep d'ordre 7), pas la fonction C∞ de Mathlib. Il contrôle les signes des pentes, les coefficients de Leibniz, les bandes, les cas de plateau ou de support vide au point testé, et les budgets algébriques, non la preuve analytique. Aucun compilateur Lean/Lake n'est disponible dans le conteneur. Le compte des 12 théorèmes est un compte de candidats, pas de théorèmes certifiés. Les éventuelles corrections de tactiques sont à consigner par le prochain audit.
