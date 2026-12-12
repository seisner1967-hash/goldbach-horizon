> **Mise à jour du 11/12/2026 (contre-audit)** : HorizonMixedDecay compile tel quel ; HorizonTransitionBudget après deux corrections internes aux preuves (forme ponctuelle de l'intégrabilité, sens de `inv_pow`), sans changement d'énoncé (`CORRECTIONS_T264C2c.patch`). `lake build`, `leanchecker` sur les deux modules et `#print axioms` passent (14 déclarations, axiomes standards uniquement). Total certifié : 323 déclarations (+ corollaire d'audit). `smooth_character_window_mixed` est certifié sous PrimitiveGRH seule, avec les deux budgets M₁ ≤ U et M₃ ≤ UR² en hypothèses explicites. B = 19 reste conditionné à la borne ponctuelle uniforme de Leibniz (C2d). Journal : `COMPILATION_T264C2c.txt`.

# HORIZON — T264-C2c (enveloppe mixte et budget de transition)

## Statut
Base : Horizon_T264C2b_compile, 309 déclarations selon le journal d'audit. Les deux nouveaux modules sont des **candidats non compilés**. Aucun nouvel axiome déclaré. Les estimations uniformes ponctuelles de Leibniz, l'agrégation des canaux et le retour à la coupure nette ne sont pas encore formalisés. Les antécédents analytiques finaux demeurent PrimitiveGRH et PracharReducedPrefix ; la seconde n'est pas encore déchargée.

## A. Transfert mixte, sans racines carrées ni tri
Soit ψ l'inverse de Fourier d'un multiplicateur g lisse à support compact. Posons M_k = ||g||_1 + (2π)^(-k)||g^(k)||_1. Le même ψ satisfait (1+|t|^k)|ψ(t)|≤M_k pour chaque k, par Real.one_add_pow_mul_norm_fourier_le. Supposons M_1≤U et M_3≤UR², R≥1, U≥0. Pour x=|t| et v=|ψ(t)|, si x≤R, (1+x/R)²(1+x)v≤4U. Si x≥R, (R+x)²≤4(1+x)², et (1+x)³≤4(1+x³), donc (R+x)²(1+x)v≤16UR². Ainsi (1+x)v≤16U(1+x/R)^(-2). Le noyau dilaté est intégrable et son intégrale est R fois celle du noyau de C2b (qui vaut 2 sur papier). Pour toute enveloppe de twist A(1+|t|), la somme pondérée est donc ≤32 A U R. Le module conserve l'intégrale fixe explicite et évite le cas U=0 dans une division.

## B. Budget fin sur papier
s=Real.smoothTransition est fixe, lisse et constante hors [0,1]. Pour j=1,2,3 ses dérivées sont bornées sur R : elles sont nulles sur les deux ouverts extérieurs et continues sur [0,1]. Pour a≤b dans [0,1] et 0<δ≤1, G(u)=s((u-a+δ)/δ)s((b+δ-u)/δ), g(u)=exp(u)G(u). Sur (a,b), g^(j)=exp(u), et hors [a-δ,b+δ] toutes les dérivées sont nulles. Sur les bandes fermées [a-δ,a] et [b,b+δ], u≤2. Par la chaîne affine, chaque dérivée d'ordre l du facteur de transition a norme ≤C_l δ^(-l). Leibniz (trois facteurs) donne |g^(j)(u)|≤C'_j δ^(-j) puisque δ≤1, les constantes étant uniformes en a,b,δ. Les bandes ont longueur δ chacune ; les points limites et le cas a=b ne posent aucun problème (surcomptage positif). Donc ||g^(j)||_1≤ e+2C'_j δ^(1-j), et ||g||_1≤3e². On en déduit M_1≤C et δ²M_3≤C avec une constante commune indépendante des paramètres. Prendre U=C, R=δ^(-1), donne O(δ^(-1)) au transfert.

**Frontière Lean :** HorizonTransitionBudget propose la localisation des dérivées de la fenêtre, le support du multiplicateur, l'intégrale des indicatrices et la majoration générique (b-a)P+2δQ. Le passage de la chaîne affine et de Leibniz à la majoration ponctuelle uniforme de g^(j) reste à formaliser. Le théorème smooth_character_window_mixed consomme M_1≤U et M_3≤UR² explicitement. Il ne prouve pas à lui seul la distribution nette.

## C. Paramètres révisés (papier)
L=1+log X (ou log X asymptotiquement), δ=L^(-K), D=floor(X^(1/4)L^(-B)), A>0 fixé. Reprendre C2a en remplaçant δ^(-3) par δ^(-1) dans le budget de caractère de C2b : ε_d ≪ X^(3/4)L^(K+2)+δ XL/d, après centrage, défaut des puissances et Abel. Le coût de bord doit rester par classe modulo d. En appliquant les sommes pondérées de C2a, l'erreur du modèle est O(X L^(K+4-B)+X L^(4-K)). Choisir K>A+5 et B>A+K+6, par exemple K=A+6, B=A+K+7 pour A entier. Pour A=3, K=9, B=19, les termes sont XL^(-6) et XL^(-5), tous deux o(XL^(-3)). La coupure au quart reste inchangée. Les conversions asymptotiques ne sont pas des théorèmes Lean de cette livraison.

## D. Conséquence quantitative pour T264-D (papier, canal figé)
Si ||f̂||∞ ≪ X^(3/4)L^(B+1), ||f||²₂≪ XL et ||h||²₂≪ X/L, Parseval et Cauchy–Schwarz donnent ||f̂ ĥ||₁≪X, ||f̂ ĥ||²₂≪X^(5/2)L^(2B+1). L'interpolation donne ||f̂ ĥ||_(4/3)^4≪X^(9/2)L^(2B+1). Pour un ensemble S de corrélations de même signe ≥X/L^A, Hölder donne |S|⁴≪√X L^(4A+2B+1) E(S). Cela suppose le gel du canal et la mise en place de la transformée finie ; ces raccords ne sont pas encore certifiés. Pour A=3, B=19, l'exposant est 51 au lieu de 87 avec B=37.

## E. Obligations restantes
1. Uniformiser les dérivées par chaîne affine et Leibniz (pas de nouvelle hypothèse analytique).
2. Spécialiser le transfert mixte aux caractères, puis aux classes, fenêtres nettes, primes non pondérées et semipremiers ; vérifier toutes les bornes et les facteurs de bord.
3. C3 : pont entre truncatedSingular (complexe Horizon) et le produit multiplicatif amont, puis produit complet.
4. D : Parseval fini, interpolation et énergie additive ; T265 : gel des supports, BSG–Sanders, asymptotiques et décharge éventuelle de Prachar.

## Provenance et contrôle
La source amont et les modules compilés restent intacts ; seul lakefile.toml ajoute trois racines. Tests rationnels exacts, non substitutifs au noyau. La documentation publique de Mathlib confirme les interfaces intégrales de dilatation et la règle de Leibniz ; les preuves restent à compiler à la révision épinglée.
