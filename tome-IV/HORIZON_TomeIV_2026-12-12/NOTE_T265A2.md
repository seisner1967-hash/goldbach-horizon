> **Mise à jour du 11/12/2026 (contre-audit).** Compilé : 12/12 déclarations dans les axiomes standards (aucun `sorryAx`), leanchecker 0, build 18 460 tâches, Python 13 949 contrôles exacts à sortie identique. Deux corrections de preuve (buts annexes de `gcongr` que `positivity` ne ferme pas sans hypothèses ; cast ℕ/ℝ après `norm_num`), aucun énoncé modifié. Total certifié : 510. Le critère de queue de T265-A1 est désormais établi pour X assez grand (`eventually_fourth_cutoff`), et non plus supposé.

# T265-A2 — Conversions globales et coupure au quart

Statut : candidat non compilé. Base T265-A1 compilée (498 déclarations selon le contre-audit, hors audit). Aucun changement de source historique sauf extension de lakefile.toml. Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

## Normalisation
L = 1 + log(6X), Z = X^(1/4). Tous les exposants A,B,J sont naturels. Le seuil historique à exposant réel doit encore être raccordé par majoration de A par un entier et comparaison des logarithmes. M = 36 chebConst + 8 log 4 + 2, G = 6 chebConst + 8 exp 6. Si X >= 2, N dans [X,2X], L >= 1, L <= 2 log X, L² <= X, alors mass c N <= M X/L. En effet log N >= L/2 et log sqrt N >= L/4; sqrt N <= 2X/L. Pour le canal semi, 9 chebConst N/log N <= 36 chebConst X/L. Les conditions logarithmiques sont éventuelles via T265A1Audit. `eventually_mass` les assemble.

## Spectre et énergie quadratique
Si 1 <= D et D^4 <= X, 1+log D <= L, log(2X+1) <= L et 2X+1+D^4 <= 4X. Donc globalBudget <= G X L. Si D <= Z <= 2 D L^B, alors sqrt X=Z², X^(3/4)=Z³, X/D <= 2 Z³ L^B. Tous les autres termes de spectralBudget sont dominés par (C+7) Z³ L^(B+1). Le budget total est <= (C+7+2 exp 6)Z³ L^(B+1). Avec K du transfert compact, U=K(C+7+2 exp 6).

## Gel
Pour T>=1 et X<=8T³, le budget changeBudget X H T <= 19H+17T²+2. En effet H/T²+1 <= H/T²+1 (divisions réelles à droite) et floor(2X/T)+1 <= 17T². Si H L^J <= X, T² L^J <= X, alors changeBudget <= 38X/L^J. Le gel est garanti par J>=2A+2 et L>=16*38*G. Ce seuil volontairement grossier n'est pas une revendication d'effectivité; les autres conditions, dont le terme principal, doivent aussi être satisfaites. T=floor X^(1/3), H=floor(X/L^J) vérifient ces conditions éventuellement sur papier : X>=8 L^(3J) suffit à T>=L^J, et T³<=X, X<=8T³, donc T² L^J<=X. X>=2L^J suffit à H>=1 et X<=2HL^J. Il reste à formaliser cette combinaison éventuelle, ainsi que 200H<=X et Hmax^4<=X. La monotonie certifiée du budget de gel permet de prendre V=min(H,floor X/200).

## Énergie
Nombre de fenêtres <=3L^J si X<=2HL^J. Après application de grid_moving_energy, le calcul scalaire fournit |S|^4 <= 6912 G M² U² sqrt X L^(4A+2B+1+3J) E(S), puisque 16 (transfert de signe) * 27 (fenêtres) * 16 (seuil lambda/2) = 6912. `global_energy_numeric` ne réalise que le calcul numérique après le théorème fini : l'instanciation complète et les conditions du terme principal restent ouvertes.

## Queue et arrondis
Pour y>=2, floor y>=y/2, floor y<=y<floor y+1. Avec Z^4=X, D=floor(Z/L^B), on a Z< (D+1)L^B. D'où X^18 <= (D+1)^72 L^(72B). Le corollaire d'audit `eventually_logpow_le` avec C=C18^8,n=72B donne C18^8 L^(72B)<=X finalement. Cela implique tailCriterion. `eventually_fourth_cutoff` rassemble ce choix avec 1<=D, D^4<=X, 4D<=sqrt X et Z<=2DL^B. Le critère est asymptotique uniquement, pas un seuil de calcul exploitable.

## Dépendances et suite
Aucun nouvel antécédent analytique dans les douze lemmes scalaires. Le programme final garde PrimitiveGRH, PracharReducedPrefix, BSGPolynomial, SandersDirection (les deux derniers sont des conséquences publiées non formalisées). Prochains travaux : rendre éventuelles simultanément les échelles H,T,V,Hmax et les conditions de gel, convertir sharpAPBudget, badMass et les arrondis des fenêtres, assembler les budgets du terme principal; puis contradiction finale et interfaces proches des articles. Pas de preuve de Goldbach revendiquée.

## Tests
Tests exacts de régression avec fractions et entiers, y compris constantes de substitution. 13 949 assertions réussies. Ils ne testent pas la validité des tactiques ni les estimations analytiques. Lean/lake indisponibles ici. Les 12 déclarations sont candidates.
