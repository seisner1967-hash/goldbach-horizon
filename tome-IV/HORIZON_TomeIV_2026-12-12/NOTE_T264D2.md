> **Mise à jour du 11/12/2026 (contre-audit).** Compilé : 27/27 déclarations dans les axiomes standards, leanchecker 0 sur les deux modules, build 18 432 tâches, Python 31 900 contrôles exacts à sortie identique. Trois corrections de preuve (omega et division non littérale, `mem_empty` → `notMem_empty`, `let` non déplié avant `exact_mod_cast`), aucun énoncé modifié. Total certifié : 447. Avertissement quantitatif : avec J = 8, la condition de gel E·M ≤ (λ/4)² n'est satisfaite que pour log X ≳ 2,7·10⁴, à cause du facteur e⁶ de globalBudget ; J = 10 la ramène à log X ≳ 30 (exposant 81). Les obligations de la section 5 restent ouvertes.

# HORIZON T264-D2 — gel des populations et énergie des fenêtres

Statut : CANDIDAT, NON COMPILÉ. Base : T264-D1 compilé, 420 déclarations selon son audit, hors déclarations d'audit. Les fichiers historiques sont conservés sauf l'extension des racines de lakefile.toml. Les nouveaux modules ne contiennent pas d'axiomes ajoutés ni de preuves admises. Cela ne garantit pas leur élaboration.

## 1. Variation des supports

Soient X ≤ N0 ≤ N ≤ 2X, H=N−N0, R≥1 avec R³≤N0. La fenêtre centrale est Icc ((N+2)/3) (2*N/3). Les points qui entrent ou sortent de cette fenêtre appartiennent aux deux intervalles fermés joignant leurs extrémités ; leur cardinal total est ≤2(H+1). Pour le canal premier cela suffit.

Pour le canal semi, si un point appartient encore aux deux fenêtres mais change d'éligibilité, il perd nécessairement l'éligibilité : roughSemi est décroissante en N. Pour un témoin p≤q premiers, p*q=r, N0<p³, on a p³≤N (sinon q³>N aussi). Donc p≥R. Pour p≤p' parmi les facteurs franchissant le seuil, (p'−p)R²≤p'³−p³≤H. Leur nombre est ≤floor(H/R²)+1. Comme p*q≤2X, q≤floor(2X/R). Les produits perdus sont contenus dans l'image du rectangle correspondant. Le cardinal de cette image est au plus celui du rectangle ; aucune hypothèse d'injectivité n'est nécessaire. Le rectangle inclut q=0 par commodité.

Ainsi M_P≤2(H+1), M_Q≤2(H+1)+(floor(H/R²)+1)(floor(2X/R)+1). Pour R=floor(X^(1/3)), R≍X^(1/3) lorsque X est grand ; M_Q=O(H+X^(2/3)). Ce dernier passage est sur papier, les énoncés Lean utilisent les entiers explicites. Les carrés sont inclus.

## 2. Gel quadratique

f=smoothedResidual D (scaledWeight X), K=range (2X+1). Le corollaire T264D1Audit.compact_residual_zero (namespace Horizon.EnergyAssembly.Audit) autorise la suppression des r>N dans le budget quadratique : tous donnent f(0)=0. Sur r≤N, reflected_residual_budget fournit E=globalBudget D (2X+1). corr_freeze_sq_le donne |F_N(N)-F_N0(N)|²≤E*card(changed c N0 N). Les deux fonctions indicatrices sont portées par K. Pas de norme ponctuelle supplémentaire.

Si |R(N)|≥λ, |R(N)-F_N(N)|≤λ/4 et E*M≤(λ/4)², alors |Re F_N0(N)|≥λ/2. Le second écart est numérique et non un nouvel antécédent analytique ; il doit être déchargé par les budgets explicites.

## 3. Recombinaison

Pour une partition par label n∈I, cell_i=S.filter(label n=i). Les couples internes aux cellules sont disjoints ; pour chaque somme n, Σ_i pairCount(cell_i,n)≤pairCount(S,n). Par positivité Σ_i E(cell_i)≤E(S), pour la même coupure P (ici 4X+1). Cauchy deux fois donne |S|^4≤|I|³ Σ_i |cell_i|⁴. Ce résultat évite la perte |I|⁴ d'un choix de la seule cellule la plus grande.

La sélection du signe réel conserve au moins la moitié de chaque cellule, et l'énergie est monotone par inclusion. Elle coûte un facteur 16 en quatrième puissance ; le seuil réduit λ/2 coûte encore 16 si on revient à λ. moving_window_energy réunit ces opérations en utilisant compact_frozen_energy_unordered, une borne M sur les masses gelées, et les deux budgets numériques explicites. PrimitiveGRH est son seul antécédent analytique. Les conditions numériques ne sont pas encore déchargées. Les cellules peuvent être vides ; le résultat ne requiert pas qu'une ancre appartienne à S.

Grille : H≥1, label(n)=(n−X)/H, anchor(i)=X+iH, I=range (X/H+1). Pour X≤n≤2X, anchor(label n)≤n et n−anchor(label n)<H. Pour i∈I, anchor i≤2X par div_mul_le_self. Le théorème grid_window établit la première partie. L'instanciation intégrale des budgets par cette grille et les conversions asymptotiques restent à coder.

## 4. Paramètres (sur papier)

L=log X, λ=X L^(−A), D=floor(X^(1/4)L^(−B)), H=floor(X L^(−J)) avec J>2A+1. E≪XL, donc E M_Q≪ X² L^(1−J)+X^(5/3)L=o(λ²), y compris le changement de seuil cubique. Les erreurs du terme principal sont o(λ) par les conversions de C2/C3. Nombre de fenêtres W≪L^J. Le résultat D1 pour population fixe est |S|⁴≪√X L^(4A+2B+1) E(S). Après gel, sélection du signe et recombinaison, |S|⁴≪√X L^(4A+2B+1+3J) E(S). Pour A=3, B=19, J=8, l'exposant est 75 et non 51. Ces exposants ne sont pas encore certifiés dans Lean. Une perte polylogarithmique supplémentaire ne modifie pas à elle seule le régime β<1/5 de la stratégie BSG–Sanders, dont l'assemblage reste ouvert.

## 5. Obligations restantes

D3 : spécialiser reflected_energy_of_prachar au poids compact, et mettre en commun ses budgets de gel avec les blocs de progression. T265 : conversions asymptotiques, BSG–Sanders et contradictions quantitatives, décharge de PracharReducedPrefix. Ne pas présenter l'objectif final comme démontré ni sous GRH seule avant cette décharge.
