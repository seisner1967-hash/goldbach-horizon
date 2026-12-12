> **Mise à jour du 11/12/2026 (contre-audit).** Compilé sans aucune correction : 16/16 déclarations dans les axiomes standards, leanchecker 0 sur les deux modules, build 18 450 tâches, Python 44 298 contrôles exacts à sortie identique. Total certifié : 488. `(n:ℕ) • A` est bien la somme itérée (`Finset.nsmul`), pas la dilatation. BSGPolynomial et SandersDirection sont des conséquences correctes des théorèmes publiés (vérifié sur papier) ; leur dérivation formelle depuis des énoncés proches des publications reste à faire.

# HORIZON — T265-B1 — interfaces structurelles et raccord fini

**Statut : candidat non compilé ici.** Base : T265-B0 compilé, 472 déclarations selon COMPILATION_T265B0.txt (hors audits). Aucun changement aux modules historiques. Les constantes structurelles ci-dessous sont explicitement quantifiées dans des propositions, non déclarées comme axiomes. Les tests Python ne vérifient ni Lean ni les théorèmes structurels.

## 1. Deux dépendances publiées

`BSGPolynomial` est la forme à petit ensemble de sommes du théorème de Balog–Szemerédi–Gowers. Pour K entier >= 2 et une population non vide S telle que |S|^3 <= K E(S), il existe A contenu dans l'image entière de S, avec |S| <= K^b |A| et |A+A| <= K^b |A|, où b>=1 est absolu. La borne de support garantit que l'énergie historique est ordinaire. Les constantes multiplicatives peuvent être absorbées dans l'exposant b parce que K>=2. La version usuelle en différences implique la version en sommes par Plünnecke–Ruzsa (m=2,n=0, base -A, ensemble A); cette dérivation de BSG n'est pas formalisée dans ce lot. Référence : Balog–Szemerédi–Gowers, par exemple Tao–Vu, Additive Combinatorics, §2.5; voir aussi https://arxiv.org/abs/2308.10245 (une version quantitative en différences).

`SandersDirection` est une conséquence directionnelle explicite du théorème 11.3 de T. Sanders, On the Bogolyubov–Ruzsa lemma, Analysis & PDE 5 (2012), 627–655, p. 649, https://msp.org/apde/2012/5-3/apde-v5-n3-p05-p.pdf. Pour |A+A|<=K|A|, l=log(2K), K>=2, le théorème fournit une GAP propre symétrique contenue dans 2A−2A, de rang O(l^4), de cardinal >= |A| exp(-O(l^4 log(2l))). Si M est la plus grande longueur positive (de 0 au bord inclus) des directions, chaque longueur totale est <=2M; ainsi log |A| <= C*l^4*(log M + log(2l)), en ajustant C. Le cas d'une GAP triviale est couvert par M=1, q=1 puisque 0 appartient à 2A−2A. Dans Z, une direction non triviale a un pas non nul; par symétrie on le prend positif. L'extraction à partir du théorème publié est ici argumentée sur papier, pas kernel-checkée; l'interface n'encode que cette conséquence suffisante, pas le théorème général de Sanders.

Les deux propositions sont des dépendances externes de formalisation. Elles sont à distinguer de PrimitiveGRH, conjecturale, et de PracharReducedPrefix, estimation non encore déchargée. On ne prétend pas que Prachar soit une conjecture indépendante de GRH.

## 2. Plünnecke–Ruzsa et translations

Le fichier Mathlib épinglé est `Mathlib/Combinatorics/Additive/PluenneckeRuzsa.lean`, commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (source publique : https://raw.githubusercontent.com/leanprover-community/mathlib4/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Additive/PluenneckeRuzsa.lean). Le lemme additif généré par `to_additive` de `pluennecke_ruzsa_inequality_pow_div_pow_mul` est `Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add`, avec rapport dans ℚ≥0. On l'applique à A,A,3,2 et convertit vers ℕ : |3A−2A|<=K^5|A|. Toutes les opérations sur Finset sont pointwise, n•A signifie une somme de n copies, pas la dilatation des éléments.

Si Q⊆2A−2A, a−(u−v)=(a+v)−u appartient à 3A−2A. Le double comptage certifié B0 donne |Q|<=K^5 * nombre de hits après translation. On raccourcit la direction avant de translater. `indexed_hits` établit le passage aux indices naturels, puis `reanchor_in_set` fournit a∈S et B⊆range h avec tous les a+qj∈S et h<=K^5|B|. Aucun ordre sur les autres termes de la progression nominale n'est requis.

## 3. Diamètre et longueur : deux contraintes distinctes

Comme A⊆[X,2X], 2A−2A⊆[-2X,2X]. Notre direction commence à zéro, donc q(M−1)<=2X (au lieu de 4X pour un segment quelconque). Si 1<=h<=M et 2X h<=V(M−1), alors qh<=V. La sélection après raccourcissement conserve la densité K^{-5}.

`LocalCap S V Hmax L` demande |B|<=L sqrt(h) uniquement pour h<=Hmax et qh<=V. La restriction indépendante Hmax est importante : le diamètre seul ne suffit pas à contrôler R delta pour R≈sqrt(h) et D≈X^{1/4}L^{-B}. Un choix asymptotique possible est Hmax=floor(X^{1/4}), avec R≈sqrt(h) et la borne de croissance des diviseurs (à certifier dans T265-A). La longueur sous-polynomiale choisie dans la contradiction satisfait cette restriction pour X assez grand. V<=min(H0,floor(X/200)).

`localCap_of_prachar` spécialise le résultat certifié `moving_progression_bad_count` et utilise la monotonie du budget de gel. Il conserve explicitement les conditions numériques : terme principal, budget de gel, existence d'un R et d'un delta admissibles, et budget scalaire de réflexion. Ces conditions ne sont pas annoncées comme déjà prouvées uniformément. `direction_local_obstruction` en déduit sqrt(h)<=K^5 L, donc h<=K^10 L^2. Ce dernier carré est expliqué sur papier et testé, pas une nouvelle déclaration autonome.

## 4. Raccord énergétique et suite

`energy_to_BSG_input` convertit |S|^4<=G E(S) et G<=K|S| en |S|^3<=K E(S) pour S non vide. `structural_direction` combine les deux interfaces publiées, avec le vrai paramètre de doublement K^b après BSG (ne pas confondre K initial et K^b). Sous l'hypothèse de contradiction |S|>sqrt(X) exp(-L^beta), le choix K=ceil(G/|S|)+2 donne log K=O(L^beta+log L), avec G=O(sqrt(X)L^{4A+2B+1+3J}). Sanders implique log M >= c L^{1−4beta} pour X suffisamment grand (les pertes log^4 K log log K sont o(L)). On retient h=floor(exp(c/2 L^{1−4beta})); les contraintes h<=Hmax et 2Xh<=V(M−1) tiennent asymptotiquement pour beta>0. La borne locale impose log h<=10 b log K + O(log L). La contradiction est possible pour 0<beta<1/5. Tous ces choix et limites restent à formaliser. Aucun résultat final sur Goldbach n'est revendiqué ici.
