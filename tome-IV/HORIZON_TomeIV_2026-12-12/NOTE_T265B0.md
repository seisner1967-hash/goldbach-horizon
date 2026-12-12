> **Mise à jour du 11/12/2026 (contre-audit).** Compilé : 15/15 déclarations dans les axiomes standards, leanchecker 0 sur les deux modules, build 18 444 tâches, Python 71 034 contrôles exacts à sortie identique. Huit corrections, dont une **modification du texte d'un énoncé** dans `dense_proper_direction` : `fun j : ℕ =>` au lieu de `fun j =>`. Sans elle, l'annotation `(j:ℤ)` faisait élaborer `range H` comme une partie de ℤ. Total certifié : 472. La référence à Sanders (théorème 11.3, p. 649, rang O(log⁴ 2K) sans torsion) est confirmée. Plünnecke–Ruzsa est disponible dans le Mathlib épinglé ; BSG et Sanders ne le sont pas.

# HORIZON — T265-B0 : extraction dense et diamètre

Statut : 15 théorèmes candidats, non compilés dans cet environnement. Base : T264-D3 compilé (457 déclarations d'après le journal, hors corollaires d'audit). Le programme final n'est pas encore démontré. PrimitiveGRH et PracharReducedPrefix restent des hypothèses analytiques distinctes. Les résultats structurels de combinatoire additive ne sont pas encore importés ni formalisés ici.

## 1. Découpage équilibré

Pour H ≥ h ≥ 1, écrire H = mh+r avec 0 ≤ r < h. Le label min(n/h,m−1) partitionne range H. Les m−1 premières cellules ont h éléments, la dernière h+r. Pour S ⊆ range H, les sommes de cardinaux des cellules de S et de range H valent respectivement |S| et H. Par moyenne pondérée, une cellule C vérifie |S∩C|H ≥ |S||C|. Sa longueur est dans [h,2h). Le cas H=h et le cas r=0 sont inclus. Un dernier bloc non fusionné pourrait être un singleton et ruiner la garantie de longueur. Pour une progression de pas q, la condition suffisante uniforme est 2qh ≤ cap, où cap = min(H0,⌊X/200⌋). Le théorème est formulé en indices, donc sans ambiguïté de soustraction ou de densité.

## 2. Tranchage

Une paramétrisation propre d'une progression généralisée, lorsqu'une coordonnée de longueur H est isolée, est une injection (i,j) ↦ base(i)+qj sur I × range H. Pour A quelconque, les couples dont l'image appartient à A forment S. La somme des effectifs des fibres vaut |S| ; une fibre contient au moins |S|/|I| éléments. L'injectivité identifie |S| à |A∩P|. Les énoncés dense_slice et dense_proper_direction utilisent directement cette forme rectangulaire. La construction de I à partir d'une GAP arbitraire reste à formaliser.

## 3. Translation : route recommandée pour Sanders

Pour A,Q ⊂ ℤ finis, T ⊇ A−Q, compter les couples (a,b) par t=a−b :
Σ_{t∈T} #{b∈Q:t+b∈A} = |A||Q|.
Si T≠∅, un t donne |A∩(t+Q)| ≥ |A||Q|/|T|. Le budget T est explicite et ne suppose aucun théorème structurel. Choisir la direction courte Q avant de translater est préférable au tranchage après translation. Si Q ⊆ 2A−2A, T=3A−2A est admissible, et la forme classique de Plünnecke–Ruzsa donne |T| ≤ K^5|A| sous |A+A|≤K|A| (résultat externe à importer/formaliser). La densité obtenue est ≥ K^(-5).

## 4. Diamètre et ancrage

Si A ⊆ [X,2X], alors 2A−2A ⊆ [−2X,2X]. Une direction de longueur M≥2 et pas positif q a q(M−1)≤4X. Le lemme direction_span donne qh≤cap à partir de h·diam≤cap·(M−1). Pour cap≥1, choisir h=min(M,⌊cap(M−1)/(4X)⌋) (h positif seulement si la direction est assez longue). Avec cap=min(H0,⌊X/200⌋), cette condition suffit pour les deux contraintes géométriques de D3. Pour le raccourcissement par translation, pas besoin du facteur 2 du découpage équilibré. Le signe d'une direction entière peut être inversé avant de choisir Q.

La translation trouvée peut commencer avant X. Soit B l'ensemble des indices touchant les exceptions et k0=min B. Ancrer au premier hit a=t+qk0, et réindexer B par k↦k−k0. reanchor_in_set préserve exactement le cardinal, conserve les indices dans range h, et donne a∈S et a+qj∈S. D3 exige a≤2X et a+qj≤2X seulement pour j∈B, non pour toute la progression nominale. Aucun hit n'est perdu. Le raccord explicite du filtre des indices d'une progression à hitIndices (via injectivité q>0) et l'appel complet à moving_progression_bad_count restent à assembler.

## 5. Conséquence sur papier, conditionnelle aux entrées analytiques et structurelles

Supposons que S soit un canal exceptionnel trop grand, |S| ≳ √X exp(−L^β), L=log X. L'énergie de D2-D3 fournit E(S)≥|S|^3/K0 avec K0≪ exp(L^β)L^C. Le BSG polynomial fournit A⊆S, |A|≥K0^(−O(1))|S| et |A+A|≤K|A|, log(2K)=O(L^β+log L).

Référence exacte : T. Sanders, *On the Bogolyubov–Ruzsa lemma*, Analysis & PDE 5 (2012), 627–655, DOI 10.2140/apde.2012.5.627, théorème 11.3, p. 649 (cas sans torsion). https://msp.org/apde/2012/5-3/apde-v5-n3-p05-p.pdf

Dans ℤ, appliquer ce théorème avec les deux ensembles égaux à A. Il donne une GAP propre P⊆2A−2A, rang d=O(log^4(2K)), |P|≥exp(−O(log^4(2K)log(2log(2K))))|A|. Ce n'est pas le théorème générique 1.1 de rang logarithmique d'ordre 6. Pour β<1/5, log|P|≳L ; la direction la plus longue satisfait log M≳L^(1−4β). La properness et la torsion-freeness sont nécessaires. Le rang zéro est exclu dès que |P|>1. Choisir h=floor(exp(c L^(1−4β)/2)) pour c suffisamment petit et X assez grand ; alors h≤M et 4X h/(M−1)≤cap pour H0=floor(X L^(−J)), J fixé. La direction courte a qh≤cap. Sa translation contient ≥h/K^5 exceptions, même après réancrage. Pour appliquer D3 avec R≈√h il faut encore convertir les budgets numériques de T265-A, notamment uniformément en qR≤X, et pas seulement en q fixé.

La borne locale attendue donne h/K^5≪√h L^(2A+3), soit log h ≤10log K+O(log L). Or log h ≫ L^(1−4β), qui domine L^β pour β<1/5. Contradiction sur papier. J doit rester symbolique ; il ne modifie pas cette comparaison d'exposants, seulement l'admissibilité du diamètre. Ce raisonnement ne certifie pas BSG, Sanders, Plünnecke–Ruzsa, les conversions ni Prachar. Aucune de ces dépendances n'est introduite comme axiome Lean dans B0.

## 6. Contrôles

Le script exact vérifie les cellules équilibrées, les fibres, le double comptage, la contrainte de diamètre et le réancrage. Il ne prouve pas les théorèmes structurels. Aucune exécution de Lean/Lake possible dans l'environnement de rédaction.
