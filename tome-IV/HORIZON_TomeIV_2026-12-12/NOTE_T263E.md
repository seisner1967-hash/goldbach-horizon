> **Mise à jour du 10/12/2026 (contre-audit)** : les trois modules compilent tels quels avec Lean 4.36.0 et Mathlib fc4f59e5 ; `lake build`, rejeu `leanchecker` et `#print axioms` passent (axiomes standards uniquement). Journal : `COMPILATION_T263E.txt`.

# HORIZON — T263-E : variance des préfixes

Base : `Horizon_T263D1_compile.zip`, journal `COMPILATION_T263D1.txt` (14 modules, 99 déclarations publiques selon la convention historique, plus le corollaire d'audit). Aucun fichier historique modifié sauf `lakefile.toml` pour ajouter les racines. Lean/Lake ne sont pas disponibles ici. Les nouvelles déclarations sont des candidats non compilés.

## 1. Convention de poids

On garde Λ dans la variance locale, ce qui évite de convertir tous les préfixes en θ. On utilise θ de `HorizonTwoChannels` et le budget exact B(X) = Σ_{n≤3X}|Λ(n)−θ(n)|². Les modèles sont réels mathématiquement (la formule de Möbius est déjà disponible), mais les preuves sont écrites dans ℂ pour réutiliser Parseval. Le code prend Λ−F_D, opposé à la convention usuelle f_D=F_D−Λ; les carrés de normes sont invariants par ce changement.

## 2. Raccord fini

Pour m>0, m≤X, mJ≤X, S⊂[1,2X], D≥1, posons

    P = Σ_{x∈S, (m,x)=1} |prefixError(m,J,x)|².
    A_D = exp(6)(1+log D).

Le préfixe E(x) de Λ−U_m est exactement prefixError sur les départs réduits, car U_m=m/φ(m) sur la progression. Sur les départs non réduits, U_m=0 et θ(x+m(j+1))=0: un premier n>m ne peut diviser m. Ainsi E est le préfixe du défaut Λ−θ. Cauchy–Schwarz sur j et l'injection x↦x+m(j+1) dans [0,3X] donnent Σ_nonred|E|²≤J²B(X).

D'où Σ_S|E|²≤P+J²B(X). La borne certifiée `stride_prefix_energy_le` donne Σ_S|U|²≤2(P+J²B)+6J²XΔ. Ici U est le préfixe du poids Λ moins le modèle restreint aux d|m. Le modèle complet se décompose en ce modèle restreint et le modèle non divisant. Si V est le préfixe non divisant, on élargit S à [0,2X] et `nondiv_prefix_log_bound` donne Σ_S|V|²≤(2X+1+D⁴)J A_D. Par |U−V|²≤2|U|²+2|V|²,

    Σ_{x∈S}|Σ_{j<J}(Λ−F_D)(x+m(j+1))|²
      ≤ 4(P+J²B(X)) + 12 J² X Δ_m(D) + 2(2X+1+D⁴) J A_D.

C'est le théorème candidat `fullPrefix_energy_of_reduced`. Il ne suppose aucune estimation analytique pour P ou B. La version dyadique `fullPrefix_energy_dyadic` utilise uniquement le paramètre explicite `PracharReducedPrefix` et conserve B(X) exact.

## 3. Couverture et Prachar

Pour S⊂[⌊X/8⌋,2X], quatre fenêtres Icc(Y,2Y) avec Y∈{⌊X/8⌋,⌊X/4⌋,⌊X/2⌋,X} couvrent S. Les éventuelles discontinuités entre fenêtres ont longueur <1 entier, car ⌊X/2^k⌋≤2⌊X/2^(k+1)⌋+1. Pour 3mJ≤⌊X/8⌋, chaque fenêtre est admissible à Prachar. Les points réduits sont associés aux unités par ZMod.unitOfCoprime; pour une majoration, on n'a besoin que de l'existence d'une classe contenant chaque point, pas de l'unicité. Le théorème candidat `reduced_energy_four_windows` donne le budget

    P ≤ C Σ_Y Y J (1+log Y)^4.

Pour X suffisamment grand et mJ≤X/100, l'hypothèse 3mJ≤⌊X/8⌋ est satisfaite. Ce budget est O(XJ(1+log X)^4), puisque Y≤X et il y a au plus quatre fenêtres. La substitution dans `fullPrefix_energy_of_reduced` est immédiate sur papier; l'assemblage direct des deux théorèmes pour toutes les fenêtres et la simplification logarithmique ne sont pas encore rédigés en Lean.

## 4. Budget des puissances premières (preuve sur papier)

Λ−θ est nul sauf aux puissances p^k, k≥2, où il vaut log p. Si n≤3X, on a p≤√(3X), k≤log(3X)/log 2, et log p≤log(3X). Ainsi pour X≥1,

    B(X) ≤ √(3X) (log(3X)/log 2) log²(3X).

Le comptage n'a pas besoin du TNP. Cette borne, à formaliser, est séparée du raccord fini; on ne la déclare pas comme axiome. Lorsque D⁴≤X, X≥100, S⊂[X/5,2X], mJ≤X/100 et D≥1,

    (1/X) Σ_S |Σ_j f_D(x+m(j+1))|²
      ≪ J L^4 + J² (Δ_m(D)+X^(-1/2)L³),   L=log X.

On a gardé Λ: la conversion vers θ intervient au raccord final avec les représentations. Le changement de L² à L³ dans le défaut n'affecte aucun exposant sous-exponentiel. La borne de Δ au quart et le régime T≤X^(1/2−ε) restent à assembler et formaliser avec les blocs de Dirichlet.

## 5. Norme globale du modèle

Le candidat `fullModel_energy_le` applique le crible rationnel au quart aux couples réduits d≤D, avec coefficient μ(d)/φ(d). En regroupant les φ(d) numérateurs et en utilisant `full_model_coeff_sum_le`, pour N départs consécutifs à partir de s,

    Σ_{x<N}|F_D(s+x)|² ≤ (N+D⁴) exp(6)(1+log D).

La borne ‖F_D−Λ‖²≪XL sur les intervalles O(X) suit sur papier de D⁴≤X et de la borne de Chebyshev Σ_{n≤CX}Λ(n)≪X, avec Λ(n)≤log n. Cette dernière étape n'est pas encore formalisée ici.

## 6. Validation et suite

17 nouveaux énoncés candidats répartis sur trois modules. Tous les anciens fichiers (sauf configuration des racines) sont conservés. Les tests `test_T263E.py` utilisent des valeurs entières arbitraires sur les premiers, cohérentes sur leurs puissances, pour contrôler exactement les identités et les majorations finies; ils n'évaluent pas les logarithmes ni GRH. Les tests de couverture incluent toutes les valeurs de X de 1 à 200. Les tests sur le modèle utilisent les sommes de Ramanujan par la formule entière de Möbius.

Restent: compilation et rejeu noyau; comptage formel des puissances propres; assemblage des quatre fenêtres, estimations logarithmiques et de τ; blocs de Dirichlet et retrait des poids lisses (T263-F); entrée tordue globale (T264); BSG–Sanders (T265), puis décharge des hypothèses analytiques amont. Le Tome IV reste en édition de recherche. Aucune résolution universelle de Goldbach n'est revendiquée.
