> **Mise à jour du 11/12/2026 (contre-audit)** : HorizonCompleteMain compile tel quel ; HorizonSingularLimit après une correction interne à une preuve (`ring` manquant dans `factor_split`), sans changement d'énoncé (`CORRECTIONS_T264C3b.patch`). `lake build`, `leanchecker` sur les deux modules et `#print axioms` passent (13 déclarations, axiomes standards uniquement). Total certifié : 406 déclarations (+ corollaire d'audit). `singular_tail_real` et `singular_tail_complex` (queue singulière complète, N pair) sont certifiés inconditionnellement ; `channel_complete_of_grh` et `channel_complete_log_of_grh` le sont avec PrimitiveGRH pour seul antécédent analytique. Les conversions asymptotiques (section 4) restent sur papier. Journal : `COMPILATION_T264C3b.txt`.

# T264-C3b — Produit eulérien complet et signal

Statut : preuve papier et 13 déclarations Lean candidates ; pas de compilateur
Lean/Lake/Elan disponible ici. Base T264-C3a compilée selon son journal.

## 1. Identité et convergence

Pour N > 0 pair, les facteurs locaux de GoldbachDensity sont 2 à p=2,
b_p = 1-1/(p-1)^2 aux premiers impairs ne divisant pas N et
p/(p-1) = b_p (p-1)/(p-2) aux premiers impairs divisant N.
Pour les non-premiers le facteur indexé par les entiers vaut 1.
`factor_split` réalise cette décomposition. Le produit de correction sur
range K est celui sur les diviseurs premiers impairs de N dès que K>N,
par `Nat.le_of_dvd`; le facteur de parité vaut 2 dès K>=3.
Le produit `eulerPrefix N K` correspond à `primesThrough (K-1)` pour K>0.
L'indice K évite une composition de la limite avec la translation P+1.
`eulerPrefix_tendsto` combine le produit stabilisé avec
`twin_hasProd.tendsto_prod_nat`. L'identification est pour N pair
strictement positif : la définition historique de singularSeries
ne reproduit pas le facteur nul en 2 pour N impair.

## 2. Rankin et convergence

Pour eps>0, `wider_rankin_error` donne une constante C>0, uniforme en N,D,P
pour N>0, D>0, P>=D. Pour N,D fixes, prendre P=K-1 et K>=D+1, puis
`le_of_tendsto` sur la valeur absolue de la différence.
On obtient |singularSeries N - GoldbachDensity.truncatedSingular N D|
<= C*N^eps/sqrt D. `truncatedSingular_eq_upstream` donne la version complexe
avec les bons arguments. La constante est quantifiée avant N,D.
Ces énoncés sont inconditionnels.

## 3. Raccord au signal

Soient M le modèle rationnel sommé sur la population, m sa masse,
s la série tronquée, t la série complète, P le défaut des puissances propres
et F la corrélation du résidu compact. `signal_model_decomp` donne
signal-M = F-P. Exactement :
residual(t)-F = (M-m*s)+m*(s-t)-P.
Par l'inégalité triangulaire, l'erreur est <= E+m*T+defectBudget N.
`channel_complete_of_grh` prend PrimitiveGRH comme unique hypothèse
analytique et fournit le budget par ligne issu de C2f plus la queue de Rankin
et le défaut. `channel_complete_log_of_grh` ajoute une condition numérique
explicite : channelAPError <= A+B/d pour 1<=d<=D.
Il n'y a pas de nouvelle hypothèse analytique cachée ; la condition numérique
reste à démontrer pour la coupure choisie. `large_residual_to_correlation`
transfère un seuil lam vers lam-E sans supposer E petit.

## 4. Paramètres (papier seulement)

A>0, K>A+5, B>A+K+6, delta=L^-K, D=floor(X^(1/4)*L^-B).
Pour A=3, K=9, B=19 et eps=1/16 :
- erreur de distribution O(X L^-6), bandes O(X L^-5);
- queue de Rankin pondérée par la masse O(X^(15/16) L^(17/2));
- défaut O(sqrt X L^2).
Ces erreurs sont o(X/L^3). Les conversions de `channelAPError`, des masses,
des arrondis et de D sont à formaliser dans T265. Le transfert du seuil
ne constitue pas à lui seul un théorème asymptotique.
T264-D devra faire apparaître l'énergie additive via Parseval, interpolation
et Holder; le gel des populations et BSG-Sanders restent à assembler.
Le programme final conserve PrimitiveGRH et PracharReducedPrefix tant que
Prachar n'est pas déchargé. Aucun résultat universel de Goldbach n'est affirmé.

## 5. Tests

Les tests exacts en fractions contrôlent les produits finis, leur stabilisation
arithmétique, les majorations finies de Rankin (poids ceil sqrt d),
et les identités de signaux sur données synthétiques réelles.
Ils ne prouvent pas la limite infinie, la borne uniforme de Rankin
ni les preuves Lean. Voir TEST_T264C3b.txt.
