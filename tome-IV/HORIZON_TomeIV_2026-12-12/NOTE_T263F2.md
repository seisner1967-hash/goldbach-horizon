> **Mise à jour du 11/12/2026 (contre-audit)** : les trois modules compilent avec Lean 4.36.0 et Mathlib fc4f59e5 ; deux d'entre eux tels quels, `HorizonFrequencyPrachar` après deux corrections locales dans `shiftStart_sum`, sans changement d'énoncé (`CORRECTIONS_T263F2.patch`). `lake build`, rejeu `leanchecker` et `#print axioms` passent (axiomes standards uniquement). Journal : `COMPILATION_T263F2.txt`.

# HORIZON — T263-F2 : raccord fréquentiel fini et lissage

**Statut.** La base T263-F1 provient de `Horizon_T263F1_compile.zip`, dont le journal indique 152 théorèmes publics certifiés (plus corollaire d'audit), 22 modules acceptés et 18316 tâches de build réussies. Les 14 nouveaux théorèmes de ce jalon sont candidats : Lean/Lake ne sont pas disponibles dans l'environnement de rédaction. Les journaux historiques restent ceux des audits précédents. Aucun axiome supplémentaire ni placeholder de preuve n'est déclaré.

## 1. Partition exacte, sans choix de fibres

Pour r,R>0, T≥0, prendre les étiquettes B = [0,r) × [0, floor(T/(rR))+1). Pour b=(a,k), définir s_b=a+r kR et n_b=0 si s_b≥T, sinon min(R, floor((T−1−s_b)/r)+1). Alors j<n_b équivaut à j<R et s_b+rj<T. Le couple (b,j) ↔ t=s_b+rj est bijectif sur les indices admissibles : son inverse est ((t mod r, floor(floor(t/r)/R)), floor(t/r) mod R). La formule de comptage vaut même pour le rectangle comprenant des cellules vides : |B|R≤T+rR. Cela formalise exactement la somme regroupée, sans choix des fibres.

## 2. Énergie tordue générique

Dirichlet fournit 1≤r≤R et c entier avec |rα−c|≤1/(R+1). Dans le bloc, e((s_b+rj)α)=e(s_bα+jγ), γ=rα−c. Si chaque préfixe des blocs a énergie ≤U, `slow_blocks_energy` donne V≤|B|² C0 U, C0=2(1+4π²). Le nouveau théorème `twisted_energy_of_blocks` en déduit R²V≤(N+rR)² C0 U. L'offset ε=0 ou 1 dans f(x+q(t+ε)) est indépendant de la phase e(tα); l'autre convention e((t+1)α) diffère par un facteur unitaire global.

## 3. Une échelle unique pour tous les départs translatés

Fixer q≥1,R≥1,R²≤T,N≤T, ε≤1, 100qT≤X et X/5≤x≤2X (divisions entières pour les bornes d'indices). Y=X+floor(X/2). Pour un bloc non vide, b0=s_b+ε≤T, et y=x+qb0−qr est un entier naturel sans troncature problématique puisque qr≤qT≤floor(X/100)≤x. On a floor(Y/8)≤y≤2Y; les deux extrémités découlent des bornes floor(X/5)−floor(X/100) et 2X+floor(X/100). On a également 3qrj≤3qT≤floor(Y/8) pour j≤R. La translation x↦y est injective sur les départs admissibles et

  x+q(b0+ri)=y+qr(i+1).

Le module `HorizonFrequencyPrachar` applique donc le théorème `fullPrefix_energy_four_windows` à l'image des départs, pour tous les préfixes non vides. On conserve le budget exact de défaut et on peut utiliser `defectEnergy_real_le` au stade des simplifications scalaires. Dans les candidats, le signe est Λ−F_D (celui de `fullPrefix`), opposé à certaines notes historiques; aucune énergie n'en dépend.

## 4. Théorème conditionnel fini

Soit δ≥0 tel que Δ_m(D)≤δ pour tout 1≤m≤qR. Notons P(C,Y,D,R,δ) le budget exact :

  4(Σ_{Z∈fourScales(Y)} C Z R(1+log Z)^4 + R² defectEnergy(Y))
  +12 R²Y δ +2(2Y+1+D⁴)R exp(6)(1+log D).

Le théorème candidat `frequency_energy_four_windows` dit : sous PracharReducedPrefix, il existe C>0 uniforme tel que pour chaque N≤T,

  R² Σ_{x∈S} |Σ_{t<N}(Λ−F_D)(x+q(t+ε))e(tα)|² ≤ 4T² C0 P.

D≥1, les conditions ci-dessus sont explicites. Aucun grand crible ni nouvelle hypothèse analytique. Le sup sur les pas est un paramètre majorant, non une hypothèse cachée sur les premiers : il peut être choisi comme le maximum fini ou borné par `delta_scaled_pow_le` déjà certifié. Le choix R=floor(sqrt T), D=floor(X^(1/4)/(log X)^B), et les conversions réelles restent à regrouper lors de T265. Pour T≤X^(1/2−η) et qT≤X/100, le budget normalisé donne O(L⁴/sqrt T + sup Δ + L³/sqrt X), donc O(L⁴/sqrt T) lorsque la queue est absorbée. La constante 4 de l'énoncé fini est conservatrice; elle ne cherche pas à reproduire la constante 9 de l'estimation asymptotique précédente.

## 5. Lissage dépendant du départ

L'identité d'Abel point par point s'applique à des poids w_x(t). Si |w_x(T)|≤1 et |w_x(t+1)−w_x(t)|≤c/T uniformément, et chaque préfixe t≤T a énergie ≤U, alors l'énergie de la somme pondérée est ≤2(1+c²)U. `HorizonSmoothEnergy` formalise cette implication et l'applique au théorème de fréquence uniforme. Pour w_x(t)=W((x+q(t+ε))/X), W à valeurs de module ≤1 et lipschitzienne de constante M, on peut prendre c=M qT/X≤M/100. L'hypothèse de variation est une condition explicite sur le cutoff, pas une hypothèse de théorie des nombres.

## 6. Raccord sur papier à la réflexion (pas encore formalisé)

Prenons T=2H, ε=0, α=v/(4H), f(n)=W(n/X)(Λ−F_D)(n). Si W est nulle pour n/X<1/4 et a≤2X, qT≤X/100, les termes de la somme sur x∈[0,a] sont nuls quand x<floor(X/5). En effet x+qi≤X/5+X/100<X/4. On peut restreindre à S=[floor(X/5),a]. `wave_exp` identifie wave(4H,i,v) avec e(i v/(4H)). Le théorème de lissage donne un W_spec indépendant de v. En le substituant à `reflected_square_any`, on obtient H² Σ_{k<H}|corr(K,f,h)(a+qk)|² ≤ W_spec H Σ_{r∈K}|h(r)|², sous les hypothèses de support de ce dernier. Les identifications de phase, de support, de coupure concrète et le choix du signe ne sont pas encore certifiés en Lean dans ce jalon. Pour T=2H la borne asymptotique est W_spec ≪ X H^(3/2)L⁴; si ||h||²≪X/L et les mauvaises corrélations ont taille ≫X/L^A, le nombre de mauvaises entrées sur une progression est ≪sqrt(H)L^(2A+3). Il faut encore formaliser la traduction des seuils et le gel du support h_N.

## 7. Vérification

`test_T263F2.py` : tests exacts de partition, d'inversion, des bornes entières et des translations; tests en flottants sur suites synthétiques complexes pour la variance et le lissage. Les tests ne vérifient pas Prachar et ne constituent pas des preuves numériques par intervalles. Voir `TEST_T263F2.txt`. Aucun changement aux sources certifiées ni à upstream/. Seul lakefile.toml est étendu.

## 8. Prochaines obligations

- Compiler et rejouer les 3 nouveaux modules; contrôler les 14 déclarations avec `T263F2Check.lean`.
- T263-F3 : raccord explicite de `weighted_frequency_energy_four_windows` au spectre de `reflected_square_any`, choix du cutoff et restriction du support; passage aux corrélations des canaux.
- T264 : utiliser le fichier amont fourni et son théorème `primitive_smoothedTwist_bound`, reconstruire les estimations du modèle rationnel et les deux canaux; ne pas considérer GRH déchargée tant que le raccord n'a pas été vérifié.
- T265 : assemblage quantitatif, BSG–Sanders, choix des paramètres, conversions réelles et limites regroupées; raccords analytiques et audit avant le Tome IV définitif.
