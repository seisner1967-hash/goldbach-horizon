> **Mise à jour du 11/12/2026 (contre-audit)** : les deux modules compilent avec Lean 4.36.0 et Mathlib fc4f59e5 après une seule correction (la variable `λ`, mot-clé de Lean 4, devient `lam`), sans changement d'énoncé (`CORRECTIONS_T263F3.patch`). `lake build`, rejeu `leanchecker` et `#print axioms` passent (axiomes standards uniquement). Journal : `COMPILATION_T263F3.txt`.

# HORIZON T263-F3 — raccord spectral fini et perturbation des supports

## Statut
Base : Horizon_T263F2_compile.zip, journal fourni : 166 déclarations selon la convention du projet, hors corollaire d'audit. Les 10 nouvelles déclarations ci-dessous sont **candidates, non compilées** dans l'environnement d'auteur. Ni Prachar, ni GRH, ni les asymptotiques finales ne sont déchargés dans cette livraison. Aucun nouveau `axiom` ni preuve admise. L'import amont est conservé sans changement, hors racines.

## Énoncé fini
Soient X,a,q,H,R,D naturels, q,H,R,D positifs, R² ≤ 2H, 100q(2H) ≤ X, a ≤ 2X, et δ ≥ 0 majorant Δ_m(D) pour 1 ≤ m ≤ qR. On conserve le signe residual = Λ-F_D. Soit w : ℕ → ℂ nul lorsque 4n < X, satisfaisant |w(x+q·2H)| ≤ 1 et |w(x+qj)-w(x+q(j+1))| ≤ c/(2H) sur S = {x≤a : X/5 (division entière) ≤ x}, c ≥ 0. Posons f(n)=residual(D,n)w(n). Soit K fini avec 0<r et r+qH≤a pour chaque r∈K, h : ℕ→ℂ.

Pour chaque fréquence v, phase(i v/(4H)) = wave(4H,i,v), par wave_exp. Pour les x écartés, 4(x+qi)<X si i<2H, donc le spectre est inchangé par restriction à S. T263-F2 appliqué avec T=2H et ε=0 donne R² W_spec ≤ A, où

A = 2(1+c²) · 4(2H)² · 2(1+(2π)²) · prefixBudget(C,middleScale(X),D,R,δ).

W_spec désigne ici le maximum des énergies sur les 4H fréquences. On n'a pas à formaliser ce maximum : chaque énergie est ≤ A/R². Le budget est non négatif. T261 donne exactement

R² H² Σ_{k<H}|corr(K,f,h,a+qk)|² ≤ A H Σ_{r∈K}|h(r)|².

Pour B⊂[0,H) tel que |corr|≥λ sur B, λ≥0, la même borne vaut en remplaçant Σ|corr|² par |B| λ². Le théorème d'énergie est conditionnel à PracharReducedPrefix seulement, outre les paramètres et conditions finies du poids, support et queue.

## Passage asymptotique (sur papier, PAS formalisé ici)
Prendre R=floor(sqrt(2H)), D=floor(X^(1/4)/log(X)^B0) (B0>0), H ≤ X^(1/2-η), q(2H)≤X/100, η>0, et c borné. Pour X grand, Y=middleScale(X) ≍ X, D⁴≤X. Les budgets certifiés et la croissance des diviseurs donnent

P ≪ X R L⁴ + R² (X δ + √X L³) ≪ X R L⁴

avec δ=sup_{1≤m≤qR} Δ_m(D) et L=log X. En effet m≤X et Rδ=o(1), par delta_scaled_pow_le avec k assez grand, tandis que R/√X est borné. D'où W_spec ≪ X H^(3/2) L⁴. Si Σ|h|²≪X/L et λ≍X/L^A0, alors |B|≪√H L^(2A0+3). Ce résultat concerne des corrélations **à support fixé** ; aucun transfert automatique aux ensembles bad de HorizonTwoChannels n'est affirmé.

## Gel des supports (partie générique candidate, comptage sur papier)
Par Cauchy–Schwarz, si deux poids indicateurs diffèrent sur au plus M éléments d'un ensemble K commun et Σ_{r∈K}|f(n-r)|²≤E, alors la différence des corrélations au carré est ≤EM. Pour un seuil λ>0, EM≤(λ/2)² conserve au moins λ/2 après gel. Les deux identités et le transfert de seuil figurent dans HorizonFrozenSupport.lean.

Pour N,N0∈[X,2X], |N-N0|≤W0, la différence symétrique des fenêtres centrales a cardinal O(W0+1). Dans le canal semi, hors de cette différence, un changement d'éligibilité implique p (le plus petit facteur premier) entre min(N,N0)^(1/3) et max(N,N0)^(1/3). On inclut les carrés p=q. Il y a O(1+W0/X^(2/3)) entiers possibles pour p, et pour chacun au plus O(X^(2/3)) valeurs de q, puisque pq≤2X et p≥X^(1/3). Ainsi M=O(W0+X^(2/3)). Ce comptage est sur papier, pas dans Lean.

La masse semi est O(X/log X) sur papier via Chebyshev : pour X^(1/3)<p≤sqrt(2X), π(2X/p)≪X/(p log X), et Σ1/p≪1 sur cette tranche (sommation par parties ou blocs dyadiques et Chebyshev). Il reste à formaliser ces bornes. Avec E≪XL (norme du résidu global encore à raccorder) et W0=X/L^J0, J0>2A0+1, on obtient EM=o(X²/L^(2A0)). Le passage de Λ à θ au signal et la comparaison au modèle principal restent à traiter. Pour appliquer T261 à une progression, il faut vérifier r+qH≤a sur le support fixé, ce qui découle dans le régime des blocs courts d'un ancrage a proche de N0, mais cette application n'est pas incluse.

## Suite
T264 : reconstruire l'estimation rational_error à partir de primitive_smoothedTwist_bound (fichier upstream joint et compilé selon l'audit), établir le modèle principal pour les deux canaux, la norme globale et l'énergie additive. T265 : BSG–Sanders et conversions asymptotiques, avec le gel des supports et décharge des hypothèses. Le théorème global QuantitativeTarget n'est pas encore certifié.
