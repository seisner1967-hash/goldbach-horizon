> **Mise à jour du 10/12/2026 (contre-audit)** : `HorizonQuarterArithmetic.lean` compile avec Lean 4.36.0 et Mathlib fc4f59e5 après cinq corrections de forme, sans changement d'énoncé (`CORRECTIONS_T263D1.patch`). `lake build`, rejeu `leanchecker` et `#print axioms` passent (axiomes standards uniquement). Journal : `COMPILATION_T263D1.txt`.

# HORIZON — T263-D bis : majoration arithmétique sans Mertens

Base : Horizon_T263D_compile.zip, dont le journal rapporte 86 déclarations certifiées hors corollaire d'audit. Les nouvelles preuves Lean sont des candidates non compilées. Aucun résultat analytique n'est déclaré comme axiome.

Pour D≥1, A(D)=Σ_{1≤d≤D} d μ(d)^2/φ(d)^2 ≤ exp(6)(1+log D).

Soit g multiplicative, nulle hors des entiers sans carré, avec g(p)=(2p−1)/(p−1)^2. Le produit d'Euler de φ donne (n/φ(n))²=Σ_{k|n}g(k) (n≥1). Les facteurs sont positifs. En échangeant les sommes, A(D) ≤ Σ_{k≤D} g(k)/k Σ_{l≤D/k}1/l ≤ (1+log D) Σ_{k≤D} g(k)/k. Pour p≥2, g(p)/p≤6/p² car 6(p−1)²−p(2p−1)=(p−2)(4p−3)≥0. Donc Σ_{k≤D}g(k)/k ≤ Π_{p≤D}(1+g(p)/p) ≤ exp(6 Σ_{p≤D}p⁻²) ≤ exp(6), par 1+t≤exp t et Σ_{n=2}^D n⁻² ≤ Σ_{n=2}^D [1/(n−1)−1/n] ≤1.

## Variante choisie en Lean

On ne définit pas g comme une fonction arithmétique nulle hors des entiers sans carré : on utilise `prodPrimeFactors` sans filtre interne et on ne somme que sur les entiers sans carré. Cette distinction est nécessaire : `excessProduct` n'est pas g sur les entiers non carrés-libres. Le facteur μ² annule exactement les autres dénominateurs. Pour sommer g(k)/k, tous les entiers sans carré k≤D divisent M=prodPrimeFactors(D!), c'est-à-dire le produit des premiers divisant D!. La somme sur les diviseurs de M s'identifie au produit fini des facteurs locaux par `prodPrimeFactors_one_add_of_squarefree`. Aucune convergence de produit infini n'est requise.

L'injection (n,k)↦(k,n/k) fournit une majoration par le rectangle sfRange(D) × [1,D], plutôt qu'une identité avec la borne D/k. La majoration harmonique est `harmonic_le_one_add_log`. La preuve papier est complète ; les tactiques, conversions de types et signatures de ce module n'ont pas été validées contre le compilateur épinglé.

## Applications

`nondiv_prefix_log_bound` : énergie sur N départs consécutifs ≤ (N+D⁴) J exp(6)(1+log D) pour D≥1. Sur [X,2X], N=X+1, D⁴≤X : division par X (X≥1) donne au plus 3J exp(6)(1+log D).

`full_model_coeff_sum_le` : la somme des φ(d)|μ(d)/φ(d)|² est bornée par A(D), car φ(d)≤d. En combinant avec le crible rationnel déjà certifié, la norme quadratique du modèle complet est O(X log(2D)) sur un intervalle de longueur O(X), si D⁴≤X. Le raccord Lean de cette dernière phrase à la fonction complète reste à écrire.

Les tests rationnels indépendants portent sur l'identité d'Euler (1000 valeurs), 168 premiers, 106 coupures pour le réarrangement et 106 pour le produit fini et la majoration des carrés réciproques. Les deux contrôles regroupés par coupure ne sont pas des preuves asymptotiques. Le test emploie le seuil rationnel 64, qui est aussi une borne papier possible : 1+g(p)/p≤(1−1/p²)^(-6) et le produit de (1−1/n²)^(-1) pour n≥2 est au plus 2. Le module retient exp(6), non 64.

Prochaine étape T263-E : transfert de Prachar depuis les unités de ZMod vers tous les départs, couverture dyadique entière, passage Λ→θ et combinaison des trois contributions. La borne asymptotique τ(m)≪ε m^ε et le contrôle uniforme de la queue ne sont pas certifiés par ce module. La preuve de T260 reste conditionnelle et sa formalisation intégrale inachevée.
