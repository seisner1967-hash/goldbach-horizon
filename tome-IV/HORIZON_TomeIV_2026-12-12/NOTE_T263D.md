> **Mise à jour du 10/12/2026 (contre-audit)** : les deux modules compilent avec Lean 4.36.0 et Mathlib fc4f59e5 après neuf corrections de forme, sans changement d'énoncé (`CORRECTIONS_T263D.patch`). `lake build`, rejeu `leanchecker` et `#print axioms` passent (axiomes standards uniquement). Journal : `COMPILATION_T263D.txt`.

# HORIZON — T263-D : crible rationnel élémentaire au quart

Base : archive T263-C compilée par l'auditeur, 71 théorèmes publics plus son corollaire. Nouveaux fichiers candidats non compilés dans le présent environnement. Aucune dépendance externe ajoutée.

## D1. Corrélations hors diagonale

Pour deux fractions réduites distinctes a/d,b/e (0≤a<d,0≤b<e), leur produit de caractères a période de, et sa somme sur chaque bloc de de termes est nulle. En effet, l'application à un dénominateur commun de transforme les fréquences en ea et db, distinctes par `frequency_injective`. `wave_rescale` et `wave_orthogonal` suffisent. Toute somme sur un intervalle de N entiers a donc une norme ≤de, en retirant les blocs complets. Ni Farey ni estimation du sinus ne sont nécessaires.

## D2. Borne rationnelle pour coefficients arbitraires

Soit A une famille de fractions réduites de dénominateur ≤D, et P(x)=Σ_A c(d,a)e(ax/d). Développer le carré, appliquer D1 aux termes hors diagonale et conserver la diagonale exacte NΣ|c|². On obtient ≤ NΣ|c|²+D²(Σ|c|)². Puis |A|≤D² et Cauchy–Schwarz donnent Σ_I|P|²≤(N+D⁴)Σ|c|². Pour N=X+1 et D⁴≤X, le facteur est ≤2X+1. La constante ne dépend pas du pas.

## D3. Borne de ligne sans CRT

Fixer d∤m, g=gcd(d,m), v=d/g>1, u=m/g. Pour tout a réduit modulo d, G(a)=Σ_{j=1}^J e(amj/d) est inchangé après suppression des périodes complètes de longueur v : a et u sont premiers avec v. Il ne reste que r=J mod v termes. Les résidus m(j+1) modulo d sur cette tranche de longueur r<v sont distincts, par annulation du facteur m dans une congruence modulo d, ce qui donne une congruence modulo v. Appliquer Parseval sur TOUS les a modulo d à ce reliquat (pas au préfixe complet), puis restreindre aux a réduits. Ainsi Σ_{(a,d)=1}|G(a)|²≤d r≤dJ. Ce résultat ne requiert ni d sans carré ni CRT. Le cas d|m est explicitement exclu.

## D4. Application au modèle de Ramanujan

F_nondiv(x)=Σ_{1≤d≤D,d∤m} μ(d)c_d(x)/φ(d). L'expansion du préfixe a pour coefficients μ(d)G(a)/φ(d). D2 et D3 donnent l'inégalité finie, inconditionnelle :

Σ_{x∈I}|Σ_{j=1}^J F_nondiv(x+mj)|² ≤ (|I|+D⁴) J Σ_{d≤D,d∤m} d μ(d)²/φ(d)².

En sommant tous les dénominateurs, le produit eulérien positif ∏_{p≤D}(1+p/(p−1)²) majore cette somme, et est O(log(2D)) par Mertens (les facteurs corrigés par 1−1/p diffèrent de 1 de O(1/p²)). Donc la moyenne sur [X,2X] est O(J log(2D)) sous D⁴≤X. Cette dernière étape asymptotique n'est pas formalisée dans les nouveaux modules.

Le même crible rationnel D2, pour l'ensemble des dénominateurs (et coefficients μ(d)/φ(d)), donne ||F_D||² sur un intervalle de longueur O(X) : O(X log(2D)). Il peut ainsi remplacer le grand crible utilisé à cet endroit du T253/T258, sans modifier le contrôle fréquentiel tordu de T253.

## D5. Assemblage papier

La contribution nondivisante de T258 est O(J log(2D)) en moyenne, absorbée dans JL² ou JL⁴. T263-C traite déjà la queue périodique. Il reste, en Lean, à convertir la variance de Prachar sur les classes réduites en contrôle de tous les départs via θ, puissances de premiers et couverture dyadique, puis à prouver les bornes asymptotiques arithmétiques. La branche T264 (estimation tordue, modèle aux semipremiers et énergie globale) et T265 restent ouvertes au niveau formel. Aucun nouveau résultat sur β n'est revendiqué.

## Statut des fichiers

HorizonQuarterSieve.lean : 6 théorèmes candidats, de l'annulation par blocs au crible rationnel.
HorizonQuarterPrefix.lean : 9 théorèmes candidats, dont la spécialisation arithmétique du témoin v et l'inégalité finie finale sans hypothèse analytique.
T263DCheck.lean : 15 commandes print axioms. Les preuves candidates peuvent nécessiter des corrections de tactiques et de signatures. Pas de compilation effectuée ici. Les interfaces de Nat.ModEq.cancel_left_div_gcd, add_left_cancel' et eq_of_lt_of_lt ont été consultées dans la documentation Mathlib publique, sans prétendre avoir vérifié la compilation au commit épinglé.
