> **Mise à jour du 10/12/2026 (contre-audit)** : les trois modules compilent avec Lean 4.36.0 et Mathlib fc4f59e5 après trois corrections de tactique, sans changement d'énoncé ; un corollaire `reduced_stride_prefix_of_coprime` (hypothèse gcd(m,x)=1 seule) a été ajouté. `lake build`, rejeu `leanchecker` et `#print axioms` passent (axiomes standards uniquement). Voir `COMPILATION_T263B.txt` et `CORRECTIONS_T263B.patch`.

# HORIZON — T263-B : raccord arithmétique à Prachar

Base : Horizon_T263A_compile.zip, journal du 10 décembre 2026 (42 théorèmes publics certifiés selon l'audit fourni). Aucun fichier Lean historique n'est modifié. Nouveau code candidat non compilé ici.

## 1. Identités exactes

Pour m > 0, l'application (d,a) -> (m/d)a des couples d | m, 0 <= a < d, gcd(d,a)=1 est injective (T262-R). Son image est contenue dans range m et son cardinal est sum_{d|m} phi(d)=m (`Nat.sum_totient`). Elle est donc bijective sans construire explicitement l'inverse par pgcd.

En utilisant `wave_rescale` et l'orthogonalité avec la fréquence zéro, on obtient sum_{d|m} c_d(x)=m*1_{m|x}. L'inversion de Möbius (Mathlib, `ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq`) donne c_m(x)=sum_{uv=m} mu(u)*v*1_{v|x}. Ce nombre est réel. Pour gcd(m,x)=1 seul v=1 subsiste, donc c_m(x)=mu(m). Le cas m=1 est inclus (a=0). Cette formule est valable pour x=0 également.

L'identité sum_{d|m} mu(d)^2/phi(d)=m/phi(m) résulte de la multiplicativité : pour p^k avec k>=1, seuls 1 et p contribuent et 1+1/(p-1)=p/(p-1). Le module HorizonStrideModel propose la preuve par fonctions arithmétiques multiplicatives et égalité sur les puissances de premiers.

Notons U_D(m,x)=sum_{d|m,d<=D} (mu(d)/phi(d)) c_d(x). Pour gcd(m,x)=1, chaque terme omis est mu(d)^2/phi(d), donc U_D(m,x)=m/phi(m)-delta(m,D). Si gcd(m,x)=1, chaque x+m(j+1) est aussi réduit. Le pont exact avec Prachar est donc

    sum_{j<J} (Lambda(x+m(j+1))-U_D(m,x+m(j+1)))
      = prefixError(m,J,x)+J*delta(m,D).

Le signe est PLUS avec la convention Lambda - modèle, et MOINS avec f = modèle - Lambda. `reduced_stride_prefix` expose la condition de coprimalité sur les termes de la progression; la réduction à gcd(m,x)=1 est élémentaire et reste à raccorder dans Lean.

## 2. Interface analytique et portée

`HorizonPracharInterface` reproduit les deux définitions et la forme de l'énoncé réduit de l'amont dans un espace de noms distinct, avec attribution. La proposition `PracharReducedPrefix` exige un C>0 uniforme en q,X,J, q non nul, 1<=J, 3*q*J<=X, et la somme des carrés des préfixes sur les classes unités et leurs départs dans Icc X (2*X), bornée par C*X*J*(1+log X)^4. Elle n'est pas posée comme axiome ; `prachar_at_scale` est seulement son élimination explicite. Au niveau II, après identification des définitions, `reduced_prefix_variance hf cut` doit fournir cette proposition. Ne pas confondre cette future décharge avec une preuve ici.

Révision : https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/2aff6265af6c0060b2ee34550e0ac418d99ac450/lean/Conjectures/Goldbach/DyadicExceptionLittleOSqrt.lean . `complete_stride` amont utilise sa propre définition de `row` et la conjugaison de `ram`. L'identification des modèles (dont la réalité de c_d) reste un raccord Lean à faire.

## 3. Ce qui reste avant T263-C

- Démontrer en Lean la formule complète sur les classes non réduites : sum_{d|m} mu(d)c_d(x)/phi(d) = (m/phi(m))*1_{gcd(m,x)=1}. Sur papier, le produit sur p|m vaut prod (1-c_p(x)/(p-1)); si p|x, c_p(x)=p-1 et le facteur s'annule, sinon c_p(x)=-1 et le facteur vaut p/(p-1). La multiplicativité des sommes de Ramanujan en d suit de la formule de Möbius. Les tests vérifient cette identité pour tous les x testés, mais le nouveau code ne la démontre que pour les x réduits.
- Étendre l'énergie de la queue à un intervalle par périodicité modulo m. Pour un intervalle de M points, la somme est au plus ceil(M/m) m delta, indépendamment du départ. Ne pas utiliser delta^2 hors des classes réduites.
- Passer de Lambda à theta pour traiter les départs non réduits et les puissances propres. Les premières sont nulles sur les départs non réduits si x+m(j+1)>m. Pour Lambda, il faut compter les puissances de premiers. Le contrôle quadratique global des puissances propres ne nécessite pas GRH.
- Couvrir [X/5,2X] par au moins quatre fenêtres dyadiques (rapport 10>2^3), avec extrémités entières ajustées. La constante change, pas les exposants. Vérifier 3mJ<=Y à chaque échelle.
- Formaliser les fréquences d ne divisant pas m (CRT, somme géométrique et grand crible) ; alors la variance de préfixes entière de T258 suivra. T263-B ne constitue pas encore cette variance complète.

## 4. Validation

Les fichiers nouveaux sont des candidats, pas des certificats Lean. Le compilateur Lean/Lake est absent ici. Les risques de compilation principaux sont le passage des casts complexes/réels, les noms de lemmes multiplicatifs et la normalisation des sommes finies. Le script test_T263B.py vérifie des identités rationnelles exactes ; il ne vérifie ni les tactiques ni GRH. Les sources anciennes et le manifeste sont conservés.
