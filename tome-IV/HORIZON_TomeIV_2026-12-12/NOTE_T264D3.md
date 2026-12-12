> **Mise à jour du 11/12/2026 (contre-audit).** Compilé sans aucune correction : 10/10 déclarations dans les axiomes standards, leanchecker 0 sur les deux modules, build 18 438 tâches, Python 17 422 contrôles exacts à sortie identique. Total certifié : 457. Conséquence de la borne locale pour T265 : une progression admissible de longueur |ℓ| contenant une proportion α d'exceptions impose |ℓ| ≪ α⁻²·L^(4A+6). L'étape combinatoire doit donc produire des progressions admissibles plus longues que ce seuil. Les obligations de la section 4 restent ouvertes.

# HORIZON T264-D3 — raccord fini de grille et rareté locale

Statut : 10 théorèmes candidats, non compilés par l'auteur de cette livraison. Base : T264-D2 compilé (447 déclarations hors audits, selon COMPILATION_T264D2.txt). Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Aucune source certifiée modifiée ; seules trois racines sont ajoutées au lakefile.

## 1. Budget de gel

Pour une largeur entière H0 et T ≥ 1 avec T³ ≤ X, définir

    G(X,H0,T) = 2(H0+1) + (⌊H0/T²⌋+1)(⌊2X/T⌋+1).

`changed_le_budget` majorise la variation de l'une ou l'autre population pour X ≤ a ≤ n ≤ 2X, n−a ≤ H0. Le budget est croissant en H0. `gridLabel` et `gridAnchor` sont respectivement ⌊(n−X)/H0⌋ et X+iH0. `grid_moving_energy` spécialise le théorème certifié D2 à cette grille, de cardinal ⌊X/H0⌋+1. Il remplace la prémisse de gel point par point par une unique inégalité scalaire

    globalBudget D (2X+1) · G(X,H0,T) ≤ (λ/4)².

Il reste à fournir une borne de masse uniforme, et une erreur du terme principal ≤ λ/4 (C3b et conversions). Sous PrimitiveGRH, la conclusion exacte est

    (λ/2)^4 |S|^4 ≤ (⌊X/H0⌋+1)^3 · 16 · globalBudget D (2X+1)
      · M² · (spectralBudget C X D · K)^2 · additiveEnergy (4X+1) S.

Aucune hypothèse de parité n'est nécessaire au raccord abstrait ; elle intervient pour l'application de C3b à S. Les constantes C,K sont quantifiées avant les paramètres.

## 2. Réflexion locale avec le vrai poids compact

`scaledWeight_local_step` fournit une constante c ≥ 0 universelle : choisir K du théorème certifié `scaledWeight_step` et c=K/100. Si q,H ≥1 et 100(q·2H)≤X, alors

    |w_X(n)−w_X(n+q)| ≤ Kq/X ≤ c/(2H).

Le support inférieur et la borne en norme sont ceux de `scaledWeight_zero` et `scaledWeight_norm_le`. `reflected_compact_energy` spécialise exactement `reflected_energy_of_prachar`, sans nouvelle hypothèse de régularité. Ses constantes C,c sont choisies avant X,a,q,H,R,D et δ.

Pour une progression n_k=a+qk, 0≤k<H, X≤a≤2X, 200qH≤X, la population à a est incluse dans les r>0, r+qH≤a, car r≤2a/3 et qH≤a/200. Cette condition est vérifiée dans `population_reflection_support`. On gèle à a, pas à une autre ancre de grille : la borne locale ne perd aucun facteur de nombre de fenêtres.

`moving_progression_bad_count` : B ⊆ range H est un ensemble d'indices exceptionnels ; pour k∈B, n_k≤2X, |residual singularSeries ch n_k|≥λ≥0 et erreur du terme principal ≤λ/4. Supposer 1≤D, 1≤R, R²≤2H, 1≤T, T³≤X, δ≥0 et ∀0<m≤qR, delta m D≤δ. Si

    globalBudget D (2X+1) · G(X,qH,T) ≤ (λ/4)²,

alors le gel D2 et le seuil réel donnent |Re F_a(n_k)|≥λ/2. La norme est au moins la valeur absolue de sa partie réelle. Le comptage certifié `reflected_bad_count`, avec h=1 sur population ch a, donne exactement

    R² H² |B| (λ/2)² ≤ reflectionBudget C δ c X D R H · H · mass ch a.

Attention : B compte des indices, non directement des entiers ; q>0 garantit l'injectivité k↦a+qk. Le théorème ne suppose pas que tous les indices de la progression soient exceptionnels, ni que tous soient ≤2X : seuls ceux de B doivent l'être. Pour l'application aux entiers pairs via C3b, chaque n_k de B doit être pair. On conserve l'exigence a≥X et la contrainte de longueur totale, non seulement H≪X.

Le seul antécédent analytique du théorème local est PracharReducedPrefix. L'obtention de son hypothèse numérique de terme principal à partir de C3b requiert PrimitiveGRH. Les deux restent distincts.

## 3. Conversions papier, non formalisées ici

L=log X, λ=X/L^A, D=floor(X^(1/4)L^(−B)), H0=floor(X L^(−J)), T=floor(X^(1/3)), J>2A+1. Avec globalBudget=O(XL), G(X,H0,T)=O(H0+X^(2/3)), la condition scalaire de gel est asymptotiquement satisfaite. Le théorème global conduit à |S|^4 ≪ √X L^(4A+2B+1+3J) E(S). Les constantes et les arrondis restent à formaliser. Le J=8 de référence pour A=3 est purement asymptotique ; les seuils numériques approximatifs de l'auditeur ne sont pas des seuils effectifs démontrés. Garder J symbolique.

Pour la branche locale, choisir R comparable à √H avec R²≤2H, et supposer qH≤H0. Par monotonie du budget de gel la même condition scalaire suffit. Si H=X^{o(1)}, q≤X, D ci-dessus, le budget prefixBudget vaut O(X R L^4), sous réserve de justifier les conversions : la contribution R²·defectEnergy est O(R²√X L^3), celle de la queue est O(R² X δ), et δ≤X^η/(D+1) fois une constante pour tout η>0 via delta_scaled_pow_le ; Rδ=o(1). Le terme restant est O(X R L). Ainsi reflectionBudget=O(H² X R L^4) et mass ch a=O(X/L), d'où |B|≪(H/R)L^(2A+3)≪√H L^(2A+3). Ce calcul est sur papier uniquement. Plus généralement il faut vérifier R·defectEnergy ≪ XL^4 et Rδ≪L^4.

## 4. Obligations de T265

- Conversions de C3b : budgets des fenêtres nettes et du terme principal, masses, coupures, erreurs, arrondis et constantes.
- Conversions de D3 : gel, prefixBudget, δ uniforme, choix R, énergie et rareté.
- BSG–Sanders et Plünnecke–Ruzsa : produire suffisamment d'exceptions sur une progression réelle dans [X,2X], avec l'origine a≥X, q>0, qH≤H0 et 200qH≤X. Il ne suffit pas de produire une progression de H termes sans contrôler son pas q. Les opérations de translation, découpage et extraction doivent préserver le nombre d'exceptions. Ce n'est pas prouvé ici.
- Décharge de PracharReducedPrefix (toujours explicite). Pas de revendication de GRH seule, de preuve de Goldbach ou d'amélioration publiée.

## 5. Vérifications

Tests Python déterministes : 17 422 vérifications exactes des budgets de variation, grille, support de réflexion, majoration du pas du poids, seuils et comptage. Ils ne testent ni GRH, ni Prachar, ni l'élaboration Lean. Les nouveaux modules n'ont pas été compilés, Lean/Lake non disponibles dans cet environnement. Rejouer le build, le contrôle des axiomes et leanchecker avant de modifier le compteur certifié.
