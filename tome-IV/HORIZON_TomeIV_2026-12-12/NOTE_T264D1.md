> **Mise à jour du 11/12/2026 (contre-audit).** Compilé : 14/14 déclarations à axiomes standards, leanchecker 0 sur les deux modules, build 18 424 tâches, Python 25 466 contrôles à sortie identique. Une correction (ambiguïté `spectrum` / `_root_.spectrum`, ligne 153 de HorizonEnergyAssembly), aucun énoncé modifié. Corollaire d'audit `compact_frozen_energy_unordered` (T264D1Audit.lean) : l'hypothèse d'ordre r ≤ n est superflue, car le résidu compact est nul en 0. Total certifié : 420. Les obligations de la dernière section restent ouvertes.

# T264-D1 — Énergie additive sur une grille sans repliement

Statut : candidat Lean, non compilé ici. Base : T264-C3b compilée (406 déclarations selon son audit, plus corollaire). Révision Mathlib inchangée. Aucun nouvel axiome déclaré.

## Conventions
Pour un ensemble A et une fonction f complexe, F(v) = Σ_{i∈A} f(i) wave(P,i,v), sans normalisation. La convolution ordinaire C(n) = Σ_{i∈A,j∈B,i+j=n} f(i)g(j) ne doit pas être confondue avec la convolution circulaire. La condition i+j<P pour tous les couples garantit l'absence de repliement. Pour S, r_S(n)=#{(i,j)∈S² : i+j=n}, E(S)=Σ_n r_S(n)² si tous les i+j sont < P. E(S) compte des quadruplets ordonnés, y compris les diagonales.

## Preuves mathématiques
1. Le produit des polynômes de Fourier F(v)G(v) égale la transformée de C. On développe et utilise wave(P,i+j,v)=wave(P,i,v)wave(P,j,v).
2. L'orthogonalité certifiée de T261 donne Σ_v F(v)conj(Ŝ(v))=PΣ_{n∈A∩S}f(n). Appliquée à C, elle donne Σ_v F(v)G(v)conj(Ŝ(v))=PΣ_{n∈S}C(n).
3. Par Parseval appliqué à r_S, dont la transformée est Ŝ², Σ_v|Ŝ(v)|⁴=P E(S).
4. Pour p,q≥0 sur une grille finie, Cauchy–Schwarz avec √p et √p q, puis avec p et q², donne (Σpq)^4≤(Σp)^2(Σp²)(Σq⁴). Pas de puissance fractionnaire dans la conclusion.
5. Prendre p=|F||G|, q=|Ŝ|. Cauchy–Schwarz et Parseval donnent (Σp)^2≤P² E_f E_g, où E_f=Σ_i|f_i|² et E_g=Σ_j|g_j|². Si |F|≤U, Σp²≤P U² E_g. D'où |Σ_v FG conj(Ŝ)|⁴≤P⁴ E_f E_g² U² E(S). En annulant P⁴, si λ|S|≤|Σ_{n∈S}C(n)|, alors λ⁴|S|⁴≤E_f E_g² U² E(S).
6. Une corrélation complexe z avec |r|≥λ pour r réel et ‖r-z‖≤E vérifie |Re z|≥λ-E. Sur un ensemble S, le partage par signe de Re z sélectionne T⊆S, 2|T|≥|S| et λ'|T|≤|Σ_{n∈T}z_n| si λ'≤|Re z_n|. Aucune réalité des sommes de Ramanujan n'est nécessaire. Ce lemme s'applique après le gel, ou après transfert des parties réelles au gel.
7. Pour X naturel positif, scaledWeight X n est nul si n≥2X par W_zero. La somme compacte infinie est donc exactement la transformée finie sur range(2X+1), à la fréquence v/P via phase_wave. Le théorème uniform_compact_bound certifié donne U=spectralBudget C X D*K sous PrimitiveGRH. smoothed_residual_energy_le donne E_f≤globalBudget D (2X+1).
8. Pour B,S⊆range(2X+1), choisir P=4X+1 : toutes les sommes sont ≤4X<P. Exiger r≤n pour tout r∈B, n∈S évite la soustraction naturelle tronquée. Alors C(n)=corr B f g n pour n∈S. Le candidat compact_frozen_energy combine exactement ces budgets et l'inégalité du point 5, sans hypothèse de distribution supplémentaire.

## Conséquence asymptotique sur papier (pas un théorème Lean de ce lot)
Pour D=floor(X^(1/4)L^(-B)), X suffisamment grand, D^4≤X et les conditions de uniform_compact_bound sont satisfaites. globalBudget D (2X+1)=O(XL) ; spectralBudget C X D*K=O(X^(3/4)L^(B+1)). Pour le canal figé, indicatrice g, E_g=|population|=O(X/L), par les bornes historiques des masses (avec N0 comparable à X). Si λ ≫ XL^(-A), l'inégalité donne |S|⁴≪√X L^(4A+2B+1) E(S). Pour A=3,B=19 : exposant 51. La sélection du signe perd au plus un facteur 2 en cardinalité, soit 16 en puissance quatrième (on applique l'énergie à T et E(T)≤E(S) sur papier).

## Obligations non fermées
- Compiler les 14 déclarations candidates et rejouer le noyau. Les tests Python ne sont pas des preuves Lean.
- Formaliser le gel pour les deux populations historiques, les budgets effectifs de variation de support et le transfert du signe après gel. Le théorème compact_frozen_energy exige une population fixe, pas un h_N variable.
- Instancier le théorème reflected_energy_of_prachar avec scaledWeight et sa constante de Lipschitz, puis assembler la rareté locale et BSG–Sanders. Ce lot ne le fait pas.
- Formaliser les conversions asymptotiques de la coupure, des largeurs entières et du budget AP (voir C2f/C3b). Le chiffre L^51 n'est donc pas encore vérifié par Lean.
- Décharger PracharReducedPrefix à partir de GRH si possible. Le programme global reste sous PrimitiveGRH ET PracharReducedPrefix tant que ce raccord manque. Rien dans ce lot n'établit Goldbach binaire.

Les tests exacts contrôlent des identités finies sur entiers et fractions ; les tests en flottants vérifient séparément des exemples de DFT. Aucun test ne démontre GRH ni ne remplace le noyau.
