> **Mise à jour du 11/12/2026 (contre-audit).** Compilé : 10/10 déclarations dans les axiomes standards, leanchecker 0, build 18 454 tâches, Python 47 000 contrôles exacts à sortie identique. Une correction de preuve (`log_le_log` dont la borne n'était pas déterminée au moment du cast), aucun énoncé modifié. Total certifié : 498. Corollaire d'audit `eventually_logpow_le` (T265A1Audit.lean) : C·(1+log 6x)ⁿ ≤ x pour x assez grand, via `Real.isLittleO_pow_log_id_atTop`. Avertissement : C₁₈ = (18¹⁸)^(2¹⁸) ≈ 10^(5,9·10⁶), donc le critère de queue n'est satisfait que pour X ≳ 10^(4,7·10⁷). Il est purement asymptotique.

# T265-A1 — Conversions uniformes de la rareté locale

Statut : candidat Lean non compilé dans l'environnement auteur. Base : T265-B1 compilé (488 déclarations hors audit, selon COMPILATION_T265B1.txt). Aucun changement des modules anciens.

## 1. Queue rationnelle, sans puissances réelles

Soit C18 = divisorGrowthConstant 18. Pour h>0, R=floor(sqrt(h)), h^4≤X, qh≤X, on a R≥1, R²≤h, sqrt(h)≤2R, R^8≤X et tout 0<m≤qR satisfait m≤X. Le critère uniforme est C18^8 X^17 ≤ (D+1)^72. En effet

(C18 X R^9)^8 = C18^8 X^8 (R^8)^9 ≤ C18^8 X^17.

On obtient C18 X R^9 ≤ (D+1)^9. Le théorème certifié delta_scaled_pow_le avec k=9 donne ((D+1) delta(m,D) R)^9 ≤ C18 m R^9 ≤ (D+1)^9. Par monotonie des puissances, delta(m,D) ≤ 1/R. Choix δ=1/R, donc Rδ=1.

Pour L=1+log(6X), D=floor(X^(1/4)/L^B), D+1>X^(1/4)/L^B. Le critère est donc satisfait dès que C18^8 L^(72B) ≤ X. Pour B fixé il est éventuel. Cette dernière affirmation reste à formaliser. Les constantes explicites de croissance des diviseurs sont très grandes : aucune portée effective pratique n'est revendiquée.

## 2. Préfixe et défaut des puissances propres

Soit Y=middleScale X = X+floor(X/2)≤2X, D^4≤X, L≥1+log(6X), L≥1. Les quatre échelles sont au plus Y ; celle qui vaut zéro contribue zéro. La somme des quatre termes est au plus 8 C X R L^4. Le défaut certifié est au plus sqrt(3Y) log(3Y)^3/log 2. Avec R²≤X, sqrt(3Y)≤3 sqrt X, d'où R defectEnergy(Y)≤(3/log 2) X L^3≤(3/log 2)X L^4.

Pour F=3/log 2, δ=1/R, les quatre termes de prefixBudget sont majorés par 32 C X R L^4, 4 F X R L^4, 24 X R L^4 et 12 exp(6) X R L^4, respectivement. Dans le dernier terme, 2Y+1+D^4≤6X, 1+log D≤L≤L^4.

Posons P=32C+4F+24+12 exp(6) et Q=64(1+c²)(1+(2π)²)P. Alors reflectionBudget(C,δ,c,X,D,R,h)≤Q h² X R L^4. Ce sont des majorants, non des constantes optimales.

## 3. Budget numérique de LocalCap

Supposons mass(ch,a)≤M X/L, λ=X/L^A. La borne de D3 donne R² h² |B|(λ/2)^2 ≤ Q h² X R L^4 · h mass(ch,a) ≤ Q M h³ X² R L³. Comme h≤2R sqrt(h), le membre de droite est au plus R² h² (8 Q M L^(2A+3) sqrt(h))(λ/2)^2. Donc |B|≤8 Q M L^(2A+3) sqrt(h).

local_numeric_uniform construit explicitement R, δ pour toutes les progressions h≤Hmax, Hmax^4≤X, qh≤V≤X. localCap_explicit applique localCap_of_prachar : le nouveau candidat ne conserve plus la condition existentielle numérique par progression. Restent comme conditions uniformes : 200 V≤X, 1≤D, D^4≤X, tailCriterion X D, T>0, T³≤X, masse dyadique, résidu au seuil, erreur du terme principal ≤λ/4, et budget de gel ≤(λ/4)^2. PracharReducedPrefix reste explicite ; GRH n'est pas utilisée dans ce module pour fournir le terme principal, qui est encore une condition numérique.

## 4. Suite et statut

T265-A2 : masse dyadique, globalBudget, spectralBudget et changement de populations ; puis T265-A3 : sharpAPBudget, largeur H_p, sommes semipremières et terme principal. Conversions éventuelles et contradiction finale à traiter après. BSGPolynomial et SandersDirection restent des interfaces de théorèmes publiés, non prouvées en Lean ; le projet pourra les dériver de formulations plus proches des articles. Aucun des quatre antécédents finaux n'est déchargé ici.

Les tests Python vérifient des inégalités scalaires exactes avec des paramètres rationnels de substitution pour les constantes transcendantales et C18. Ils ne testent ni la preuve générale de la queue, ni Prachar, ni l'élaboration Lean. Les résultats ne sont pas une preuve de Goldbach.
