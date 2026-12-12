> **Mise à jour du 11/12/2026 (contre-audit)** : les deux modules compilent avec Lean 4.36.0 et Mathlib fc4f59e5 après trois corrections (`CORRECTIONS_T264Bquater.patch`). Le nom `AddCircle.fourier` (inexistant) est remplacé par `fourier`, la constante qu'utilise l'amont : seule correction touchant le texte d'un énoncé (`fourier_phase`), sans en changer le sens. Les deux autres (`le_refl (1 : ℝ)`, argument explicite de `abs_of_nonneg`) sont internes aux preuves. `lake build`, `leanchecker` sur les deux modules et `#print axioms` passent (19 déclarations, axiomes standards uniquement). Total certifié : 263 déclarations (+ corollaire d'audit). `uniform_damped_bound` et `uniform_compact_bound` sont certifiés sous PrimitiveGRH, antécédent explicite. Journal : `COMPILATION_T264Bquater.txt`.

# T264-B quater — raccord spectral global (candidat)

Base : Horizon_T264Bter_compile.zip. Les 244 déclarations (plus corollaire d'audit) sont rapportées certifiées par les journaux historiques. Aucun rejeu Lean nouveau dans cet environnement.

## Énoncé fini

Pour X ≥ 256, D ≥ 1, 4D ≤ √X, sous `PrimitiveGRH` (uniquement caractères primitifs), il existe C > 0 tel que, pour toute fréquence réelle α,

    |Σ (Λ(n) − F_D(n)) exp(−n/X) e(nα)| ≤ B(C,X,D)

avec

    B = C X^(3/4)(1+log X) + 2D√X + D²(1+log D²) + 3 + exp(6)(1+log X)X/D.

La somme va de n=0 à l'infini. L'amortissement est absolument sommable, par `mangoldtWeight_summable` et `fullModel_damped_hasSum` à la fréquence zéro, puis la sommabilité absolue en dimension finie complexe. L'identité de différence des deux séries est licite.

Utiliser `GoldbachDensityCircle.exists_rational_arc_approximation` sur −α avec M=floor(√X). Il donne s=(q,a), 1≤q≤M, a<q, gcd(a,q)=1 et β, −α ≡ β+a/q (mod 1). Prendre b=−β, donc α ≡ b−a/q. |b|≤1/((M+1)q)≤1/(√X q). Le théorème de Mangoldt accepte (q,q−a) : gcd(q−a,q)=1, même lorsque a=0 (nécessairement q=1). Le centre b+(q−a)/q est égal à b−a/q+1. Le modèle de T264-B ter utilise directement s. L'égalité des caractères à lifts égaux modulo 1 est établie via `AddCircle.fourier_coe_apply`. Aucun changement de signe du profil b. Sous 4D≤√X, |b|≤1/(2Dq), et sous X≥256, |b|≤1/8. Les deux bornes d'arc s'appliquent au même `majorProfile X q b`. Par triangle et q≤√X≤X, le budget B en découle.

Appliquer `compact_weight_transfer` à la suite Λ−F_D et au budget B, avec la sommabilité précédente. Il existe K≥0 indépendant de X,D,α tel que

    |Σ (Λ(n)−F_D(n)) W(n/X)e(nα)| ≤ K B(C,X,D).

La série compacte est en réalité finie (W nul pour u≥33/24); la conversion explicite à une DFT finie et les normalisations pour le moment 4 sont à faire dans T264-D. Pour D=floor(X^(1/4)/(log X)^B0), B0≥0 fixé, D≥1 et 4D≤√X pour X suffisamment grand, 1/D≤2 (log X)^B0 / X^(1/4). La majoration O(X^(3/4)(1+log X)^(B0+1)) s'ensuit. Ces conversions asymptotiques ne sont pas codées ici.

## Compatibilité locale

W est C∞, compactement supportée et donc globalement lipschitzienne avec une constante K_W indépendante des échelles. `scaledWeight` vérifie |w_X(n)|≤1, w_X(n)=0 si 4n<X, et

    |w_X(n+q)−w_X(n)| ≤ K_W q/X.

Pour T=2H, 100qT≤X, choisir c=K_W/100 : K_W q/X≤c/T. Les hypothèses de `reflected_energy_of_prachar` sont alors satisfaites pour ce poids, à condition de fournir les autres hypothèses finies (support K, delta, échelles). Cette instanciation finale n'est pas codée ici. La condition analytique Prachar reste distincte de PrimitiveGRH jusqu'au raccord amont de niveau II. Le plateau W=1 sur [1/3,4/3] couvre N−r pour X≤N≤2X et N/3≤r≤2N/3.

## Audit

19 déclarations candidates dans deux nouveaux modules. Les tests rationnels vérifient la géométrie et le support, les tests flottants ne vérifient que l'algèbre des séries finies. Aucun nouveau résultat n'est annoncé certifié. Les signatures exactes de Lean, les casts et les preuves de tactique devront être vérifiés par compilation. Conserver les fichiers historiques, y compris WienerIkehara et upstream, sans modification. Les nouveaux imports sont déclarés explicitement.
