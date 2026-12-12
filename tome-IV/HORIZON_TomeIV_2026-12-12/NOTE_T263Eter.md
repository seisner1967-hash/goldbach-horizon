> **Mise à jour du 11/12/2026 (contre-audit)** : `HorizonDivisorGrowth.lean` compile tel quel avec Lean 4.36.0 et Mathlib fc4f59e5 ; `lake build`, rejeu `leanchecker` et `#print axioms` passent (axiomes standards uniquement). Journal : `COMPILATION_T263Eter.txt`.

# T263-E ter — Croissance des diviseurs et absorption de la queue

Base : Horizon_T263Ebis_compile.zip ; journal de l'audit : 123 théorèmes publics
selon la convention de comptage, hors corollaire d'audit. Aucun rejeu Lean
effectué dans cet environnement (Lean et Lake absents).

## 1. Théorème entier

Pour k≥1, C_k=(k^k)^(2^k). Pour m≥1, τ(m)^k≤C_k m.

Écrivons m=Π p^e, τ(m)=Π(e+1).
L'inégalité e+1≤2^e se prouve par induction.
Si p≥2^k, (e+1)^k≤(2^k)^e≤p^e.
Sinon, e=k t+r, 0≤r<k, donne e+1≤k(t+1)≤k 2^t.
Donc (e+1)^k≤k^k·2^(kt)≤k^k·p^e.
Au plus 2^k premiers distincts sont <2^k. La multiplication conclut.
Pour tout ε>0, choisir k≥1/ε et prendre la racine k-ième :
τ(m)≤C_k^(1/k)m^ε.

## 2. Queue uniforme

L'identité d'Euler certifiée donne m/φ(m)=Σ_{d|m} μ²(d)/φ(d)≤τ(m),
car chaque terme appartient à [0,1]. La borne certifiée de T263-A implique
Δ_m(D)≤τ(m)^2/(D+1) même si D=0.

Forme entière avec valeurs réelles :
((D+1) Δ_m(D))^k ≤ C_(2k) m.
Donc Δ_m(D)≤C_(2k)^(1/k)m^(1/k)/(D+1).

Si m≤X, D=floor(X^(1/4)/(log X)^B), X>1, alors
Δ_m(D) ≤ C_(2k)^(1/k) X^(-1/4+1/k)(log X)^B.
Si T≤X^(1/2−η), 0<η<1/2, choisir k>4/η :
√T Δ_m(D) ≤ C_(2k)^(1/k) X^(−η/4)(log X)^B →0.
La constante est très grande mais indépendante de m, D, T et X.
Les déductions par racines réelles et limites sont démontrées sur papier ;
elles ne sont pas déclarées certifiées par Lean.

## 3. Upstream

Le fichier upstream/GrhGoldbachExceptionDensity.lean a été vérifié
octet par octet par empreintes : SHA256
cdd98688f629374c4635eb35f2ff636c49e0569a23d755d9e511e1027d73a1f4,
blob Git 8ac4a3ee3f52287d227962ad495ee4252213f55e. Concordance avec ORIGIN.txt.
Il importe Mathlib seul. Le théorème GoldbachDensity.primitive_smoothedTwist_bound
quantifie sur q, χ primitive, GRH pour χ, et z avec Re z>0, ‖z‖≤1.
Il est conditionnel à GRH, qui figure dans ses hypothèses.
Le journal amont fourni indique une compilation réussie et uniquement
les axiomes standards. Cette compilation n'a pas été rejouée ici.
Aucun changement du fichier amont ni ajout aux racines Lake.
Il reste à construire rational_error puis l'estimation du modèle
semipremier et l'énergie globale. Ce théorème ne résout pas ces obligations seul.

## 4. Statuts

HorizonDivisorGrowth.lean : sept théorèmes candidats (aucune compilation locale).
Les tests Python portent uniquement sur des identités et inégalités finies,
avec des fractions exactes. Ils ne vérifient pas le noyau Lean ni les limites.
T263-F (Dirichlet, blocs, sommation par parties, comptage local) reste à formaliser.
