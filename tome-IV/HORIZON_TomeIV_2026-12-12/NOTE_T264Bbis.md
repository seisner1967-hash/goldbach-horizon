> **Mise à jour du 11/12/2026 (contre-audit)** : les trois modules compilent avec Lean 4.36.0 et Mathlib fc4f59e5. HorizonFareyBins passe tel quel ; deux corrections de forme ailleurs (nom qualifié `FourierTransform.fourier_fourierInv_eq`, deux `dsimp only` sans effet supprimés), sans changement d'énoncé (`CORRECTIONS_T264Bbis.patch`). `lake build`, `leanchecker` sur les trois modules et `#print axioms` passent (19 déclarations, axiomes standards uniquement). Total certifié : 216 déclarations (+ corollaire d'audit). Les sections A, B et D restent sur papier pour leurs raccords (représentants signés, Jordan, reste exponentiel), relues et jugées correctes. Journal : `COMPILATION_T264Bbis.txt`.

# T264-B bis — Cases de Farey, séries géométriques et transfert de Schwartz

## Statut
Base T264-B compilée : 197 déclarations (+ corollaire d'audit), selon COMPILATION_T264B.txt.
Nouveau lot : 19 déclarations candidates, dans HorizonFareyBins (8), HorizonDampedModel (5),
HorizonSchwartzTransfer (6). Pas de Lean/Lake dans l'environnement auteur : aucune
nouvelle déclaration n'est certifiée ici. Le fichier amont est inchangé.

## A. Cases, sans classement des distances
Pour X>=256, D>=1, 4D<=sqrt X, prendre une approximation réduite
alpha=a/q+b, 1<=q<=sqrt X, |b|<=2/(q sqrt X), modulo les entiers.
Pour t=u/d fraction réduite (d<=D), hors résonance a/q+t entier, on a
pour tout entier k |a/q+t-k|>=1/(dq). L'inégalité triangulaire donne
rho=dist(alpha+t,Z)>=1/(2dq)>=1/(2Dq).
Deux fréquences distinctes modulo 1 sont séparées d'au moins 1/D^2.
Représenter alpha+t modulo 1 dans (-1/2,1/2], définir side par le signe,
rho par la valeur absolue. Dans chaque côté, |rho_i-rho_j|>=1/D^2.
La case floor(D^2 rho) est injective sur ce côté. Case zéro : inverse <=2Dq.
Case j>=1 : inverse <=D^2/j. Le lemme générique twoSides_reciprocal_le
prend Q=M=D^2 et U=2Dq, ce qui donne

  sum_{hors resonance} 1/rho <= 4Dq + 2D^2(1+log(D^2)).

Le raccord aux représentants signés effectifs de fullPairs n'est pas encore codé.
Les lemmes cross_gap et gap_stable donnent les ingrédients scalaires de ce raccord.

## B. Noyau : une simplification supplémentaire
Si |z|=1 et 0<=r<=1, l'inégalité triangulaire donne
  |1-z| <= |1-rz| + 1-r <= 2|1-rz|.
C'est damped_chord_le. Avec z=e(t), |1-e(t)|=2|sin(pi t)|>=4 dist(t,Z)
par Jordan. Ainsi |1-r e(t)|>=2 rho. Le raccord trigonométrique à rho reste à coder.
Le poids |mu(d)/phi(d)|<=1 ne nécessite que moebius_sq_le_one_real et phi(d)>=1.
L'ensemble des termes hors résonance est donc majoré par
  2Dq + D^2(1+log(D^2)).

## C. Expansion exacte (nouveau module candidat)
fullModel_damped_hasSum et fullModel_damped_tsum donnent, pour |r|<1,
  sum_{n>=0} F_D(n) r^n e(n alpha)
    = sum_{(d,u) in fullPairs D} mu(d)/phi(d) / (1-r e(alpha+u/d)).
Le résultat est une identité HasSum, pas un passage asymptotique ni une
hypothèse. Il provient de fullModel_expansion et des séries géométriques.
Prendre r=exp(-1/X). Pour q<=D la résonance est unique, coefficient mu(q)/phi(q).
Pour q>D aucun terme résonant. Ce dernier cas est traité par minor_profile_log.

## D. Raccord résonant (papier)
Pour z=1/X-2 pi i b, on a |z|<=1 et z!=0.
La série exponentielle donne |1-exp(-z)-z| <= (e-2)|z|^2.
Donc |1-exp(-z)| >= (3-e)|z|, et
  |1/(1-exp(-z))-1/z| <= (e-2)/(3-e).
Ceci évite d'utiliser la prolongation analytique de la différence.
La preuve Lean de ce reste exponentiel est encore à écrire, ainsi que
l'identification exacte des résonances dans fullPairs.

En combinant A–D, rational_arc_log_error et minor_profile_log, on obtient sur papier
  sup_alpha |R_X(alpha)| <= C X^(3/4)(1+log X)
    + O(X(1+log X)/D + D sqrt X + D^2(1+log D) + 1).
La constante est absolue pour X>=256 et 4D<=sqrt X, GRH primitive étant l'antécédent
analytique. D=floor(X^(1/4)/(log X)^B), B>=0 fixé, donne
  sup_alpha |R_X(alpha)| <<_B X^(3/4)(1+log X)^(B+1).
L'approximation rationnelle réduite, l'assemblage de cette borne avec
HorizonLogArcs et les simplifications scalaires ne sont pas encore en Lean.

## E. Transfert de Schwartz (nouveau module candidat)
Pour g lisse de support compact, choisir psi = FourierInv(g.toSchwartzMap).
Alors Fourier(psi)=g, psi integrable. Le module générique utilise la convention
Fourier(psi)(u)=int psi(t)e(-tu)dt. Pour a absolument sommable,
  sum_n a(n)e(n alpha) g(n/X)
    = int psi(t) twistSeries(a,alpha-t/X) dt.
Le signe moins est essentiel (psi est Fourier inverse de g). En substituant
eta=-t, on retrouve exactement la formule de T264-B avec ghat(eta) et alpha+eta/X.
Fubini est justifié par sum_n int |a(n) psi(t)|dt < infinity.
compact_transfer quantifie K AVANT a, X, C : K=int |psi| dépend seulement de g.

Pour HORIZON prendre g(u)=exp(u) W(u), a(n)=(Lambda(n)-F_D(n))*exp(-n/X),
X>0. W peut être ContDiffBump de centre 5/6, rIn=1/2, rOut=13/24 : plateau
[1/3,4/3], support fermé dans [7/24,33/24] inclus dans (1/4,3/2).
Le choix de ce bump, sa constante lipschitzienne, la sommabilité absolue du
résidu amorti (Lambda<=log n<=n, F_D borné pour D fixé), et la substitution
finale dans le théorème générique restent à formaliser. Aucune hypothèse analytique
nouvelle n'est nécessaire pour ces étapes.

Sources Mathlib à la révision fc4f59e5 : Algebra/Order/Floor/Semiring.lean,
Analysis/Distribution/SchwartzSpace/Basic.lean et Fourier.lean,
Analysis/Fourier/FourierTransform.lean,
NumberTheory/LSeries/WienerIkehara.lean (modèle de l'échange intégrale–tsum et
construction d'un multiplicateur ; auteurs PrimeNumberTheoremAnd, Apache-2.0).

## F. Tests
307182 contrôles : 303042 exacts (Fraction), 4140 en flottants.
Le test de transfert utilise une gaussienne translatée, non paire, pour vérifier
le signe de la transformée. Ce n'est pas un test du support compact de W.
Les essais de résonance et de noyau sont numériques, pas des certificats
par intervalles. Ils ne vérifient ni GRH ni la borne de von Mangoldt.

## G. Obligations suivantes
T264-B ter : représentants signés de fullPairs, identification résonante,
reste de l'exponentielle, approximation rationnelle réduite, raccord à LogArcs,
choix du bump et instanciation de compact_transfer. Puis T264-C (termes principaux
P/Q), T264-D (moment d'ordre 4), T265 (BSG–Sanders, gel, asymptotique et décharge).
Le théorème global sous GRH et a fortiori Goldbach universel ne sont pas
certifiés par cette livraison.
