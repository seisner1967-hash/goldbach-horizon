> **Mise à jour du 11/12/2026 (contre-audit).** Compilé : 8/8 déclarations dans les axiomes standards (aucun `sorryAx`), leanchecker 0 sur les deux modules, build 18 474 tâches, Python 32 000 contrôles exacts à sortie identique. Deux corrections dans `HorizonCommonScales` (ordre des facteurs dans `auxiliary_scales` ; indentation de l'instance de structure, mise en page seulement), aucun énoncé modifié. Total certifié : 533. `eventually_historical_bounds` porte bien sur les ensembles `bad` historiques, avec la puissance réelle (log X)^A. Les branches analytiques globale et locale sont assemblées sous PrimitiveGRH et PracharReducedPrefix.

# HORIZON — T265-A4
## Échelles communes et assemblage analytique

**Statut : candidat Lean non compilé ici.** Les résultats ci-dessous sont
les énoncés visés par les nouvelles preuves, non des certifications.
Base : audit T265-A3 (525 déclarations). Aucun changement des anciens énoncés.

### 1. Paramètres
L=1+log(6X), Z^4=X, Z>=1, D=floor(Z/L^B),
T=floor(X^(1/3)), H=floor(X/L^J), V=min(H,floor(X/200)), Hmax=floor(Z).
Marges k>=A+5, B>=A+k+5, J>=2A+2 (A entier).
On reprend les deux lemmes sources de eventually_main_cutoff, car ce
corollaire ne conserve pas D*L^B<=Z et Z<=2D*L^B dans sa conclusion.

### 2. Échelles auxiliaires
Le critère 8 L^(3J)<=X et L>=200 est éventuel par eventually_logScale
et eventually_log_large. Pour Y=X^(1/3), il entraîne L^J<=Y.
T<=Y<=2T par floor_half, donc T^3<=X<=8T^3 et T^2 L^J<=X.
H<=X/L^J<=2H ; 200H<=X puisque J>=1 et L>=200. Ainsi V=H
éventuellement, ce qui est plus fort que le simple budget de diamètre.
Hmax<=Z<=2Hmax. Ces minorations sont conservées pour la direction de
Sanders, qui doit avoir longueur et diamètre admissibles.
On utilise le gel certifié de A2, avec le critère conservateur L>=608G.
La coupure, la queue rationnelle et hmain sont celles de A2/A3.
La structure Scales contient toutes ces propriétés, le terme principal
uniforme pour les deux canaux et le budget de gel.

### 3. Assemblage fini et éventuel
Pour tout S inclus dans [X,2X], composé d'entiers pairs avec
|residual|>=X/L^A, grid_moving_energy et localCap_explicit s'appliquent
avec les mêmes échelles. Les constantes C,K (GRH) et C',c (Prachar)
sont choisies avant X. Par A2, poser U=K(C+7+2e^6),
G0=6912 energyConstant massConstant^2 U^2,
Q0=8 reflectionConstant(C',3/log 2,c) massConstant.
On choisit G=G0+1 et Q=Q0+1, positifs même en cas de dégénérescence.
Les bornes visées sont

    |S|^4 <= G sqrt(X) L^(4A+2B+1+3J) E_{4X+1}(S),
    LocalCap S V Hmax (Q L^(2A+3)).

L'énergie est l'énergie historique discrète, sans repliement car les sommes
sont <=4X. eventually_mass est intersecté pour chacun des deux canaux.
Le filtre final fournit une seule structure Scales pour les deux canaux,
indépendamment du sous-ensemble S.

### 4. Seuil historique
Pour A réel non négatif, choisir a entier avec A<=a. Pour log X>=1,
(log X)^A <= (1+log(6X))^a. Donc le seuil X/L^a est plus faible que
le seuil historique X/(log X)^A. Les deux ensembles `bad` historiques
satisfont Admissible. eventually_historical_bounds donne directement
les deux inégalités sur ces ensembles, avec l'exposant entier a.

### 5. Reste à prouver
T265-C : si S est trop grand, choisir K=ceil(G sqrt X L^e/|S|)+2,
obtenir log K=O(L^beta), appliquer structural_direction. La perte de BSG
est explicitement K^b. Sanders donne log M >> L^(1-4beta). Choisir h
sous-polynomial, assez grand pour contredire sqrt(h)<=K^(5b) Q L^(2a+3),
mais h<=Hmax et 2Xh<=V(M-1). Les minorations de V et Hmax sont
maintenant disponibles dans Scales. Il reste à formaliser ces asymptotiques
et l'union des deux ensembles historiques. Le cas beta=1/5 est exclu.
BSG et Sanders restent des interfaces de théorèmes publiés non déchargées ;
PracharReducedPrefix reste une estimation à décharger sous GRH si possible.
Aucune preuve de Goldbach binaire, aucun seuil numérique effectif revendiqué.
