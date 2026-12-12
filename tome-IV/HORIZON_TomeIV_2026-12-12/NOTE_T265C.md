> **Mise à jour du 11/12/2026 (contre-audit).** Compilé : 6/6 déclarations dans les axiomes standards (aucun `sorryAx`), leanchecker 0 sur les deux modules, build 18 480 tâches, Python 35 000 contrôles exacts à sortie identique. Six corrections de preuve, aucun énoncé modifié. L'une concerne le nom du lemme Mathlib, qui est `isLittleO_log_rpow_atTop` à la racine et non `Real.isLittleO_log_rpow_atTop`. **Énoncé certifié** : `PrimitiveGRH → PracharReducedPrefix → BSGPolynomial → SandersDirection → QuantitativeTarget singularSeries`, sans aucun axiome supplémentaire. Total certifié : 539. Restent ouverts : PracharReducedPrefix (à déduire de GRH, T265-D) et les dérivations de BSG et de Sanders depuis des énoncés fidèles aux articles (T265-B2).

# HORIZON — T265-C : contradiction logarithmique

**Statut : candidat Lean non compilé.** Base : T265-A4 compilé (533 déclarations selon le journal reçu, hors audit). Aucun changement d'énoncé historique. Quatre antécédents explicites : PrimitiveGRH, PracharReducedPrefix (décharge à établir), BSGPolynomial et SandersDirection (conséquences de théorèmes publiés dont le raccord formel reste à établir). La cible est exactement `Horizon.TwoChannels.QuantitativeTarget Horizon.TwoChannels.singularSeries`.

## Preuve sur papier

Fixer A>0 et 0<β<1/5. Prendre a=ceil(A), k=a+5, B=2a+10, J=2a+2, e=4a+2B+1+3J, f=2a+3. Poser L=1+log(6X), t=L^β, c0=1+log 6. T265-A4 donne pour chaque ensemble historique S, |S|^4 ≤ G sqrt(X) L^e E(S), et LocalCap(S,V,Hmax,Q L^f). Les mêmes échelles vérifient X≤2V L^J, Z^4=X, Z≤2Hmax. Les constantes G,Q sont fixes, positives. T265-B1 donne des constantes b≥1, C>0, indépendantes de X.

Supposons |S|>sqrt(X) exp(-t). Choisir K=floor(G L^e exp(t))+2. Alors K≥2, G sqrt(X)L^e≤K|S|, donc l'entrée énergétique BSG est satisfaite. Comme L,t≥1 et log L≤t éventuellement, K≤(G+2)L^e exp(t) et log K≤cK t, cK=G+e+3.

Le sous-ensemble A' de BSG satisfait |S|≤K^b|A'|, |A'+A'|≤K^b|A'|. En prenant les logarithmes, log |A'|≥(L-c0)/2-t-b cK t. Pour L assez grand, ceci est >L/4. Sanders donne une direction q,M, avec ell=log(2K^b)>0 et log|A'|≤C ell^4(log M+log(2ell)).

Poser Q0=max(1,Q), Θ=(K^b)^10(Q0 L^f)^2≥1, h=floor Θ+1. Ainsi Θ<h≤2Θ, sqrt(h)>(K^b)^5 Q L^f. De plus log h≤cH t avec cH=2+10 b cK+2Q0+2f. La borne log Hmax≥(L-c0)/4-log 2 donne h≤Hmax si L est assez grand.

Si M>5L^J h, alors M>1, h≤M et 4L^J h≤M-1, d'où 2Xh≤V(M-1). Le théorème certifié direction_local_obstruction, appliqué avec K^b, donne sqrt(h)≤(K^b)^5 Q L^f, contradiction. Donc M≤5L^J h, log M≤cM t avec cM=5+J+cH. De même ell≤cE t, cE=2+b cK; log(2ell)≤2ell. Sanders impose donc log|A'|≤C cE^4(cM+2cE)t^5.

La constante unique growthConst du module est 1+4(c0+1+b cK)+4(cH+c0+2)+4 C cE^4(cM+2cE). La condition growthConst*t^5<L suffit pour les trois comparaisons : log|A'|>L/4, h≤Hmax et log|A'|<L/4. Elle est éventuelle, car t^5=L^(5β) et L^(1-5β) tend vers +∞. Le contrôle log L≤t est l'autre ingrédient, via Real.isLittleO_log_rpow_atTop.

Ainsi pour chaque canal |S|≤sqrt(X)exp(-L^β)≤sqrt(X)exp(-(log X)^β). Le lemme historique badBoth_card_le donne la cible avec constante 2 après un seuil dépendant des paramètres et des témoins des hypothèses. Ce résultat sur papier ne donne ni un seuil utile ni une résolution de Goldbach. Le cas β=1/5 n'est pas traité.

## Formalisation candidate

HorizonFinalGrowth : forbidden_length, doubling_parameter, eventually_growth.
HorizonQuantitativeTarget : growth_const_bounds, exclude_large_set, quantitativeTarget_of_inputs.
Cinq définitions scalaires auxiliaires. Le dernier théorème vise exactement la proposition historique. Le code n'est pas vérifié par le noyau dans cet environnement. Les deux interfaces structurelles demeurent des hypothèses de type Prop. La preuve de Prachar à partir de GRH et le raccord des interfaces aux énoncés publiés restent hors de ce lot.

## Références API

Révision Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 : Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean (tendsto_rpow_atTop est à la racine ; Real.isLittleO_log_rpow_atTop est dans Real), Mathlib/Analysis/SpecialFunctions/Log/Basic.lean (log_sqrt, log_pow, log_lt_log).

Tests : uniquement des régressions exactes sur les inégalités arithmétiques, certaines avec des logarithmes de substitution. Aucun test ne valide une hypothèse analytique ou une preuve Lean.
