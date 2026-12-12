> **Mise à jour du 11/12/2026 (contre-audit).** Compilé : 15/15 déclarations dans les axiomes standards (aucun `sorryAx`), leanchecker 0 sur les deux modules, build 18 466 tâches, Python 32 500 contrôles exacts à sortie identique. Huit corrections de preuve, aucun énoncé modifié : une décomposition fausse par `gcongr`, deux échecs de `nlinarith` sur des termes égaux mais écrits différemment, trois `gcongr` laissant des buts du type `4 ≤ 6`, un `rw` appliqué au mauvais membre. Total certifié : 525. Corollaire d'audit `eventually_main_cutoff` (T265A3Audit.lean) : la coupure de T265-A2 satisfait toutes les hypothèses de `eventually_main`, qui n'est donc pas vide. Sous PrimitiveGRH, le terme principal est fermé asymptotiquement avec un D commun aux deux branches.

# T265-A3 — uniform conversion of the historical main term

**Status:** candidate, not compiled or kernel-checked in this environment. Base: T265-A2 compile, 510 declarations according to its compilation journal (audit corollaries excluded). Mathlib remains pinned. All statements use explicit hypotheses, not axioms.

## Sharp rows

Let L=1+log(6X), k a fixed nonnegative integer, and H(Y)=max(1,floor(Y/L^k)). Then for Y≥1, 1≤H≤Y and Y/(2L^k)≤H≤Y/L^k+1. No lower-scale assumption is needed for this rounding.

For 1≤d≤X and 1≤Y≤2X, the logs in sharpAPBudget obey log d≤L, 1+log Y≤L, log(d(2+Y))+2≤4L, log(2Y)≤L. On both historical channels log l≥L/6 once L≤2log X. Indeed N≤l³ for l=ceil(N/3), N≥4; and for the semiprime row p³>N, l≥p. All of these comparisons are independent of d.

Let I=∫decayKernel≥0 and R(C,U)=192 U I(1/log 2+4C)+12/log 2+72. The badMass bound gives badMass≤sqrt(Y)L²/log 2, and the inverse width ratio is ≤2L^k. The proper power term is ≤sqrt(Y)L²/log 2. Dividing by log l≥L/6 yields

primeAPError ≤ R(C,U) sqrt(Y) L^(k+1) + 24Y/(dL^k).

The 72 absorbs the bounded edge term. We choose a floor with max(1,...) rather than a ceiling; this costs a factor 2 on the inverse width and leaves the same exponents.

## Aggregation

The historical semiOuter lies in [1,floor sqrt N] since p≤semiUpper(N,p). With Z⁴=X, N≤2X, ∑ floor(N/p)≤N(1+log N)≤2XL by the existing harmonic_budget. The cardinal is at most 2Z². Cauchy–Schwarz gives (∑ sqrt(floor(N/p)))²≤4Z⁶L≤4Z⁶L². Thus both channels obey the same uniform bound

channelAPError ≤ U_X+V_X/d, U_X=2R(C,U)Z³L^(k+2), V_X=48XL/L^k.

No additional analytic hypothesis occurs. In particular, this is valid even for an empty semiOuter.

## Main-term threshold

If D L^B≤Z and 1+log D≤L, then the existing logBudget is bounded by

exp(6) [2R X L^(k+4)/L^B + 48 X L^4/L^k].

For k≥A+5, B≥A+k+5, this is ≤ Cmain X/L^(A+1), where Cmain=exp(6)(2R+48). The condition L≥12Cmain suffices for a budget ≤lambda/12, lambda=X/L^A. With A=3,k=9,B=19 the two AP contributions in fact have orders XL^-6 and XL^-5.

For the singular term take eps=1/16, W=X^(1/16), W⁴=Z. Using Z≤2DL^B, one has W²≤2 sqrt(D)L^B and N^(1/16)≤2W. Hence the singular ratio is at most 4K L^B/W. With mass≤MX/L, the sufficient criterion (48MK)^16 L^(16(A+B))≤X gives a budget ≤lambda/12. This bound is deliberately weaker than the asymptotically sharper tail in earlier notes, but suffices. The proper powers cost ≤(2/log 2)Z²L²; (24/log 2)² L^(2(A+2))≤X ensures ≤lambda/12. Both criteria follow eventually from the certified eventually_logScale.

The candidate eventually_main chooses the GRH constants before X and quantifies over every admissible D,Z, every channel and every even N in [X,2X]. It concludes the historical norm difference is ≤lambda/4. It combines eventual_mass, eventual_tail_defect, and the explicit main conversion, with no Prachar or structural hypothesis. The additional conditions on D are already obtainable from eventually_fourth_cutoff (the upper rounding inequality follows from Nat.floor_le).

## Next

The user-proposed Scales X record still needs to be built: cube root T, H=floor(X/L^J), V=min(H,X/200), Hmax=floor Z and all eventual conditions, including gel. Then instantiate the global and local inequalities using the same cutoff. Remaining: BSG/Sanders article-level interfaces, the asymptotic contradiction, and the Prachar discharge. No claim of a Goldbach proof. Lean and Lake are absent here; all 15 new declarations require compilation and a kernel audit. Exact tests are scalar checks, using rational substitutions for logs and constants, not proofs of the analytic inputs.
