> **Mise à jour du 11/12/2026 (contre-audit).** Compilé. Les 16 déclarations n'utilisent que les axiomes standards (aucun `sorryAx`). leanchecker renvoie 0 sur les trois modules. Le build passe (18 494 tâches). Les 37 Check antérieurs ont été rejoués : 526 déclarations, toutes conformes. La sortie Python est identique (26 001 contrôles). Trois corrections de preuve, **aucun énoncé modifié**. **Énoncé certifié** : `PrimitiveGRH → PracharIntegralRestricted → BSGTwoSet → SandersProperGAP → QuantitativeTarget singularSeries`. Les interfaces ont été recoupées avec Zhao 7.13.7 et Sanders 11.3, et `PrimitiveGRH` porte bien sur `LFunction`, pas sur `LSeries` : l'hypothèse n'est pas vide. Total certifié : 567. Pour T265-E, le théorème des nombres premiers est disponible dans la révision Mathlib épinglée (`Chebyshev.tendsto_theta_div_atTop`).

# T265-B2 + D2 — published structural inputs

Status: candidate, not compiled here. Baseline T265-D1 audited (551 declarations).
No published theorem is asserted as a Lean axiom.

## Sources and scope

- Yufei Zhao, Graph Theory and Additive Combinatorics, MIT lecture notes §7.13,
  Theorem 7.13.7, printed p. 265, proof of implication to 7.13.6 p. 266.
  https://live.ocw.mit.edu/courses/18-225-graph-theory-and-additive-combinatorics-fall-2023/mit18_225_f23_lec22-25.pdf
  Modern textbook statement, not original Balog–Szemerédi or Gowers paper.
- Tom Sanders, On the Bogolyubov–Ruzsa lemma, Analysis & PDE 5 (2012),
  627–655, Theorem 11.3, p. 649; symmetric coordinate convention p. 648.
  https://msp.org/apde/2012/5-3/apde-v5-n3-p05-p.pdf
  Both statements were inspected on page images.
- Goldston–Yıldırım, Canadian J. Math. 50 (1998), (1.1)–(1.4),
  https://doi.org/10.4153/CJM-1998-031-9 ; primary Prachar 1974 not inspected.
- Mathlib pinned revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
  Mathlib/Combinatorics/Additive/PluenneckeRuzsa.lean, Ruzsa sum triangle.

## BSG
For finite integer sets A,B with |A|,|B| <= n and E(A,B) >= n^3/K,
the two-set theorem gives U subset A, V subset B, each of size at least
n/K^c and |U+V| <= K^c n. K>=2 absorbs multiplicative absolute constants
and rounds the exponent up to an integer. n>0 excludes vacuity.
E(A,B)=sum_s r_AB(s)^2, since both sides count equal-sum ordered quadruples.
The paper equivalence to quadruple count is explained here; Lean uses
the representation-count expression, with an exact candidate bridge
to the historical finite energy (no truncation, because all sums < P).
With t=K^c, Ruzsa gives |U+U| |V| <= |U+V|^2 <= t^2 n^2.
Since n <= t|V|, |U+U| <= t^3 n <= t^4 |U|. Take b=4c.
The two-set interface is external; the implication is a candidate.

## Sanders
For A,S nonempty in Z with |A+S| <= K min(|A|,|S|), the published theorem
gives a proper symmetric coset progression in (A-A)+(S-S).
A finite subgroup of Z is trivial; thus its parameters are integer steps
v_i and radii r_i, with signed coordinates -r_i..r_i.
Set ell=log(2K). The rank is <= C ell^4 and the size is >=
exp(-C ell^4 log(2ell)) |A+S|, enlarging the two constants to one.
The Lean interface keeps the two-set version and injectivity of the box.
Positive-radius axes have nonzero step by properness (candidate proof).
Take S=A and M=1+max radius, or M=q=1 for all radii zero (including d=0).
The axis with largest radius has positive step q=|v_i| after sign choice.
Its first M nonnegative multiples lie in the symmetric GAP.
The size is <= product(2r_i+1) <= (2M)^d, even without properness.
Since |A+A|>=|A|, taking logs of the lower and upper estimates yields
log|A| <= C ell^4 log(2ell) + d(log 2+log M)
       <= 2C ell^4 (log M+log(2ell)).
Here ell>=1 for K>=2. The identity (A-A)+(A-A)=2A-2A uses
ordinary iterated sumsets. This is exactly SandersDirection.

## D2
New interfaces only quantify over q<=h<=X. In reduced_prefix_of_restricted,
h=qJ, J>=1, so q<=h; the dyadic second interval has scale 2X.
The original D1 interfaces and proof files are preserved unchanged.
No new hypothesis concerning characters is introduced.

## Final signature
quantitative_of_restricted_published_inputs :
  PrimitiveGRH -> PracharIntegralRestricted -> BSGTwoSet ->
  SandersProperGAP -> QuantitativeTarget singularSeries

This remains a conditional Lean candidate, not a proof of the external
theorems. The implication from GRH alone in ordinary mathematics still
requires independent expert review of the complete argument. No claim
of a proof of binary Goldbach, nor of a priority or record.
T265-E (central prime mass lower bound and inclusion of actual Goldbach
exceptions) has not been addressed in this lot.

## Tests
Exact finite tests compare representation counts, equal-sum quadruples,
Ruzsa and scalar conversion, signed GAP axes (including rank zero and
nonproper boxes), the difference identity, and restricted Prachar domain.
They are not a substitute for Lean kernel verification.
