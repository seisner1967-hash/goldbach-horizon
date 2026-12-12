> **Mise à jour du 11/12/2026 (contre-audit)** : les trois modules compilent avec Lean 4.36.0 et Mathlib fc4f59e5 après des corrections toutes internes aux preuves (`CORRECTIONS_T264C2b.patch`), sans changement d'énoncé. `lake build`, `leanchecker` sur les trois modules et `#print axioms` passent (27 déclarations, axiomes standards uniquement). Total certifié : 309 déclarations (+ corollaire d'audit). `smooth_character_window` est certifié avec PrimitiveGRH pour seul antécédent analytique ; le budget M(g) reste explicite. Journal : `COMPILATION_T264C2b.txt`.

# T264-C2b — Direct smooth transitions and nonprincipal character estimates

Status: 282 historical declarations (+ audit corollary) according to COMPILATION_T264C2a.txt. This delivery adds 27 **candidate** theorems (13+9+5), not compiled here. No new axiom. The actual uniform derivative bound and the last finite arithmetic assembly are paper results, not new certified Lean statements. PrimitiveGRH and PracharReducedPrefix remain separate antecedents of the intended synthesis.

## 1. Simplification of C2a: direct smooth window

Use the fixed Mathlib `Real.smoothTransition` s, smooth, monotone, zero for x≤0 and one for x≥1. For 0≤a≤b≤1, 0<δ≤1, put G(u)=s((u-a+δ)/δ)s((b+δ-u)/δ). G=1 on [a,b], zero outside (a-δ,b+δ), 0≤G≤1. This majorizes the closed interval indicator (including a=b), and the difference is supported in the two outer transition strips. For an inverted/empty interval use the zero weight instead. No convolution is needed. Let g(u)=e^u G(u). It is smooth with support in [-1,2]. It has a Schwartz inverse ψ by the previously certified inversion result. This weight is used only for proving distribution, not for replacing the fixed W of the two spectral branches.

For j=0,1,2,3, s^(j) is bounded uniformly on R: for j=0 use 0≤s≤1; for j≥1 the derivative vanishes outside [0,1] because s is constant there, and is continuous on that compact interval. Derivatives of s((u-a+δ)/δ) are δ^{-j}s^(j)(...), and of the other factor (-δ^{-1})^j s^(j)(...). By Leibniz and the support in [-1,2], for j≤3, |g^(j)(u)|≤C_j δ^{-j}, with fixed C_j independent of a,b,δ. In particular

    M(g) = ∫|g| + (2π)^(-3) ∫|g'''| ≤ C δ^(-3).

This uniform bound is a paper proof; the new module proves candidate lemmas for smoothness, support, and integrability of all derivatives, but does not yet formalize the uniform derivative bound via the chain and product rules. One can sharpen δ^{-3} to δ^{-2} by using the supports of the differentiated transition factors, but it is unnecessary.

## 2. Fourier transfer without frequency splitting in the integral

Mathlib pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 contains `Real.one_add_pow_mul_norm_fourier_le` (Analysis/Fourier/FourierTransformDeriv.lean, n=3). This gives directly (1+|t|³)|ψ(t)|≤M(g), via ψ(t)=Fourier(g)(-t). It follows from the elementary identity 4(1+x³)-(1+x)³=3(x-1)²(x+1) that

    (1+|t|)|ψ(t)| ≤ 4 M(g)/(1+|t|)^2.

The right side is integrable by Mathlib `integrable_one_add_norm` (JapaneseBracket). Its integral is 8M(g), since ∫(1+|t|)^(-2)=2. The latter evaluation need not be formalized: the candidate leaves the fixed finite integral in the bound. `linear_envelope_transfer` proves the transfer for a twist bounded by A(1+|t|); the proof uses the certified C2a envelope lemma. `compact_derivatives_integrable` constructs iterated derivatives in Schwartz space using `SchwartzMap.derivCLM`. The precise Lean `inverse_cubic_decay` statement accepts derivative integrability explicitly; it is supplied by this latter candidate at the call site.

## 3. Character envelope under primitive GRH

For q≥1, χ modulo q nonprincipal, Y≥1 and t real, set a_n=χ(n)Λ(n)e^{-n/Y}, z=(1+2πit)/Y. The twisted series at frequency -t/Y equals upstream `smoothedTwist χ z`. The series is absolutely summable by |χ|≤1 and `mangoldtWeight_summable`.

For |z|≤1, primitive_smoothedTwist_bound and the certified nonprincipal_sequence_bound give

    |Σ a_n e(-nt/Y)| ≤ badMass(q,Y) + C |z|^(-1/2) T [log(q(2+T))+2], T=|z|/Re z.

This uses no bound for the principal character: the inducing primitive character of a nonprincipal character is nonprincipal. For the uniform linear envelope, use |z|≥1/Y so |z|^(-1/2)≤√Y; also T≤1+2π|t|≤J(1+|t|), J=1+2π, and T≤Y in the unit disk. Thus the above is ≤ (badMass+CJ√Y[log(q(2+Y))+2])(1+|t|).

For |z|>1, the inequality Y<1+2π|t| follows from |z|≤(1+2π|t|)/Y. We do not apply the upstream analytic bound beyond its stated domain. Instead the unconditional Chebyshev estimate gives

    Σ Λ(n)e^{-n/Y} ≤ C_ch (Y+1), C_ch=log4+4.

To see it, r=e^{-1/Y}, Σ_{k≤n} Λ(k)≤C_ch(n+1); multiply by r^n, sum, exchange the nonnegative sums, then multiply by 1-r. The result is C_ch/(1-r)≤C_ch(Y+1), since e^{1/Y}≥1+1/Y. The Lean candidate dampedMass_le adapts the geometric convolution method of upstream badMass_bound with Chebyshev in place of its prefix bound. Then trivial domination is ≤2C_ch J(1+|t|). Since √Y≥1 and log(q(2+Y))+2≥1, the two frequency regions give a common envelope with K=J(C+2C_ch):

    |Σ a_n e(-nt/Y)| ≤ A(q,Y)(1+|t|),
    A(q,Y)=badMass(q,Y)+K√Y[log(q(2+Y))+2].

The new `smooth_character_window` combines this and the Fourier transfer, after cancellation of the exponential, with no hypothesis on primes beyond PrimitiveGRH. Its conclusion has the explicit derivative budget M(g). Under the paper bound of §1, and Y≥√X, Y≤2X, q≤D≤X^{1/4}, δ=L^{-K0}, this is O(√Y L^{3K0+2}) uniformly in the window and q. Use K0 for the lissage exponent to avoid confusing it with the envelope constant.

## 4. Exact centering and passage to unweighted primes

For any finite universe S, real weights w(n), unit b modulo q, orthogonality gives φ(q) times the weighted class count = Σ_χ χ(b^{-1}) Σ_{n∈S} χ(n)w(n). The principal twist equals the reduced total weight exactly. Hence the centered discrepancy is at most a uniform nonprincipal bound; no main term for χ=1 is invoked. The three candidate finite character declarations use `DirichletCharacter.sum_char_inv_mul_char_eq` and `MulChar.one_apply`. The smoothed infinite sum is in fact finite by the support; the explicit link to this finite universe is not yet implemented in Lean. For q=1 the centered discrepancy is identically zero.

Remove proper prime powers as in C2a; their total mass on [0,2Y] is O(√Y log²(2Y)). Then the two outer strips contain O(δY/q+1) integers each in any fixed residue class. Their von Mangoldt or prime theta weight is at most log(2Y) per integer, and centering costs at most twice the uniform class error. Bounds hold for all initial subintervals of I⊂[√Y,Y]. The new finite Abel theorem `abel_monotone_le` bounds a weighted sum of z_j by B w(0) when all prefix sums have norm ≤B and w is nonnegative decreasing: total variation including the terminal weight is w(0). Apply to w=1/log n; its cost is ≤2/log Y (Y≥4). Thus on paper

    |π(I;q,b)-π_q(I)/φ(q)| ≪ √Y L^{3K0+2} + δY/q + 1.     (C2b*)

This is less sharp in the log exponent than the convolution route of C2a but entirely adequate. It does not require the classical sharp-cutoff explicit formula. The remaining Lean obligations are the uniform derivative budget and the finite-window specialization, prime defect and Abel specialization; no new hypothesis of prime distribution is being introduced.

## 5. Parameter budget with the deliberately coarser estimate

Sum C2b* over the smaller prime p of each rough semiprime, with Y=N/p, as in C2a. The resulting error for either channel is U+V/d, U≪X^{3/4} L^{3K0+2}, V≪δXL. All moduli d≤D are coprime to both factors for large X. The two arithmetic row budgets remain Σ w_d≪D L², Σ w_d/d≪L³. The resulting model error is

    O(X L^{3K0+4-B} + X L^{4-K0}),
    δ=L^{-K0}, D=floor(X^{1/4} L^{-B}).

Choose K0>A+5, B>A+3K0+6 (the B of C2a must be increased). This keeps the same exponent 1/4, costs only log powers, and gives o(X/L^A). The fixed compact weight used in T263 and T264-B is unchanged. The larger B increases the global log loss, but it is fixed in X and does not affect the later subexponential comparisons. The semiprime aggregation and the two arithmetic row sums still require Lean formalization.

## 6. C3 check: finite Euler product is not the infinite series

Read the pinned upstream source, lines 3627–3666. `GoldbachDensity.truncatedSingular n P` is the sum indexed by squarefree prime subsets of product ≤P. `truncated_singular_error` bounds the difference with the *finite* Euler product, for n>0,P>0, by C_ε n^ε/√P. A direct separate tail bound for the primes p>P is needed to compare with the full singular series: factors for p∤N differ from one by O(p^{-2}), summing O(1/P); for p|N the deviation is O(1/p), and the number of such primes >P is at most log N/log P, giving O(log N/(P log P)). At our D, the total tends to zero polynomially (and multiplying by the finite product bounded e.g. by a small power of N is harmless). Positivity uses the full series or `singular_product_lower`, not `truncated_singular_positive` which assumes n≤P^4. The bridge between the real and complex truncatedSingular definitions must be formalized. No C3 theorem is included in this delivery.

## 7. Audit perimeter

27 candidate declarations in HorizonSmoothWindow (13), HorizonCharacterEnvelope (9), HorizonCenteredCharacters (5). The strongest new candidate analytic theorem `smooth_character_window` has PrimitiveGRH as sole analytic antecedent, but its numerical right hand side retains the derivative budget. It is not the sharp-window prime discrepancy (C2b*). The finite centered class bound and monotone Abel are independent of GRH. No compilation here: lean/lake absent. The regression tests exercise finite identities and numerical envelopes only, not the Lean proofs or GRH. Historic files are preserved bytewise except roots in lakefile.toml. See COMPILATION_T264C2a.txt for last certified journal.
