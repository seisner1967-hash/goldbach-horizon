> **Audit update, 10 Dec 2026**: `HorizonAllStarts.lean` compiles unchanged with Lean 4.36.0 and Mathlib fc4f59e5; `lake build`, `leanchecker` replay and `#print axioms` pass (propext, Classical.choice, Quot.sound only). See `COMPILATION_T263C.txt`. The word "candidate" below refers to the pre-audit state.

# HORIZON — T263-C — Complete stride and periodic tail

Base: the supplied `Horizon_T263B_compile.zip`; its compilation journal reports 54 public statements plus the added audit corollary. All historical files are preserved byte-for-byte except the Lake target list. New Lean proofs are **candidates**, not compiled in this environment.

## 1. Complete stride by energy saturation (unconditional)

For m>0 write U(x)=Σ_{d|m} μ(d)c_d(x)/φ(d). This is `divisorTail m 0 x`. T262-R and T263-B give Σ_{x<m}|U(x)|²=m²/φ(m) and U(x)=m/φ(m) for gcd(m,x)=1. There are φ(m) reduced residues in range m. Their energy already equals m²/φ(m). By nonnegativity all other terms vanish. Each row c_d is invariant under x ↦ x+mj, for d|m, by the standard character on ZMod d. Consequently U(x)=(m/φ(m))·1_{gcd(m,x)=1} on all natural starts, including x=0 and m=1. No multiplicativity of the Ramanujan sums, no GRH, and no external source are required.

## 2. Uniform energy of the omitted divisors

Let T(x)=divisorTail m D x and Δ=delta m D. Exact period energy is mΔ. Periodicity gives energy KmΔ over range(mK). For S⊆[0,2X], m≤X, choose K=⌊2X/m⌋+1, so 2X<mK≤3X. Thus Σ_{x∈S}|T(x)|²≤3XΔ. This avoids rounding or translated interval issues for the tail contribution.

## 3. Prefix decomposition for any weight w

Let E(x)=Σ_{j<J}(w(x+m(j+1))-U(x+m(j+1))). Let E_D denote the corresponding error with strideModel m D in place of U. Since U=strideModel+T and T is constant along the progression, E_D(x)=E(x)+J T(x). Therefore, whenever Σ_{x∈S}|E(x)|²≤P,

    Σ_{x∈S}|E_D(x)|² ≤ 2P + 6J²XΔ.

The candidate `stride_prefix_energy_le` proves this implication without declaring an analytic axiom. It is not the full prefix variance: nondividing frequencies of the rational model are not included in strideModel.

## 4. Paper continuation (not formalized here)

On starts with gcd(m,x)>1 and n=x+m(j+1)>m, θ(n)=0: if n were prime, a common prime divisor of m and n would equal n, impossible. U(n)=0 there as well. On reduced starts the complete Λ-prefix equals the real `prefixError` (the main term is mJ/φ(m)). For θ the difference comes only from proper prime powers. Cauchy–Schwarz over j and summing translated x gives an error ≤ J² Σ_{n≤3X}|Λ(n)-θ(n)|² ≪ J²√X log² X, since the count of proper prime powers is O(√X). Four dyadic windows cover [X/5,2X] in the real-variable argument. To formalize integer endpoints one must verify each window and the condition 3mJ≤Y; mJ≤X/100 leaves ample margin for sufficiently large X. One must also identify each reduced start with a unique unit of ZMod m.

Combining the explicit Prachar hypothesis on those windows with the preceding argument gives P≪XJ(1+log X)^4+J²√X log² X on the intended starts. The exact tail inequality then handles the dividing denominators. The remaining part is the nondividing frequencies d≤D, d∤m: geometric sums, CRT, grand sieve, followed by the blocks of Dirichlet. This part remains to be formalized; no full analytic theorem is claimed.

## 5. Verification and remaining dependencies

The module `HorizonAllStarts.lean` contains 17 public theorem candidates, plus the definition `completeStride`. `T263CCheck.lean` prints all 17 axiom sets. The original Mathlib manifest and source files have been preserved. `test_T263C.py` verifies exact rational instances independently through the divisor formula for Ramanujan sums (not through Lean or numerical Fourier transforms). These are finite tests only. No local Lean binary is installed. In particular, tactics involving `simp` on ZMod, filter partitions, norm casts, `linear_combination` and the final summed energy inequality must be checked by the auditor.
