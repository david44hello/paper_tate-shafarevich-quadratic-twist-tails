# What to read

This guide explains what the Lean files prove about *Tate–Shafarevich Groups Break the Quadratic Law in Extreme Elliptic Curve Twists* and where to look.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Where to start

1. `ShaTwistTails/Defs.lean`: all mathematical definitions (short integral models, quadratic twists, Galois splitting densities, continuous-cohomology Tate–Shafarevich group, rate function $`\Psi_\lambda`$, prime-block parameters, independent probability laws, character polynomials, and the typed input structures).
2. `ShaTwistTails/Paper/Statements.lean`: all ten formal theorem statements (three Section 1 rate-function results, Theorems 1.1 and 1.2, Propositions 2.1 and 3.1, and Lemmas 3.2, 4.1, and 5.1), each pointing to its proof in `ShaTwistTails/Proofs/`.
3. `ShaTwistTails/ExampleWitness.lean`: concrete component consistency checks on the congruent-number curve $`y^2 = x^3 - x`$ ($`\delta_4 = 1`$, fundamental discriminants `1` and `8`, probability normalization, and root-number consistency at `N_twist 1 = 32` and `N_twist 8 = 64`; not a full inhabitant of `Paper207CitedInputs E`).
4. `CLAIM_MAP.tsv`: claim-by-claim table linking the manuscript to the Lean declarations.
5. `PrintAxioms.lean`: prints `#print axioms` for all ten declarations in `ShaTwistTails.Paper`.

The comparator configuration (`comparator.json`) compares only the two main theorems: `ShaTwistTails.Paper.thm_1_1_mixed_moments` and `ShaTwistTails.Paper.thm_1_2_upper_tails`.

## The definitions

In `ShaTwistTails/Defs.lean`:

- **Elliptic curves and twists:** `ShortEllipticCurve` holds $`(A, B)`$ with $`4 A^3 + 27 B^2 \ne 0`$; `quadTwist` forms $`y^2 = x^3 + d^2 A x + d^3 B`$; `galoisDensity E c` is the proportion of elements of `E.cubicPoly.Gal` fixing $`c - 1`$ roots; `ap` and `cp` define the normalized Frobenius trace and local Tamagawa factor $`1 + |\{x \in \mathbb{F}_p : f(x) = 0\}|`$.
- **Tate–Shafarevich group and $`L`$-values:** `tateShafarevich` is defined via Mathlib's `ContinuousCohomology.tateShafarevich` at all infinite and finite places of $`\mathbb{Q}`$ (following Mathlib and [`openai/math`](https://github.com/openai/math), `ShaFiniteness/Comparator.lean`, Apache-2.0). `normShaOrder` is $`|\operatorname{Sha}(E_d/\mathbb{Q})| / \sqrt{|d|}`$. `rankZeroFinset` collects fundamental discriminants $`0 < |d| \le X`$ with `Module.rank ℤ (E.quadTwist d).toAffine.Point = 0`.
- **Rate function:** `Psi`, `PsiDeriv`, `PsiDeriv2`, `PsiDeriv3`, `muLambda`, `sigmaSqLambda`, `sigmaLambda`, `momentExponent`, and `YLambda` match Section 1 verbatim.
- **Prime blocks, measures, and character polynomials:** `P_sum`, `D_sum`, `SmoothWeight`, `coprimeProgFinset`, `progAvg`, `indepExp` (over `Fin 3` assignments $`\{0, 1, -1\}`$), `blockTheta`, `blockX`, `blockJ`, `blockM`, `blockP`, `blockD`, `blockS`, `blockW`, `blockZ`, `prefixWNorm`, and `CharPoly`.

## Typed hypotheses and literature sources

No `axiom` declarations are used. External literature inputs — together with five Section 2–3 arithmetic/analytic sub-steps argued in the paper (`hLval_twist_nonneg`, `loc.torsion_bound`, `loc.period_eq`, `primes.sym2_euler_log`, and `EllipticRHExplicitInput.analytic_data`) — enter as fields of typed structures in `ShaTwistTails/Defs.lean`:

| Structure | Main contents | Source / status |
| --- | --- | --- |
| `RankZeroBSDInput` | Analytic continuation of $`L(E_d, s)`$, rank-zero iff $`L_d \ne 0`$, finiteness of $`\operatorname{Sha}`$ and rational torsion, exact rank-zero BSD formula | Cited preprints in [`openai/math`](https://github.com/openai/math) (7 Oct and 19 Dec 2026); Silverman *AEC* Ch. VIII Thm 6.7 |
| `LocalTwistArithmeticInput` | Hasse bound, minimal Weierstrass scaling $`u_{\min}(d)`$, good-prime $`I_0^*`$ Tamagawa formula, coprime root-number formula; plus two Section 2.1 sub-steps packaged as fields (`torsion_bound` and `period_eq`) | Cited: Silverman *AEC*, Barrios et al. (arXiv:2501.03209v2, Thm 4.1 Case 3 & Table 4); paper Section 2.1 sub-steps assumed as fields: uniform torsion bound and inverse square-root real-period scaling |
| `PrimeSumCitedInput` | Hasse bound, Chebyshev $`\pi(t)`$, Mertens estimates, effective Chebotarev prime counting; plus the Section 2.2 shifted symmetric-square Euler-product prime sum (`sym2_euler_log`) | Cited: classical prime bounds, Lagarias–Odlyzko (1977, Thm 1.3), symmetric-square nonvanishing in [`openai/math`](https://github.com/openai/math) (19 Dec 2026); paper Section 2.2 sub-step assumed as field: shifted sum at $`1 + 1/\log y`$ |
| `RS15ProgressionInput` | Twisted zeroth and first moments on coprime progressions with the explicit Euler-product formulas for $`c_0`$ and $`c_1`$ | Cited: Radziwiłł–Soundararajan (*Invent. Math.* 202, 2015, Propositions 1–2, §10.2 eqs. (34)–(35)), [`openai/math`](https://github.com/openai/math) (19 Dec 2026, Thm 1.3) |
| `EllipticRHExplicitInput` | Elliptic-curve RH zero placement and Satake parameters; plus the Section 3 ray positivity, Hadamard logarithmic-derivative bound, and contour-shifted unintegrated Mellin explicit formula (`analytic_data`, existentially quantifying `logL`, `D_L`, `D_L'`, and `γ` tied to `Lval d` via `logL (1/2) = log (Lval d)`) | Cited: [`openai/math`](https://github.com/openai/math) (19 Dec 2026, Thm 1.1); paper Section 3 sub-steps assumed as existential field: ray positivity, Hadamard identity, and unintegrated Mellin contour shift |
| `Paper207CitedInputs` | Combines the above across $`E`$ and its finitely many bad-prime twists $`E_{d_0}`$ with their conductors $`N(E_{d_0})`$, root numbers, and nonnegativity `hLval_twist_nonneg` | Combines the above; Section 2 nonnegativity `0 ≤ Lval_twist d₀ d'` for bad-prime twists is assumed as a field |

## Structure of the proofs

| Manuscript section | Modules in `ShaTwistTails/Proofs/` |
| --- | --- |
| Section 1 (Galois densities, $`\Psi_\lambda`$ calculus, tilt $`u`$) | `PsiCalculus.lean` |
| Section 2 (Arithmetic reduction, prime sums, Proposition 2.1) | `Arithmetic.lean`, `Prop21.lean` |
| Section 3 (Proposition 3.1, Lemma 3.2) | `Prop31.lean`, `Lem32.lean` |
| Section 4 (Lemma 4.1: independent estimates and local CLT) | `CharPolyAlg.lean`, `CharPolyOps.lean`, `TaylorBlock.lean`, `BlockMGF.lean`, `BlockExpNorm.lean`, `BlockTilted.lean`, `BlockWeights.lean`, `BlockTiltCF.lean`, `Blocks.lean` |
| Section 5 (Lemma 5.1: backwards block-by-block localized transfer) | `BandlimitedBump.lean`, `BlockPolys.lean`, `LocalizedCore.lean`, `LocalizedTransfer.lean` |
| Section 6 (Multiscale stopping, two-weight comparison, global assembly) | `LocalCut.lean`, `LocalUpper.lean`, `LocalLower.lean`, `TwistInvariance.lean`, `Assembly.lean` |

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
