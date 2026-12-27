# What to read

This guide explains what the Lean files prove about *Tate–Shafarevich Groups Break the Quadratic Law in Extreme Elliptic Curve Twists* and where to look.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Where to start

1. `ShaTwistTails/Defs.lean`: all mathematical definitions (short integral models, quadratic twists, Galois splitting densities, continuous-cohomology Tate–Shafarevich group, rate function $`\Psi_\lambda`$, prime-block parameters, independent probability laws, character polynomials, and the typed input structures).
2. `ShaTwistTails/Paper/Statements.lean`: all ten formal theorem statements (three Section 1 rate-function results, Theorems 1.1 and 1.2, Propositions 2.1 and 3.1, and Lemmas 3.2, 4.1, and 5.1), each pointing to its proof in `ShaTwistTails/Proofs/`.
3. `ShaTwistTails/ExampleWitness.lean`: concrete component consistency checks on the congruent-number curve $`y^2 = x^3 - x`$ ($`\delta_4 = 1`$, fundamental discriminants `1` and `8`, probability normalization, and character-sign checks at the supplied values `N_twist 1 = 32` and `N_twist 8 = 64`; not a full inhabitant of `Paper207CitedInputs E`).
4. `CLAIM_MAP.tsv`: claim-by-claim table linking the manuscript to the Lean declarations.
5. `PrintAxioms.lean`: prints `#print axioms` for all ten declarations in `ShaTwistTails.Paper`.

The comparator configuration (`comparator.json`) compares only the two main theorems: `ShaTwistTails.Paper.thm_1_1_mixed_moments` and `ShaTwistTails.Paper.thm_1_2_upper_tails`.

## The definitions

In `ShaTwistTails/Defs.lean`:

- **Elliptic curves and twists:** `ShortEllipticCurve` holds $`(A, B)`$ with $`4 A^3 + 27 B^2 \ne 0`$; `quadTwist` forms $`y^2 = x^3 + d^2 A x + d^3 B`$; `galoisDensity E c` is the proportion of elements of `E.cubicPoly.Gal` fixing $`c - 1`$ roots; at a good prime outside the exceptional set, `ap` is the normalized Frobenius trace. When the prime divides the twisting discriminant, `cp` gives the twist Tamagawa number $`1 + |\{x \in \mathbb{F}_p : f(x) = 0\}|`$.
- **Tate–Shafarevich group and $`L`$-values:** `tateShafarevich` is defined via Mathlib's `ContinuousCohomology.tateShafarevich` at all infinite and finite places of $`\mathbb{Q}`$ (following Mathlib and [`openai/math`](https://github.com/openai/math), `ShaFiniteness/Comparator.lean`, Apache-2.0). `normShaOrder` is $`|\operatorname{Sha}(E_d/\mathbb{Q})| / \sqrt{|d|}`$. `rankZeroFinset` collects fundamental discriminants $`0 < |d| \le X`$ with `Module.rank ℤ (E.quadTwist d).toAffine.Point = 0`.
- **Rate function:** `Psi`, `PsiDeriv`, `PsiDeriv2`, `PsiDeriv3`, `muLambda`, `sigmaSqLambda`, `sigmaLambda`, `momentExponent`, and `YLambda` encode Section 1 and its explicit derivative formulas.
- **Prime blocks, measures, and character polynomials:** `P_sum`, `D_sum`, `SmoothWeight`, `coprimeProgFinset`, `progAvg`, `indepExp` (over `Fin 3` assignments $`\{0, 1, -1\}`$), `blockTheta`, `blockX`, `blockJ`, `blockM`, `blockP`, `blockD`, `blockS`, `blockW`, `blockZ`, `prefixWNorm`, and `CharPoly`.

## What remains an input

Both main theorems are conditional on explicit literature inputs. These include the Kummer sequence, finite-Selmer BSD, rank equality, finiteness of Sha, Mazur’s torsion classification, local arithmetic and conductor formulas, prime estimates, symmetric-square nonvanishing, twisted first moments, elliptic-curve RH, the Hadamard expansion and Chandee’s explicit formula. The Lean proofs use Chandee’s formula in place of the paper’s contour shift. They do not formalize that contour argument or prove the cited inputs.

The statements use `Paper207CitedInputs E`. There is no claim of a Lean construction of this whole structure. The following list explains exactly where the mathematical input stops.

### Arithmetic and periods

1. `RankZeroBSDInput` supplies analytic continuation, rank equality in the rank-zero case, the central functional equation, finiteness of rational torsion and Sha, and positive periods and Tamagawa products. These are the hypotheses from the three BSD and Sha preprints in the paper and the Mordell–Weil theorem. In `KummerBSD` the same group represents the full 2-power Selmer group in the Kummer sequence and in the finite-Selmer case of the low-corank theorem (October 7 preprint, Theorem 1.1, equation (1.2), p. 3). Its maps are abstract. Lean proves that the rational point group tensored with the quotient of the 2-adic field by its integers vanishes at rank zero. Exactness then embeds the middle group into finite Sha. The proof uses the leading-term formula only after proving finiteness.
2. `LocalTwistArithmeticInput` uses [Mazur, Theorem (8)](https://www.numdam.org/item/PMIHES_1977__47__33_0.pdf) in place of the two-prime reduction argument. Lean works through the possible groups and proves the upper bound of 16. The Hasse bound, local root-number formula, twelfth-power divisibility and a positive scaling factor relating the supplied period to the raw model integral are inputs. A minimal differential gives the intended scale. The structure does not require maximality of that multiplier. `shortModelPeriod` integrates both sheets over all positive values of the cubic. Lean proves the change of variables for each sign, positivity at both signs and integrability.
3. `LocalTamagawaFacts` supplies the local auxiliary cubic from Barrios et al., Theorem 4.1, Case 3 and Table 4. At exceptional primes the hypotheses are positivity and invariance on congruent fundamental discriminants, modulo 64 at 2 and modulo the square of the prime at odd primes. Dependence on local square class suffices for these congruence rules. The product is supported on the exceptional primes and the prime divisors of the discriminant parameter. Lean combines these data into a bounded exceptional factor, rescales the cubic and proves the uniform logarithmic comparison.
4. For a fixed twist the conductor parameter is positive, agrees with the base parameter at 1 and satisfies the stated inequalities and progression laws. Actual conductors give the intended interpretation. `TwistConductorAtPrimes` uses the local conductor inequality for degree two in [Corbett, equation (3)](https://arxiv.org/pdf/1706.04988#page=1). Lean deduces divisibility by the base conductor times the square of the twisting discriminant. This suffices when the two share primes. For iterated twists the root number is evaluated at the product parameter. The equality of the two rational models and uniqueness of continuation give equality of central values whenever the product is fundamental.

### Prime sums and transfer

5. `PrimeSumCitedInput` supplies Hasse, Chebyshev, both Mertens estimates, effective Chebotarev counting in its fixed-field form, and the incomplete symmetric-square Euler product with continuity and nonvanishing on the real interval from 1 to 2. The symmetric-square input uses Definition 1.2 and Theorem 1.3 of the December 19 RH preprint in unitary normalization. The fixed-field counting input groups Frobenius elements by the number of roots they fix. It retains a possible exceptional power with a fixed exponent below one. `PrimeCount.lean` absorbs that term and the exponential error before partial summation. Lean bounds the logarithmic error by 30 divided by the square of the prime, sums the errors, removes the shift and transports the product to the fixed twists.
6. `RS15ProgressionInput` uses [Radziwiłł and Soundararajan, Propositions 1 and 2](https://arxiv.org/abs/1403.7067) at v = 1 and the Euler factors in equations (34)–(35). Use the incomplete symmetric-square convention after cancellation at the primes dividing the progression modulus. At such primes the two auxiliary parameters in `G_bad_factors` can both be zero. At exceptional primes outside the modulus the intended specialization uses minimal-model data. The auxiliary parameters satisfy bounds, conjugacy conditions and a product identity. Their individual traces are not specified. The finite local witnesses need only describe the products. The real symmetric-square function needs continuity and nonvanishing at one and positivity to its right. The assumed limits and factors give positive leading constants in Lean. The first-moment main term uses the raw twisted product. Lean proves its convergence by finite changes of factors, then derives the ratio to the unrestricted product without dividing by a trace. This works with zero traces.

### Analytic majorant

7. `EllipticRayInput` uses the entire continuation of Mathlib’s L-series, the central value and the open-ray zero exclusion from elliptic-curve RH. Lean proves conjugation symmetry from the coefficients. Nonvanishing at the unshifted argument 2 forces summability there. The L-series and its derivative therefore have limits 1 and 0, respectively. Continuity and zero exclusion give positivity on the open ray and nonnegativity at the endpoint even for twists with central vanishing.
8. For positive central value, `EllipticRHExplicitInput` supplies local Satake data, a positive conductor parameter subject to local bounds, the completion and functional equation, the regularized genus-one logarithmic derivative expansion with square-summable reciprocal zeros, and the complex logarithmic-weight formula. See [Chandee, Proposition 2.2 and Lemma 2.4](https://arxiv.org/pdf/0906.4177#page=4). The local Satake identities for fundamental twists in the analytic domain with positive central value are independent classical inputs. For primes outside the exceptional set, use the [finite-field twist count, Section 8.6](https://math.mit.edu/classes/18.783/2019/LectureNotes8.pdf#page=5) away from the discriminant parameter. At primes dividing it, additive reduction gives two zero parameters. The progression estimates are used only on their coprime families. The same zero ordinates occur in both identities. The gamma shifts are one half and three halves. The proof derives the sign at the center, subtracts the center expansion, differentiates the completed product, takes real parts and bounds both trivial-zero sums. Chandee excludes the point 1. Lean uses the resulting estimate almost everywhere, then proves integration, zero absorption and prime-power truncation. The exact formula is also argued in the paper. Lean uses the published identity in place of that contour deformation.

The supporting lemmas are stated for general input data. Lemmas 4.1 and 5.1 explicitly require the allowed local root counts. Lemma 5.1 also requests nonnegative central values on the progression support. The main proofs derive these facts for the twists in question.

## Structure of the proofs

| Manuscript section | Modules in `ShaTwistTails/Proofs/` |
| --- | --- |
| Section 1 (Galois densities, $`\Psi_\lambda`$ calculus, tilt $`u`$) | `PsiCalculus.lean` |
| Section 2 (Arithmetic reduction, prime sums, Proposition 2.1) | `Kummer.lean`, `Torsion.lean`, `Period.lean`, `LocalFactors.lean`, `SymSquare.lean`, `PrimeCount.lean`, `Arithmetic.lean`, `RSProduct.lean`, `Prop21.lean` |
| Section 3 (Proposition 3.1, Lemma 3.2) | `Reflection.lean`, `SeriesLimits.lean`, `Ray.lean`, `Conductor.lean`, `Hadamard.lean`, `Mellin.lean`, `ComplexMellin.lean`, `ExplicitFormula.lean`, `Prop31.lean`, `Lem32.lean` |
| Section 4 (Lemma 4.1: independent estimates and local CLT) | `CharPolyAlg.lean`, `CharPolyOps.lean`, `TaylorBlock.lean`, `BlockMGF.lean`, `BlockExpNorm.lean`, `BlockTilted.lean`, `BlockWeights.lean`, `BlockTiltCF.lean`, `Blocks.lean` |
| Section 5 (Lemma 5.1: backwards block-by-block localized transfer) | `BandlimitedBump.lean`, `BlockPolys.lean`, `LocalizedCore.lean`, `LocalizedTransfer.lean` |
| Section 6 (Multiscale stopping, two-weight comparison, global assembly) | `LocalCut.lean`, `LocalUpper.lean`, `LocalLower.lean`, `TwistInvariance.lean`, `Assembly.lean` |

Copyright (C) Dave Goel 2026–now. New work in this snapshot is licensed under CC-BY-NC-SA-4.0. Earlier Apache-2.0 grants remain in force. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE).
