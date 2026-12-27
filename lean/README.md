<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper (Theorems 1.1 and 1.2) are proved, given cited theorems from the literature (listed below; no custom axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the 2 compared theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_tate-shafarevich-quadratic-twist-tails/
<!-- LIVE-LINKS-END -->

# Tate–Shafarevich Groups Break the Quadratic Law in Extreme Elliptic Curve Twists

Dave Goel (Lean 4.35.0)

Theorem numbers as in version 2 of the paper.

[Paper, version 2](https://doi.org/10.5281/zenodo.25680626) · [Repository front page](https://github.com/david44hello/paper_tate-shafarevich-quadratic-twist-tails) · [Proof guide](WHAT_TO_READ.md) · [Claim map](CLAIM_MAP.tsv)

Both main theorems (Theorems 1.1 and 1.2) are proved given explicit typed external inputs passed as theorem inputs in `Paper207CitedInputs E` that are not formalized in Lean. These cited external results include the Kummer sequence, finite-Selmer BSD, rank equality, finiteness of Sha, Mazur’s torsion classification, local arithmetic and conductor formulas, prime estimates, symmetric-square nonvanishing, twisted first moments, elliptic-curve RH, the Hadamard expansion and Chandee’s explicit formula. The Lean proofs use Chandee’s formula in place of the paper’s contour shift. They do not formalize that contour argument or prove the cited inputs.

The solution is in `ShaTwistTails/Paper/Statements.lean`. Comparator targets Theorems 1.1 and 1.2. The other eight statements are part of the library. The two placeholders in `RegistryChallenge.lean` specify the comparison targets and are outside the solution.

## Summary of proved results

All ten formal statements live in `ShaTwistTails/Paper/Statements.lean` (namespace `ShaTwistTails.Paper`) and use only Lean's standard axioms, with zero custom `axiom` declarations.

**Main theorems selected for comparison**

1. **Theorem 1.1 (Mixed moments)** — `ShaTwistTails.Paper.thm_1_1_mixed_moments`: matching two-sided order-of-magnitude bounds for $`\sum_{d \in \mathcal{R}_E(X)} L_d^a S_d^b`$ for fixed $`a, b \ge 0`$ with $`k = a + b > 0`$, conditional on `Paper207CitedInputs E`.
2. **Theorem 1.2 (Upper tails)** — `ShaTwistTails.Paper.thm_1_2_upper_tails` proves existence and uniqueness of the positive tilt and matching two-sided upper-tail bounds for $`Y_\lambda(d) = (1 - \lambda)\log L_d + \lambda\log S_d`$ uniformly over $`\sigma_\lambda\sqrt{H} \le V \le A H`$, conditional on `Paper207CitedInputs E`.

**Additional statements in the library**

3. `galoisDensity_props` (Section 1): $`\delta_1, \delta_2 \ge 0`$, $`\delta_4 > 0`$, and $`\delta_1 + \delta_2 + \delta_4 = 1`$ (unconditional).
4. `psi_calculus` (Section 1): derivatives of $`\Psi_\lambda`$, $`\Psi_\lambda'(0) = \mu_\lambda`$, $`\Psi_\lambda''(0) = \sigma_\lambda^2`$, $`\Psi_\lambda'' \ge 1`$, and $`\Psi_\lambda''' < 0`$ for $`\lambda > 0`$ (unconditional).
5. `exists_unique_tilt_u` (Section 1): for `0 ≤ λ ≤ 1`, `A > 0`, `H > 0` and `0 < V ≤ AH`, existence, uniqueness, and bounds for the tilt parameter $`u > 0`$ solving $`\Psi_\lambda'(u) = \mu_\lambda + V / H`$, and exact Gaussian rate at $`\lambda = 0`$ (unconditional).
6. **Proposition 2.1** — `prop_2_1_transfer`: character-monomial transfer on a fixed coprime progression with fixed weight, for `X ≥ 2` and `1 ≤ n ≤ X^(1/100)` with no prime divisor in `B`. The error is at most a constant depending on the fixed data times `X^(−1/11)`, given the Hasse bound outside the exceptional primes and `RS15ProgressionInput`.
7. **Proposition 3.1** — `prop_3_1_rh_majorant`: upper bound $`\log L_d \le P(x, d) + C_E (\log X / \log x)`$, given a positive conductor and `EllipticRHExplicitInput`, for positive central values in the stated domain.
8. **Lemma 3.2** — `lem_3_2_rough_moments`: for fixed `k > 0` and sufficiently large `X`, the rough moment bound $`\int L_d^k\,d\nu_0 \le \exp(C H)`$, given the prime, progression and analytic inputs on a support of fundamental discriminants in the analytic domain.
9. **Lemma 4.1** — `lem_4_1_independent`: two-sided normalizer bounds up to constant factors, exponential moment bounds, unit-interval anti-concentration, and local CLT for the independent prime-block model, given `PrimeSumCitedInput` and the displayed local restrictions on the exceptional set, traces and root counts.
10. **Lemma 5.1** — `lem_5_1_localized_transfer`: backwards block-by-block localized transfer with $`H^{-1/2}`$ resolution and lower window estimate, given the prime and progression inputs, the local trace and root-count restrictions, and nonnegative central values on the support. The main proofs derive that nonnegativity from the ray inputs.

The examples also check all three Euler-factor cases at the monomial index 45 and the local product at discriminant −120 given the local facts. Concrete component consistency witnesses for `y² = x³ - x` (conductor 32, full rational two-torsion, `δ_4 = 1`, `prob0` normalization, and character signs at the supplied conductor values 32 and 64; not a full inhabitant of `Paper207CitedInputs E`) are proved in `ShaTwistTails/ExampleWitness.lean`.

## What the proof assumes

The central input structure is `Paper207CitedInputs E`. Its fields keep the following results explicit.

- **Rank and BSD.** The rank-zero equivalence, finiteness of Sha, Kummer exact sequence and the exact finite-Selmer leading-term formula are inputs. Lean shows that rank zero kills the tensor term of the 2-power Kummer sequence. The resulting injection into finite Sha lets Lean apply the formula and derive the normalized identity.
- **Local arithmetic.** Inputs include Mazur’s classification, Hasse’s bound, the raw-period multiplier identity and discriminant divisibility supplied by a minimal differential, the local Tamagawa rules and the root-number and conductor laws. Lean derives the torsion bound of 16, both signs of the real-period change of variables, the global Tamagawa comparison and the conductor bound.
- **Prime sums and moments.** The inputs are Chebyshev, Mertens, effective Chebotarev, the incomplete symmetric-square Euler product with nonvanishing, and Radziwiłł–Soundararajan’s two progression estimates with their local factors. Lean absorbs both terms in the fixed-field Chebotarev error, derives the shifted prime-sum bound, removes the smoothing and identifies the two independent laws.
- **Explicit formula.** The continuation and open-ray zero exclusion apply to fundamental twists in the analytic domain. For positive central values the proof also takes the completion, functional equation, classical Satake identities, genus-one expansion and [Chandee’s Lemma 2.4](https://arxiv.org/pdf/0906.4177#page=5) as inputs. Lean derives real-axis positivity and the needed limits, differentiates the completion, proves the real zero-sum estimate, bounds the two gamma-factor series and integrates. The excluded point at 1 has measure zero.

The [guide](WHAT_TO_READ.md) records the normalizations and the proof modules. The library contains no custom axiom declarations. Its theorems are implications from their displayed hypotheses. The component examples do not establish the full input package for any curve.

## How to verify

Install Lean 4 (`v4.35.0`) with `elan` and run, in this folder:

```bash
lake build
lake env lean PrintAxioms.lean
```

Each `#print axioms` line prints only Lean's standard axioms. For the independent comparison of the two main theorems, run `lake comparator --config comparator.json`.

Copyright (C) Dave Goel 2026–now. All rights reserved for new work. Earlier Apache-2.0 grants remain in force. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE).
