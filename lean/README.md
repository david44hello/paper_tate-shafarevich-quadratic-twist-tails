<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All numbered results of version 1 of the paper — including both main theorems (Theorem 1.1 and Theorem 1.2), the Section 1 rate-function properties, Propositions 2.1 and 3.1, and Lemmas 3.2, 4.1, and 5.1 — are formalized in Lean 4 as a partial formalization conditional on explicit typed hypotheses (`Paper207CitedInputs E`) covering the cited literature inputs and five steps of the paper's own proof (in Sections 2–3, listed below), with no custom `axiom` declarations.

| Check | Status | Notes |
| --- | --- | --- |
| Lean 4 | Passed | Lean 4.35.0 kernel check on all 10 declarations in `ShaTwistTails.Paper` (standard axioms only) |
| nanoda | Passed | Independent kernel check (`nanoda 0.4.32`) |
| Comparator | Passed | The two compared main theorems (`thm_1_1_mixed_moments`, `thm_1_2_upper_tails`) match `RegistryChallenge.lean` |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_tate-shafarevich-quadratic-twist-tails/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.
Lean 4 source: https://github.com/david44hello/paper_tate-shafarevich-quadratic-twist-tails/tree/main/lean

# Lean 4 formalization: Tate–Shafarevich Groups Break the Quadratic Law in Extreme Elliptic Curve Twists

This folder proves all numbered results of the manuscript (version 1, December 20, 2026): Theorems 1.1 and 1.2, the three Section 1 rate-function statements, Propositions 2.1 and 3.1, and Lemmas 3.2, 4.1, and 5.1. The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_tate-shafarevich-quadratic-twist-tails).

## Summary of proved results

All ten formal statements live in `ShaTwistTails/Paper/Statements.lean` (namespace `ShaTwistTails.Paper`) and use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom `axiom` declarations.

**Main theorems (checked by `lake comparator`):**

1. **Theorem 1.1 (Mixed moments)** — `ShaTwistTails.Paper.thm_1_1_mixed_moments`: matching two-sided order-of-magnitude bounds for $`\sum_{d \in \mathcal{R}_E(X)} L_d^a S_d^b`$ for fixed $`a, b \ge 0`$ with $`k = a + b > 0`$, conditional on `Paper207CitedInputs E`.
2. **Theorem 1.2 (Upper tails)** — `ShaTwistTails.Paper.thm_1_2_upper_tails`: matching two-sided upper-tail bounds for $`Y_\lambda(d) = (1 - \lambda)\log L_d + \lambda\log S_d`$ uniformly over $`\sigma_\lambda\sqrt{H} \le V \le A H`$, conditional on `Paper207CitedInputs E`.

**Additional proved statements in the library (not in the comparator list):**

3. `galoisDensity_props` (Section 1): $`\delta_1, \delta_2 \ge 0`$, $`\delta_4 > 0`$, and $`\delta_1 + \delta_2 + \delta_4 = 1`$ (unconditional).
4. `psi_calculus` (Section 1): derivatives of $`\Psi_\lambda`$, $`\Psi_\lambda'(0) = \mu_\lambda`$, $`\Psi_\lambda''(0) = \sigma_\lambda^2`$, $`\Psi_\lambda'' \ge 1`$, and $`\Psi_\lambda''' < 0`$ for $`\lambda > 0`$ (unconditional).
5. `exists_unique_tilt_u` (Section 1): existence, uniqueness, and bounds for the tilt parameter $`u > 0`$ solving $`\Psi_\lambda'(u) = \mu_\lambda + V / H`$, and exact Gaussian rate at $`\lambda = 0`$ (unconditional).
6. **Proposition 2.1** — `prop_2_1_transfer`: character-monomial transfer on coprime progressions with error $`O_E(X^{-1/11})`$, conditional on `RS15ProgressionInput`.
7. **Proposition 3.1** — `prop_3_1_rh_majorant`: upper bound $`\log L_d \le P(x, d) + C_E (\log X / \log x)`$, conditional on `EllipticRHExplicitInput`.
8. **Lemma 3.2** — `lem_3_2_rough_moments`: rough moment bound $`\int L_d^k\,d\nu_0 \le \exp(C H)`$, conditional on `PrimeSumCitedInput`, `RS15ProgressionInput`, and `EllipticRHExplicitInput`.
9. **Lemma 4.1** — `lem_4_1_independent`: tilted normalizer asymptotics, exponential moment bounds, unit-interval anti-concentration, and local CLT for the independent prime-block model, conditional on `PrimeSumCitedInput`.
10. **Lemma 5.1** — `lem_5_1_localized_transfer`: backwards block-by-block localized transfer with $`H^{-1/2}`$ resolution and lower window estimate, conditional on `PrimeSumCitedInput` and `RS15ProgressionInput`.

Concrete component consistency witnesses for `y² = x³ - x` (conductor 32, full rational two-torsion, `δ_4 = 1`, `prob0` normalization, and root-number consistency at `d₀ = 1` and `d₀ = 8`; not a full inhabitant of `Paper207CitedInputs E`) are proved in `ShaTwistTails/ExampleWitness.lean`.

## Assumptions and cited literature inputs

- All external arithmetic and analytic inputs enter as explicit typed hypothesis structures (`Paper207CitedInputs` and its components `RankZeroBSDInput`, `LocalTwistArithmeticInput`, `PrimeSumCitedInput`, `RS15ProgressionInput`, and `EllipticRHExplicitInput`) defined in `ShaTwistTails/Defs.lean`, with no custom `axiom` declarations.
- Five sub-steps argued in Sections 2–3 of the paper are packaged as explicit fields inside `Paper207CitedInputs E` rather than proved from scratch in Lean: (1) nonnegativity `0 ≤ Lval_twist d₀ d'` for bad-prime twists (`hLval_twist_nonneg`), (2) the uniform torsion bound `#E_d(ℚ)_tors ≤ C_tors` (`loc.torsion_bound`), (3) the `|d|^{-1/2}` real-period change-of-variables formula `Ω(E_d) = u_min(d) Ω_{sgn(d)} / √|d|` (`loc.period_eq`; boundedness of `u_min(d)` from `u_min_dvd_disc` is proved in Lean), (4) the shifted symmetric-square prime-sum bound at `1 + 1 / log y` (`primes.sym2_euler_log`; the passage to the unsmoothed sum is proved in Lean), and (5) ray positivity of `L(s)` on `s > 1/2`, the Hadamard logarithmic-derivative bound, and the contour-shifted unintegrated Mellin explicit formula (`EllipticRHExplicitInput.analytic_data`, which existentially quantifies `logL`, `D_L`, `D_L'`, and `γ` tied to `Lval d` via `logL (1/2) = log (Lval d)`; integration from `s_0` to `∞`, zero absorption, and prime-power truncation in Proposition 3.1 are proved in Lean).
- From those explicit inputs, Lean proves the Section 1 rate-function calculus (`PsiCalculus.lean`), the Section 2.1 minimal-scaling boundedness and good-prime Tamagawa root-count invariance (`Arithmetic.lean`), the Section 2.2 unsmoothed symmetric-square prime-sum bound (`Arithmetic.lean`), positivity of the progression leading constants $`c_0, c_1 > 0`$ (`Defs.lean`), Proposition 2.1 (`Prop21.lean`), Proposition 3.1 integration and zero absorption (`Prop31.lean`), Lemma 3.2 rough moments (`Lem32.lean`), Lemma 4.1 independent block estimates and local CLT (`Blocks.lean`), Lemma 5.1 backwards localized transfer (`LocalizedTransfer.lean`), multiscale stopping and two-weight comparison (`LocalCut.lean`, `LocalUpper.lean`, `LocalLower.lean`), and global assembly across all twists without coprimality restrictions (`TwistInvariance.lean`, `Assembly.lean`).

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). `CLAIM_MAP.tsv` lists every numbered result with its Lean declaration and scope notes. `PrintAxioms.lean` checks the axiom dependencies of all ten declarations in `ShaTwistTails.Paper`.

## How to verify

Install Lean 4 (`v4.35.0`) with `elan` and run, in this folder:

```bash
lake build
lake env lean PrintAxioms.lean
```

Each `#print axioms` line prints only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). For the independent comparison of the two main theorems, run `lake comparator --config comparator.json`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
