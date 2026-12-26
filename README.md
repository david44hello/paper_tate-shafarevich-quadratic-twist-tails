# Tate–Shafarevich Groups Break the Quadratic Law in Extreme Elliptic Curve Twists

Lean 4.35.0 formalization of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25437588](https://doi.org/10.5281/zenodo.25437588); version 1: [doi:10.5281/zenodo.25437589](https://doi.org/10.5281/zenodo.25437589)).
Checked by two separate proof checkers: Lean 4 and nanoda 0.4.32. Statements compared with `lake comparator`.
Lean 4 source: https://github.com/david44hello/paper_tate-shafarevich-quadratic-twist-tails/tree/main/lean

Fix a rational elliptic curve $`E/\mathbb{Q}`$. Over rank-zero quadratic twists $`E_d`$ of fundamental discriminant $`0 < |d| \le X`$, without coprimality restrictions, the paper determines up to constant factors all mixed nonnegative real moments of the central $`L`$-value $`L(E_d, 1)`$ and the normalized Tate–Shafarevich order $`|\operatorname{Sha}(E_d/\mathbb{Q})|/\sqrt{|d|}`$. It also establishes matching two-sided upper-tail bounds for every convex combination of their logarithms from one predicted standard deviation up to any fixed multiple of $`\log\log X`$, showing that the large-deviation rate is quadratic for $`\log L(E_d, 1)`$ and strictly nonquadratic for the Tate–Shafarevich component due to local Tamagawa factors.

All numbered results of version 1 of the paper (Theorems 1.1 and 1.2, Section 1 rate-function properties, Propositions 2.1 and 3.1, and Lemmas 3.2, 4.1, and 5.1) are formalized in Lean 4 with Mathlib conditional on explicit typed hypothesis structures (`Paper207CitedInputs E`) bundling the cited arithmetic and analytic literature inputs together with five Section 2–3 sub-steps argued in the paper (nonnegativity `Lval_twist ≥ 0`, uniform torsion bound, real-period `|d|^{-1/2}` scaling, shifted symmetric-square Euler-product prime sum, and the unintegrated Hadamard/Mellin explicit formula in Proposition 3.1). No custom `axiom` declarations are used.

What is in this repository:

- [`lean`](lean/README.md): the Lean 4 definitions, formal statements, full proofs of all numbered theorems, propositions, and lemmas, comparator challenge (`RegistryChallenge.lean`), registry metadata (`formalization.yaml`), concrete consistency witnesses, and axiom checks.
- `LICENSE`, `NOTICE`: the terms of use.

Start with the [README of the `lean` folder](lean/README.md).

Written with the help of AI.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
