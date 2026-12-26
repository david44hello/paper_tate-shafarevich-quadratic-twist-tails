# Tate-Shafarevich Groups Break the Quadratic Law in Extreme Elliptic Curve Twists

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (First version: December 20, 2026 UTC; polished version of paper forthcoming)  
**Preprint:** [Zenodo (`v1`): 10.5281/zenodo.25437589](https://doi.org/10.5281/zenodo.25437589) · [Latest version (Zenodo): 10.5281/zenodo.25437588](https://doi.org/10.5281/zenodo.25437588)  
**GitHub release tag:** `v1`

[Read the v1 paper](paper/tate_shafarevich_quadratic_twist_tails_v1.pdf) · [v1 LaTeX source](paper/tate_shafarevich_quadratic_twist_tails_v1.tex)

## Summary

Fix an elliptic curve E/ℚ. Over all rank-zero quadratic twists E_d of fundamental discriminant 0 < |d| ≤ X, without coprimality restrictions, we determine up to constant factors all mixed nonnegative real moments (including every positive fractional power) of the central L-value L(E_d, 1) and the normalized Tate–Shafarevich order #Sha(E_d/ℚ)/√|d|. For every convex combination of their logarithms, we also prove matching two-sided upper-tail bounds on the number of twists exceeding a threshold from one predicted standard deviation up to any fixed multiple of log log X above the predicted center, retaining the inverse-deviation prefactor throughout. While the large-deviation rate for log L(E_d, 1) is quadratic, the rate for log(#Sha(E_d/ℚ)/√|d|) is strictly nonquadratic because of local Tamagawa factors governed by the splitting of the two-torsion polynomial. These estimates are two-sided up to constant factors; exact leading constants, a complete distribution law, and rank-one twists remain open. The proof uses the recently announced Riemann hypothesis for rational elliptic curves and the rank-zero Birch and Swinnerton-Dyer formula, comparing unweighted and central-value-weighted counts on bounded intervals of prime sums via a backwards block-by-block localized transfer lemma.

## Formalization Status

Partial Lean 4 (`v4.35.0`) formalization (checked by Lean 4 and `nanoda 0.4.32`; statements compared with `lake comparator`): Theorems 1.1 and 1.2, Section 1 rate-function properties, Propositions 2.1 and 3.1, and Lemmas 3.2, 4.1, and 5.1 of version 1 of the paper have proofs conditional on explicit typed hypothesis structures (`Paper207CitedInputs E`) bundling the cited arithmetic and analytic literature inputs together with five Section 2–3 sub-steps argued in the paper (nonnegativity `Lval_twist >= 0`, uniform torsion bound, real-period `|d|^{-1/2}` scaling, shifted symmetric-square Euler-product prime sum, and an existential package for the unintegrated Hadamard/Mellin explicit formula in Proposition 3.1); see [`lean/README.md`](lean/README.md).

Lean 4 source: https://github.com/david44hello/paper_tate-shafarevich-quadratic-twist-tails/tree/main/lean

## Files

- `paper/tate_shafarevich_quadratic_twist_tails_v1.pdf` — Version v1 preprint (12 pages, US Letter)
- `paper/tate_shafarevich_quadratic_twist_tails_v1.tex` — Standalone LaTeX source (`amsart`) for version v1
- [`lean/`](lean/README.md) — Partial Lean 4 formalization: definitions, formal statements, proofs conditional on the stated inputs, comparator challenge (`RegistryChallenge.lean`), registry metadata (`formalization.yaml`), concrete consistency witnesses, and axiom checks.
- `LICENSE`, `LICENSE-APACHE`, `NOTICE` — Dual-scope licensing and third-party notices.

## Rights

Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved. Lean 4 formalization (`lean/`) and repository documentation: Copyright (C) Dave Goel 2026–now, licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE)).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 03:47:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980874** (`2026-12-20 04:17:55 UTC`)

The tag-time `SHA256SUMS` manifest certified by each proof is preserved verbatim at its release tag.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
