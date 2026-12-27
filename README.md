# Tate-Shafarevich Groups Break the Quadratic Law in Extreme Elliptic Curve Twists

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/THZUX.MOCPA  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25680626  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25437588

## Abstract

Fix an elliptic curve E over Q. Over all rank-zero quadratic twists E_d of fundamental discriminant 0 < |d| <= X, without coprimality restrictions, we determine up to constant factors all mixed nonnegative real moments (including every positive fractional power) of the central L-value L(E_d, 1) and the normalized Tate-Shafarevich order #Sha(E_d/Q)/sqrt(|d|). For every convex combination of their logarithms, we also prove matching two-sided upper-tail bounds on the number of twists exceeding a threshold from one predicted standard deviation up to any fixed multiple of log log X above the predicted center, retaining the inverse-deviation prefactor throughout. While the large-deviation rate for log L(E_d, 1) is quadratic, the rate for log(#Sha(E_d/Q)/sqrt(|d|)) is strictly nonquadratic because of local Tamagawa factors governed by the splitting of the two-torsion polynomial. These estimates are two-sided up to constant factors; exact leading constants, a complete distribution law, and rank-one twists remain open. The proof uses the recently announced Riemann hypothesis for rational elliptic curves and the rank-zero Birch and Swinnerton-Dyer formula, comparing unweighted and central-value-weighted counts on bounded intervals of prime sums via a backwards block-by-block localized transfer lemma.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_tate-shafarevich-quadratic-twist-tails/tree/main/lean

## Contents

- `paper/tate_shafarevich_quadratic_twist_tails_v2.pdf`: the paper (v2, 12 pages).
- `paper/tate_shafarevich_quadratic_twist_tails_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_tate-shafarevich-quadratic-twist-tails/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 03:47:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980874** (`2026-12-20 04:17:55 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_tate-shafarevich-quadratic-twist-tails/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_tate-shafarevich-quadratic-twist-tails/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 09:45:35 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981823** (`2026-12-27 10:32:24 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
