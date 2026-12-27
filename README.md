# Tate–Shafarevich Groups Break the Quadratic Law in Extreme Elliptic Curve Twists

[Version 2 of the paper](https://doi.org/10.5281/zenodo.25680626) by Dave Goel. [Lean 4.35.0 source, assumptions and verification instructions](lean/README.md).

Fix a rational elliptic curve $`E/\mathbb{Q}`$. Over rank-zero quadratic twists $`E_d`$ of fundamental discriminant $`0 < |d| \le X`$, without coprimality restrictions, the paper determines up to constant factors all mixed nonnegative real moments with positive total exponent of the central $`L`$-value $`L(E_d, 1)`$ and the normalized Tate–Shafarevich order $`|\operatorname{Sha}(E_d/\mathbb{Q})|/\sqrt{|d|}`$. It also establishes matching two-sided upper-tail bounds for every convex combination of their logarithms from one predicted standard deviation up to any fixed multiple of $`\log\log X`$, showing that the large-deviation rate is quadratic for $`\log L(E_d, 1)`$ and strictly nonquadratic for the Tate–Shafarevich component due to local Tamagawa factors.

Both main theorems follow from cited external inputs. Lean does not prove those inputs. They include the Kummer sequence, finite-Selmer BSD, rank equality, finiteness of Sha, Mazur’s torsion classification, local arithmetic and conductor formulas, prime estimates, symmetric-square nonvanishing, twisted first moments, elliptic-curve RH, the Hadamard expansion and Chandee’s explicit formula. The Lean proofs use Chandee’s formula in place of the paper’s contour shift. The contour argument is outside the formalization.

The proof library includes Theorems 1.1 and 1.2, the three rate-function results in Section 1, Propositions 2.1 and 3.1, and Lemmas 3.2, 4.1 and 5.1. The two main theorems are the Comparator targets. See the [guide](lean/WHAT_TO_READ.md) and the [claim map](lean/CLAIM_MAP.tsv).

Written with the help of AI.

Copyright (C) Dave Goel 2026–now. The new Lean work and documentation in this snapshot are licensed under CC-BY-NC-SA-4.0. The earlier material from revision `1512060a` retains its Apache-2.0 grant. See [LICENSE](LICENSE), [NOTICE](NOTICE) and [licenses/Apache-2.0.txt](licenses/Apache-2.0.txt).
