/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Sha

/-!
# Challenge file for Theorems 1.1 and 1.2 (mixed moments and upper tails for quadratic twists)

This file defines the mathematical objects and explicit cited-input interfaces referenced by
Theorems 1.1 and 1.2, and states `ShaTwistTails.Paper.thm_1_1_mixed_moments` and
`ShaTwistTails.Paper.thm_1_2_upper_tails` for independent verification by `lake comparator`.

## Attribution
The continuous-cohomology definition `tateShafarevich` for `WeierstrassCurve.Affine` follows
Mathlib's `ContinuousCohomology.tateShafarevich` (Edison Xie and David Kurniadi Angdinata,
Apache-2.0) and the `ShaFiniteness` comparator convention (`ShaFiniteness/Comparator.lean`,
Apache-2.0).
-/

@[expose] public section

open scoped ContDiff BigOperators
open Polynomial

namespace ShaTwistTails

/-! ## 1. Short integral elliptic curves, quadratic twists, and Galois densities -/

/-- A rational elliptic curve presented by a short integral Weierstrass model
`y² = x³ + A x + B` with nonzero discriminant `-16 (4 A³ + 27 B²)`. -/
structure ShortEllipticCurve where
  A : ℤ
  B : ℤ
  hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0

namespace ShortEllipticCurve

/-- The underlying integral Weierstrass curve over `ℤ`. -/
def toIntWeierstrass (E : ShortEllipticCurve) : WeierstrassCurve ℤ :=
  ⟨0, 0, 0, E.A, E.B⟩

/-- The quadratic twist `E_d : y² = x³ + d² A x + d³ B` over `ℚ`. -/
def quadTwist (E : ShortEllipticCurve) (d : ℤ) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, (d : ℚ) ^ 2 * (E.A : ℚ), (d : ℚ) ^ 3 * (E.B : ℚ)⟩

/-- Nonvanishing of the twisted short-model discriminant `4(d₀²A)³ + 27(d₀³B)² = d₀⁶(4A³ + 27B²)`. -/
lemma twist_disc_ne_zero {A B d₀ : ℤ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hd₀ : d₀ ≠ 0) :
    4 * (d₀ ^ 2 * A) ^ 3 + 27 * (d₀ ^ 3 * B) ^ 2 ≠ 0 := by
  have hfac : 4 * (d₀ ^ 2 * A) ^ 3 + 27 * (d₀ ^ 3 * B) ^ 2 =
      d₀ ^ 6 * (4 * A ^ 3 + 27 * B ^ 2) := by ring
  rw [hfac]
  exact mul_ne_zero (pow_ne_zero 6 hd₀) hΔ

/-- The quadratic twist `E_{d₀}` as a `ShortEllipticCurve` for any nonzero `d₀ : ℤ`. -/
def twistCurve (E : ShortEllipticCurve) (d₀ : ℤ) (hd₀ : d₀ ≠ 0) : ShortEllipticCurve :=
  ⟨d₀ ^ 2 * E.A, d₀ ^ 3 * E.B, twist_disc_ne_zero E.hΔ hd₀⟩

/-- The monic rational cubic `f(x) = x³ + A x + B` governing two-torsion. -/
noncomputable def cubicPoly (E : ShortEllipticCurve) : Polynomial ℚ :=
  X ^ 3 + C (E.A : ℚ) * X + C (E.B : ℚ)

/-- Number of roots of `f` in its splitting field fixed by `σ ∈ Gal(f/ℚ)`. -/
noncomputable def fixedRootCount (E : ShortEllipticCurve) (σ : E.cubicPoly.Gal) : ℕ :=
  Nat.card { r : E.cubicPoly.rootSet E.cubicPoly.SplittingField // σ • r = r }

/-- Proportion `δ_c` of elements of `Gal(f/ℚ)` fixing exactly `c - 1` roots of `f`
(used for `c ∈ {1, 2, 4}`). -/
noncomputable def galoisDensity (E : ShortEllipticCurve) (c : ℕ) : ℝ :=
  (Nat.card { σ : E.cubicPoly.Gal // E.fixedRootCount σ + 1 = c } : ℝ) /
    (Nat.card E.cubicPoly.Gal : ℝ)

/-- Normalized Frobenius trace `a_p = (p + 1 - #E(𝔽_p)) / √p` at a prime `p`. -/
noncomputable def ap (E : ShortEllipticCurve) (p : ℕ) : ℝ :=
  ((p : ℝ) + 1 -
    (Nat.card ((E.toIntWeierstrass.map (Int.castRingHom (ZMod p))).toAffine.Point) : ℝ)) /
      Real.sqrt (p : ℝ)

/-- Local Tamagawa factor `c_p = 1 + #{x ∈ 𝔽_p : f(x) = 0}` for good primes `p ∉ B`. -/
noncomputable def cp (E : ShortEllipticCurve) (p : ℕ) : ℕ :=
  1 + Nat.card { x : ZMod p // x ^ 3 + (E.A : ZMod p) * x + (E.B : ZMod p) = 0 }

end ShortEllipticCurve

/-! ## 2. Continuous-cohomology Tate–Shafarevich group, rank-zero set, and L-values -/

section ShaAndL

open CategoryTheory IsDedekindDomain _root_.NumberField

open scoped Classical in
/-- The natural continuous representation of `Gal(ℚ̄/ℚ)` on the discrete group `E(ℚ̄)`. -/
noncomputable def ellipticGaloisRep (W : WeierstrassCurve.Affine ℚ) :
    TopRep ℤ (Field.absoluteGaloisGroup ℚ) :=
  letI : TopologicalSpace (W.baseChange (AlgebraicClosure ℚ)).Point := ⊥
  letI : DiscreteTopology (W.baseChange (AlgebraicClosure ℚ)).Point := ⟨rfl⟩
  .of <| .ofMonoidHom {
    toFun := fun σ => {
      __ := (WeierstrassCurve.Affine.Point.map (W' := W) σ.toAlgHom).toIntLinearMap }
    map_one' := by
      ext P
      cases P <;> rfl
    map_mul' := fun σ τ => by
      ext P
      cases P <;> rfl }

/-- The Tate–Shafarevich group `Sha(W/ℚ) ⊆ H¹(G_ℚ, W(ℚ̄))` defined as the kernel of
localization at all infinite and finite places of `ℚ`. -/
noncomputable def tateShafarevich (W : WeierstrassCurve.Affine ℚ) :
    AddSubgroup (continuousCohomology 1 (ellipticGaloisRep W)) :=
  ContinuousCohomology.tateShafarevich
      (fun v : InfinitePlace ℚ => v.Completion) (ellipticGaloisRep W) 1 ⊓
    ContinuousCohomology.tateShafarevich
      (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ) (ellipticGaloisRep W) 1

/-- Order `#Sha(W/ℚ)` (equal to `Nat.card (tateShafarevich W)`). -/
noncomputable def shaOrder (W : WeierstrassCurve.Affine ℚ) : ℕ :=
  Nat.card (tateShafarevich W)

/-- Normalized Tate–Shafarevich order `S_d = #Sha(E_d/ℚ) / √|d|`. -/
noncomputable def normShaOrder (E : ShortEllipticCurve) (d : ℤ) : ℝ :=
  (shaOrder (E.quadTwist d).toAffine : ℝ) / Real.sqrt (|d| : ℝ)

/-- Entire analytic continuation of `WeierstrassCurve.LSeries W` to `ℂ`. -/
def HasEllipticLContinuation (W : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∀ s : ℂ, (3 / 2 : ℝ) < s.re → L s = W.LSeries s

/-- Finite set `R_E(X)` of signed fundamental discriminants `0 < |d| ≤ X` such that
the quadratic twist `E_d` has Mordell–Weil rank zero (`Module.rank ℤ E_d(ℚ) = 0`). -/
noncomputable def rankZeroFinset (E : ShortEllipticCurve) (X : ℝ) : Finset ℤ :=
  open scoped Classical in
  (Finset.Icc (-⌊X⌋) ⌊X⌋).filter fun d =>
    Int.IsFundamentalDiscr d ∧ 0 < |d| ∧ (|d| : ℝ) ≤ X ∧
      Module.rank ℤ (E.quadTwist d).toAffine.Point = 0

end ShaAndL

/-! ## 3. Large-deviation rate function `Ψ_λ`, center `μ_λ`, variance `σ_λ²`, and `Y_λ` -/

/-- The large-deviation rate function
`Ψ_λ(u) = u(u - 1)/2 + ∑_{c ∈ {1,2,4}} δ_c (c^{-λu} - 1)`. -/
noncomputable def Psi (E : ShortEllipticCurve) (lam u : ℝ) : ℝ :=
  u * (u - 1) / 2 +
    E.galoisDensity 1 * ((1 : ℝ) ^ (-lam * u) - 1) +
    E.galoisDensity 2 * ((2 : ℝ) ^ (-lam * u) - 1) +
    E.galoisDensity 4 * ((4 : ℝ) ^ (-lam * u) - 1)

/-- First derivative `Ψ_λ'(u)`. -/
noncomputable def PsiDeriv (E : ShortEllipticCurve) (lam u : ℝ) : ℝ :=
  u - 1 / 2 - lam *
    (E.galoisDensity 1 * Real.log 1 * (1 : ℝ) ^ (-lam * u) +
     E.galoisDensity 2 * Real.log 2 * (2 : ℝ) ^ (-lam * u) +
     E.galoisDensity 4 * Real.log 4 * (4 : ℝ) ^ (-lam * u))

/-- Predicted center coefficient `μ_λ = Ψ_λ'(0) = -1/2 - λ ∑_c δ_c log c`. -/
noncomputable def muLambda (E : ShortEllipticCurve) (lam : ℝ) : ℝ :=
  -(1 / 2 : ℝ) - lam *
    (E.galoisDensity 1 * Real.log 1 +
     E.galoisDensity 2 * Real.log 2 +
     E.galoisDensity 4 * Real.log 4)

/-- Predicted variance coefficient `σ_λ² = Ψ_λ''(0) = 1 + λ² ∑_c δ_c (log c)²`. -/
noncomputable def sigmaSqLambda (E : ShortEllipticCurve) (lam : ℝ) : ℝ :=
  1 + lam ^ 2 *
    (E.galoisDensity 1 * (Real.log 1) ^ 2 +
     E.galoisDensity 2 * (Real.log 2) ^ 2 +
     E.galoisDensity 4 * (Real.log 4) ^ 2)

/-- Predicted standard deviation coefficient `σ_λ = √(σ_λ²)`. -/
noncomputable def sigmaLambda (E : ShortEllipticCurve) (lam : ℝ) : ℝ :=
  Real.sqrt (sigmaSqLambda E lam)

/-- Double logarithm `H = log log X`. -/
noncomputable def logLog (X : ℝ) : ℝ :=
  Real.log (Real.log X)

/-- Moment exponent `k(k-1)/2 + ∑_c δ_c (c^{-b} - 1)` for `k = a + b`. -/
noncomputable def momentExponent (E : ShortEllipticCurve) (a b : ℝ) : ℝ :=
  (a + b) * (a + b - 1) / 2 +
    E.galoisDensity 1 * ((1 : ℝ) ^ (-b) - 1) +
    E.galoisDensity 2 * ((2 : ℝ) ^ (-b) - 1) +
    E.galoisDensity 4 * ((4 : ℝ) ^ (-b) - 1)

/-- Interpolated logarithmic quantity `Y_λ(d) = (1 - λ) log L_d + λ log S_d`. -/
noncomputable def YLambda (Lval Sval lam : ℝ) : ℝ :=
  (1 - lam) * Real.log Lval + lam * Real.log Sval

/-! ## 4. Quadratic character, smooth weights, and local Euler ratios -/

/-- Kronecker symbol `(d / 2)` for fundamental discriminants (and general integers `d`). -/
def kroneckerTwo (d : ℤ) : ℤ :=
  if d % 2 = 0 then 0
  else if d % 8 = 1 ∨ d % 8 = 7 then 1
  else -1

/-- Kronecker symbol `χ_d(n)` for `n : ℕ` (multiplicative extension of `jacobiSym` to even `n`). -/
def kroneckerNat (d : ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 0
  else
    let k := padicValNat 2 n
    let m := n / 2 ^ k
    (kroneckerTwo d) ^ k * jacobiSym d m

/-- On odd `n` (in particular all primes `p ∉ B` since `2 ∈ B`), `χ_d(n)` is `jacobiSym d n`. -/
def chiQuad (d : ℤ) (n : ℕ) : ℤ :=
  jacobiSym d n

/-- A smooth compactly supported weight `Φ : ℝ → ℝ` with `0 ≤ Φ`, `supp Φ ⊆ [1/2, 5/2]`,
and `Φ = 1` on `[1, 2]`. -/
structure SmoothWeight where
  Φ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ Φ
  nonneg : ∀ t : ℝ, 0 ≤ Φ t
  supp_subset : ∀ t : ℝ, t ∉ Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ) → Φ t = 0
  eq_one_on : ∀ t : ℝ, t ∈ Set.Icc (1 : ℝ) 2 → Φ t = 1

/-- Coprime squarefree progression `E(κ, a)` truncated to the support `|d| ≤ ⌊3 X⌋`. -/
noncomputable def coprimeProgFinset (N₀ : ℕ) (κ a : ℤ) (X : ℝ) : Finset ℤ :=
  open scoped Classical in
  (Finset.Icc (-⌊3 * X⌋) ⌊3 * X⌋).filter fun d =>
    0 < κ * d ∧ d ≡ a [ZMOD (N₀ : ℤ)] ∧ Squarefree d

/-- Local Euler factor ratio from Radziwiłł–Soundararajan (2015), §10.2 eq. (35) at `s = 0, v = 1`. -/
noncomputable def rs15LocalRatio (E : ShortEllipticCurve) (p k : ℕ) : ℝ :=
  if k = 0 then 1
  else
    let w : ℝ := 1 / (p : ℝ)
    let Dp : ℝ := (1 + w) ^ 2 - (E.ap p) ^ 2 * w
    let denom : ℝ := (1 - w) ^ 2 * (1 + w + w * Dp)
    if Odd k then
      ((1 - w) ^ 2 * (E.ap p * Real.sqrt w)) / denom
    else
      ((1 - w) * (1 - w ^ 2)) / denom

/-! ## 5. Cited literature input interfaces (zero axioms; all typed hypotheses) -/

/-- Local Euler factor `G_p(1; 1, 1) = (1 - 1/p)² (1 + 1/p + (1/p)((1 + 1/p)² - a_p² / p))`
at `s = 0, v = 1` from Radziwiłł–Soundararajan (2015), *Invent. Math.* 202, §10.2 eq. (35),
as a function of `p` and a minimal-model normalized Frobenius trace `apVal`. -/
noncomputable def rs15EulerFactorVal (p : ℕ) (apVal : ℝ) : ℝ :=
  let w : ℝ := 1 / (p : ℝ)
  (1 - w) ^ 2 * (1 + w + w * ((1 + w) ^ 2 - apVal ^ 2 * w))

/-- Local Euler factor `G_p(1; 1, 1)` evaluated at the displayed-model trace `E.ap p`
(used for good primes `p ∉ B`). -/
noncomputable def rs15EulerFactor (E : ShortEllipticCurve) (p : ℕ) : ℝ :=
  rs15EulerFactorVal p (E.ap p)

/-- Dirichlet-series coefficient `b_d(n)` of `-L'/L(E_d, s + 1/2)` attached to local Satake
parameters `α, β : ℕ → ℂ`: equals `(α_p^k + β_p^k).re * log p` at prime powers `n = p^k`
(`k ≥ 1`) and `0` otherwise. -/
noncomputable def satakeCoeff (α β : ℕ → ℂ) (n : ℕ) : ℝ :=
  open scoped Classical in
  if IsPrimePow n then
    let p := n.minFac
    let k := n.factorization p
    ((α p) ^ k + (β p) ^ k).re * Real.log (p : ℝ)
  else 0

/-- Cited rank-zero BSD inputs for a curve `E` and all its fundamental quadratic twists `E_d`. -/
structure RankZeroBSDInput (E : ShortEllipticCurve) where
  LCont : ℤ → ℂ → ℂ
  realPeriod : ℤ → ℝ
  tamagawaProd : ℤ → ℕ
  rootNumber : ℤ → ℤ
  has_cont : ∀ d : ℤ, Int.IsFundamentalDiscr d →
    HasEllipticLContinuation (E.quadTwist d) (LCont d)
  L_one_im : ∀ d : ℤ, Int.IsFundamentalDiscr d → (LCont d 1).im = 0
  rank_zero_iff : ∀ d : ℤ, Int.IsFundamentalDiscr d →
    (Module.rank ℤ (E.quadTwist d).toAffine.Point = 0 ↔ (LCont d 1).re ≠ 0)
  pos_imp_rootNumber : ∀ d : ℤ, Int.IsFundamentalDiscr d →
    0 < (LCont d 1).re → rootNumber d = 1
  sha_finite : ∀ d : ℤ, Int.IsFundamentalDiscr d →
    Finite (tateShafarevich (E.quadTwist d).toAffine)
  torsion_finite : ∀ d : ℤ, Int.IsFundamentalDiscr d →
    Finite (AddCommGroup.torsion (E.quadTwist d).toAffine.Point)
  realPeriod_pos : ∀ d : ℤ, Int.IsFundamentalDiscr d → 0 < realPeriod d
  tamagawaProd_pos : ∀ d : ℤ, Int.IsFundamentalDiscr d → 0 < tamagawaProd d
  exact_bsd_rank_zero : ∀ d : ℤ, Int.IsFundamentalDiscr d →
    Module.rank ℤ (E.quadTwist d).toAffine.Point = 0 →
    normShaOrder E d =
      (LCont d 1).re *
        (Nat.card (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) : ℝ) ^ 2 /
      (Real.sqrt (|d| : ℝ) * realPeriod d * (tamagawaProd d : ℝ))

/-- Cited classical and local arithmetic inputs for quadratic twists of `E`. -/
structure LocalTwistArithmeticInput (E : ShortEllipticCurve) (bsd : RankZeroBSDInput E) where
  N : ℕ
  hN : 0 < N
  B : Finset ℕ
  B_prime : ∀ p ∈ B, p.Prime
  B_contains_bad : ∀ p : ℕ, p.Prime →
    p ∣ 6 * N * (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs → p ∈ B
  epsE : ℤ
  hepsE : epsE = 1 ∨ epsE = -1
  hasse_bound : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2
  torsion_bound : ∃ C_tors : ℝ, 1 ≤ C_tors ∧
    ∀ d : ℤ, Int.IsFundamentalDiscr d →
      1 ≤ Nat.card (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) ∧
      (Nat.card (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) : ℝ) ≤ C_tors
  omega_pos : ℝ
  omega_neg : ℝ
  homega_pos : 0 < omega_pos
  homega_neg : 0 < omega_neg
  u_min : ℤ → ℕ
  hu_min_pos : ∀ d : ℤ, Int.IsFundamentalDiscr d → 1 ≤ u_min d
  period_eq : ∀ d : ℤ, Int.IsFundamentalDiscr d →
    bsd.realPeriod d =
      (u_min d : ℝ) * (if 0 < d then omega_pos else omega_neg) / Real.sqrt (|d| : ℝ)
  u_min_dvd_disc : ∀ d : ℤ, Int.IsFundamentalDiscr d →
    (u_min d) ^ 12 ∣ (16 * d ^ 6 * (4 * E.A ^ 3 + 27 * E.B ^ 2)).natAbs
  tamagawa_local : ∃ c_bad : ZMod (64 * ∏ p ∈ B, p ^ 2) → ℕ,
    (∀ z, 0 < c_bad z) ∧
    ∀ d : ℤ, Int.IsFundamentalDiscr d →
      bsd.tamagawaProd d =
        c_bad (d : ZMod (64 * ∏ p ∈ B, p ^ 2)) *
          ∏ p ∈ d.natAbs.primeFactors \ B,
            (1 + Nat.card { x : ZMod p //
              x ^ 3 + (((d / (p : ℤ)) ^ 2 * E.A : ℤ) : ZMod p) * x +
                (((d / (p : ℤ)) ^ 3 * E.B : ℤ) : ZMod p) = 0 })
  rootNumber_coprime : ∀ d : ℤ, Int.IsFundamentalDiscr d →
    Nat.Coprime d.natAbs (2 * N) →
    bsd.rootNumber d = epsE * (if d < 0 then -1 else 1) * kroneckerNat d N

/-- Cited prime-sum inputs (Section 2.2): Hasse bound, Chebyshev, Mertens, symmetric-square
Euler-product log bound at `1 + 1 / log y`, and effective Chebotarev prime counting. -/
structure PrimeSumCitedInput (E : ShortEllipticCurve) (B : Finset ℕ) where
  hasse_bound : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2
  chebyshev_pi : ∃ C_π : ℝ, 0 < C_π ∧
    ∀ t : ℝ, 2 ≤ t → ((Nat.primesLE ⌊t⌋₊).card : ℝ) ≤ C_π * t / Real.log t
  mertens_first : ∃ C_m1 : ℝ, 0 < C_m1 ∧
    ∀ y : ℝ, 2 ≤ y →
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log (p : ℝ) / (p : ℝ) ≤ C_m1 * Real.log y
  mertens_second : ∃ C_m2 : ℝ, 0 < C_m2 ∧
    ∀ y : ℝ, 3 ≤ y →
      |(∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y)| ≤ C_m2
  sym2_euler_log : ∃ C_sym : ℝ, 0 < C_sym ∧
    ∀ y : ℝ, 3 ≤ y → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      |∑ p ∈ Nat.primesLE M \ B,
        ((E.ap p) ^ 2 - 1) / (p : ℝ) ^ (1 + 1 / Real.log y)| ≤ C_sym
  chebotarev_effective : ∀ c : ℕ, c ∈ ({1, 2, 4} : Finset ℕ) →
    ∃ C_ch : ℝ, 0 < C_ch ∧
      ∀ t : ℝ, 3 ≤ t →
        |(((Nat.primesLE ⌊t⌋₊ \ B).filter fun p => E.cp p = c).card : ℝ) -
          E.galoisDensity c * (∫ u in (2 : ℝ)..t, 1 / Real.log u)| ≤
            C_ch * t / (Real.log t) ^ 2

/-- Cited twisted first-moment inputs (Radziwiłł–Soundararajan 2015, Propositions 1 and 2 at
`v = 1`, §10.2 eqs. (34)–(35)) and symmetric-square holomorphy/nonvanishing at `s = 1`. -/
structure RS15ProgressionInput (E : ShortEllipticCurve) (B : Finset ℕ) (N₀ : ℕ)
    (κ a : ℤ) (Φ : SmoothWeight) (Lval : ℤ → ℝ) where
  hB_prime : ∀ p ∈ B, p.Prime
  h2B : 2 ∈ B
  hN0_pos : 0 < N₀
  hhasse_B : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2
  c0 : ℝ
  c1 : ℝ
  c0_eq : c0 = (6 / (Real.pi ^ 2 * (N₀ : ℝ))) *
    (∏ p ∈ N₀.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹) *
    (∫ t in (0 : ℝ)..3, Φ.Φ t)
  L_sym2 : ℝ → ℝ
  L_sym2_cont : ContinuousAt L_sym2 1
  L_sym2_ne_zero : L_sym2 1 ≠ 0
  L_sym2_pos_right : ∀ s : ℝ, 1 < s → 0 < L_sym2 s
  L_a_half : ℝ
  L_a_factors : ∃ (S_a : Finset ℕ) (α β : ℕ → ℂ),
    (∀ p ∈ S_a, 2 ≤ p ∧ ‖α p‖ ≤ 1 ∧ ‖β p‖ ≤ 1 ∧
      ((α p).im = 0 ∧ (β p).im = 0 ∨ β p = starRingEnd ℂ (α p))) ∧
    (L_a_half : ℂ) = ∏ p ∈ S_a,
      ((1 - α p / (Real.sqrt (p : ℝ) : ℂ)) * (1 - β p / (Real.sqrt (p : ℝ) : ℂ)))⁻¹
  G_bad : ℝ
  G_bad_factors : ∃ (α β : ℕ → ℂ),
    (∀ p ∈ B, ‖α p‖ ≤ 1 ∧ ‖β p‖ ≤ 1 ∧
      ((α p).im = 0 ∧ (β p).im = 0 ∨ β p = starRingEnd ℂ (α p))) ∧
    (∀ p ∈ B, ¬ p ∣ N₀ → 3 ≤ p) ∧
    (G_bad : ℂ) = ∏ p ∈ B,
      if p ∣ N₀ then
        (1 - (α p) ^ 2 / (p : ℂ)) * (1 - (β p) ^ 2 / (p : ℂ)) * (1 - (α p * β p) / (p : ℂ))
      else
        (rs15EulerFactorVal p (α p + β p).re : ℂ)
  G_good : ℝ
  G_good_tendsto : Filter.Tendsto
    (fun M : ℕ => ∏ p ∈ Nat.primesLE M \ B, rs15EulerFactor E p)
    Filter.atTop (nhds G_good)
  c1_eq : c1 = (2 / (N₀ : ℝ)) * (∫ t in (0 : ℝ)..3, Φ.Φ t) *
    L_a_half * L_sym2 1 * (G_bad * G_good)
  prop1 : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    ∃ C_ε : ℝ, 0 < C_ε ∧ ∀ X : ℝ, 2 ≤ X → ∀ n : ℕ, 1 ≤ n →
      (∀ p ∈ B, ¬ p ∣ n) → (n : ℝ) ≤ X ^ ((1 / 2 : ℝ) - ε) →
      |(∑ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) * (chiQuad d n : ℝ)) -
        c0 * X * (if IsSquare n then ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) + 1) else 0)| ≤
          C_ε * X ^ ((1 / 2 : ℝ) + ε) * (n : ℝ) ^ (1 / 2 : ℝ)
  prop2 : ∀ ε : ℝ, 0 < ε → ε < 1 / 16 →
    ∃ C_ε : ℝ, 0 < C_ε ∧ ∀ X : ℝ, 2 ≤ X → ∀ n : ℕ, 1 ≤ n →
      (∀ p ∈ B, ¬ p ∣ n) → (n : ℝ) ≤ X ^ (1 / 3 : ℝ) →
      |(∑ d ∈ coprimeProgFinset N₀ κ a X,
          Φ.Φ ((κ : ℝ) * (d : ℝ) / X) * Lval d * (chiQuad d n : ℝ)) -
        c1 * X * (∏ p ∈ n.primeFactors, rs15LocalRatio E p (n.factorization p))| ≤
          C_ε * X ^ ((7 / 8 : ℝ) + ε) * (n : ℝ) ^ (3 / 8 : ℝ)

/-- Cited analytic inputs for the elliptic-curve RH upper bound (Proposition 3.1):
elliptic-curve RH, Satake parameters, Hadamard identity on `s > 1/2`, and unintegrated Mellin
explicit formula for the Riesz-1 weight `log(x / n)`. -/
structure EllipticRHExplicitInput (E : ShortEllipticCurve) (B : Finset ℕ) (N : ℕ)
    (dom : ℤ → Prop) (Lval : ℤ → ℝ) where
  C_Γ : ℝ
  C_M : ℝ
  hCΓ : 0 ≤ C_Γ
  hCM : 0 ≤ C_M
  analytic_data : ∀ d : ℤ, Int.IsFundamentalDiscr d → dom d → 0 < Lval d →
    ∃ (α β : ℕ → ℂ) (logL D_L D_L' : ℝ → ℝ) (γ : ℕ → ℝ),
      (∀ p : ℕ, p.Prime → ‖α p‖ ≤ 1 ∧ ‖β p‖ ≤ 1) ∧
      (∀ p : ℕ, p.Prime → p ∉ B →
        α p + β p = ((E.ap p * (chiQuad d p : ℝ) : ℝ) : ℂ) ∧
        α p * β p = (((chiQuad d p : ℝ) ^ 2 : ℝ) : ℂ)) ∧
      logL (1 / 2) = Real.log (Lval d) ∧
      ContinuousOn logL (Set.Ici (1 / 2 : ℝ)) ∧
      (∀ s : ℝ, 1 / 2 < s → HasDerivAt logL (-D_L s) s) ∧
      (∀ s : ℝ, 1 / 2 < s → HasDerivAt D_L (D_L' s) s) ∧
      ContinuousOn D_L' (Set.Ioi (1 / 2 : ℝ)) ∧
      Filter.Tendsto logL Filter.atTop (nhds 0) ∧
      Filter.Tendsto D_L Filter.atTop (nhds 0) ∧
      (∀ s : ℝ, 1 / 2 < s → Summable (fun k : ℕ => 1 / ((s - 1 / 2) ^ 2 + (γ k) ^ 2))) ∧
      (∀ s : ℝ, 1 / 2 < s → s ≤ 1 / 2 + 1 / Real.log 2 →
        |D_L s - (Real.log (Real.sqrt (N : ℝ) * (|d| : ℝ) / (2 * Real.pi)) -
          ∑' k : ℕ, (s - 1 / 2) / ((s - 1 / 2) ^ 2 + (γ k) ^ 2))| ≤ C_Γ) ∧
      (∀ x : ℝ, 2 ≤ x → ∀ s : ℝ, 1 / 2 < s →
        |(∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
            satakeCoeff α β n * (n : ℝ) ^ (-s) * Real.log (x / (n : ℝ))) -
          (D_L s * Real.log x + D_L' s)| ≤
          (x : ℝ) ^ ((1 / 2 : ℝ) - s) * (∑' k : ℕ, 1 / ((s - 1 / 2) ^ 2 + (γ k) ^ 2)) +
          C_M * (x : ℝ) ^ ((1 / 2 : ℝ) - s) * Real.log x)

/-- Finite set of fundamental discriminants `d₀` whose prime divisors lie in `B`. -/
noncomputable def badDiscFactors (B : Finset ℕ) : Finset ℤ :=
  open scoped Classical in
  let bound : ℤ := 8 * (∏ p ∈ B, (p : ℤ))
  (Finset.Icc (-bound) bound).filter fun d₀ =>
    Int.IsFundamentalDiscr d₀ ∧ ∀ p ∈ d₀.natAbs.primeFactors, p ∈ B

/-- Complete package of external inputs (cited literature inputs together with five Section 2–3
arithmetic/analytic sub-steps documented in `formalization.yaml`) for a rational elliptic curve `E`
and its finitely many fixed twists `E_{d₀}` (`d₀` supported on `B`) used in Theorems 1.1 and 1.2. -/
structure Paper207CitedInputs (E : ShortEllipticCurve) where
  bsd : RankZeroBSDInput E
  loc : LocalTwistArithmeticInput E bsd
  primes : PrimeSumCitedInput E loc.B
  N_twist : ℤ → ℕ
  hN_twist_one : N_twist 1 = loc.N
  hN_twist_pos : ∀ d₀ ∈ badDiscFactors loc.B, 0 < N_twist d₀
  hN_twist_B : ∀ d₀ ∈ badDiscFactors loc.B, ∀ p : ℕ, p.Prime → p ∣ N_twist d₀ → p ∈ loc.B
  Lval_twist : ℤ → ℤ → ℝ
  rootNumber_twist : ℤ → ℤ → ℤ
  hLval_twist_one : ∀ d : ℤ, Int.IsFundamentalDiscr d →
    Lval_twist 1 d = (bsd.LCont d 1).re
  hLval_twist_nonneg : ∀ d₀ ∈ badDiscFactors loc.B, ∀ d' : ℤ, Int.IsFundamentalDiscr d' →
    0 ≤ Lval_twist d₀ d'
  hLval_twist_eq : ∀ d₀ ∈ badDiscFactors loc.B, ∀ d' : ℤ, Int.IsFundamentalDiscr d' →
    (∀ p ∈ loc.B, ¬ p ∣ d'.natAbs) → Lval_twist d₀ d' = (bsd.LCont (d₀ * d') 1).re
  hroot_twist_one : ∀ d : ℤ, Int.IsFundamentalDiscr d →
    rootNumber_twist 1 d = bsd.rootNumber d
  hroot_twist_eq : ∀ d₀ ∈ badDiscFactors loc.B, ∀ d' : ℤ, Int.IsFundamentalDiscr d' →
    (∀ p ∈ loc.B, ¬ p ∣ d'.natAbs) → rootNumber_twist d₀ d' = bsd.rootNumber (d₀ * d')
  rs15 : ∀ (d₀ : ℤ), d₀ ∈ badDiscFactors loc.B → (hd₀_ne : d₀ ≠ 0) →
    let E' := E.twistCurve d₀ hd₀_ne
    let N₀ := Nat.lcm 8 (N_twist d₀)
    ∀ (κ a : ℤ), (κ = 1 ∨ κ = -1) → Nat.Coprime a.natAbs N₀ → a ≡ 1 [ZMOD 4] →
    (∀ d' : ℤ, Int.IsFundamentalDiscr d' → 0 < κ * d' → d' ≡ a [ZMOD (N₀ : ℤ)] →
      rootNumber_twist d₀ d' = 1) →
    ∀ Φ : SmoothWeight,
      RS15ProgressionInput E' loc.B N₀ κ a Φ (Lval_twist d₀)
  rh_twist : ∀ (d₀ : ℤ), d₀ ∈ badDiscFactors loc.B → (hd₀_ne : d₀ ≠ 0) →
    EllipticRHExplicitInput (E.twistCurve d₀ hd₀_ne) loc.B (N_twist d₀)
      (fun _ => True) (Lval_twist d₀)
  twist_rootNumber : ∀ (d₀ : ℤ), d₀ ∈ badDiscFactors loc.B →
    ∃ eps_d0 : ℤ, (eps_d0 = 1 ∨ eps_d0 = -1) ∧
      ∀ d' : ℤ, Int.IsFundamentalDiscr d' → Nat.Coprime d'.natAbs (2 * N_twist d₀) →
        rootNumber_twist d₀ d' =
          eps_d0 * (if d' < 0 then -1 else 1) * kroneckerNat d' (N_twist d₀)

/-! ## 6. Compared main theorems (Theorem 1.1 and Theorem 1.2) -/

namespace Paper

/-- **Theorem 1.1 (Mixed moments).**
Given a rational elliptic curve `E` with short integral model `y² = x³ + A x + B`, the explicit
cited arithmetic and analytic inputs `inp : Paper207CitedInputs E` (rank-zero BSD formula and
finiteness of `Sha`, local twist arithmetic, prime-sum estimates, twisted first-moment asymptotics,
and elliptic-curve RH explicit formula), and fixed real exponents `a, b ≥ 0` with `k = a + b > 0`,
there exist constants `0 < c ≤ C` and `X₀ ≥ 3` such that for all `X ≥ X₀`,
`c X (log X)^{k(k-1)/2 + ∑_c δ_c(c^{-b} - 1)} ≤ ∑_{d ∈ R_E(X)} L_d^a S_d^b ≤ C X (log X)^{...}`. -/
theorem thm_1_1_mixed_moments (E : ShortEllipticCurve) (inp : Paper207CitedInputs E)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < a + b) :
    ∃ (c C X₀ : ℝ), 0 < c ∧ c ≤ C ∧ 3 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        c * X * (Real.log X) ^ (momentExponent E a b) ≤
          (∑ d ∈ rankZeroFinset E X,
            ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b) ∧
        (∑ d ∈ rankZeroFinset E X,
            ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b) ≤
          C * X * (Real.log X) ^ (momentExponent E a b) := by
  sorry

/-- **Theorem 1.2 (Upper tails).**
Given a rational elliptic curve `E` with short integral model `y² = x³ + A x + B`, the explicit
cited arithmetic and analytic inputs `inp : Paper207CitedInputs E` (rank-zero BSD formula and
finiteness of `Sha`, local twist arithmetic, prime-sum estimates, twisted first-moment asymptotics,
and elliptic-curve RH explicit formula), and fixed `λ ∈ [0, 1]` and `A > 0`, there exist constants
`0 < c ≤ C` and `X₀ ≥ 16` such that uniformly for all `X ≥ X₀` and all `V` with
`σ_λ √H ≤ V ≤ A H` (where `H = log log X`), if `u > 0` solves `Ψ_λ'(u) = μ_λ + V / H`, then
`c (X / (1 + u √H)) exp(H [Ψ_λ(u) - u Ψ_λ'(u)]) ≤ #{d ∈ R_E(X) : Y_λ(d) ≥ μ_λ H + V} ≤ C ...`. -/
theorem thm_1_2_upper_tails (E : ShortEllipticCurve) (inp : Paper207CitedInputs E)
    {lam A : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hA : 0 < A) :
    ∃ (c C X₀ : ℝ), 0 < c ∧ c ≤ C ∧ 16 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        let H := logLog X
        ∀ V u : ℝ,
          sigmaLambda E lam * Real.sqrt H ≤ V →
          V ≤ A * H →
          0 < u →
          PsiDeriv E lam u = muLambda E lam + V / H →
          let cnt : ℝ :=
            (((rankZeroFinset E X).filter fun d =>
              muLambda E lam * H + V ≤
                YLambda (inp.bsd.LCont d 1).re (normShaOrder E d) lam).card : ℝ)
          let target : ℝ :=
            (X / (1 + u * Real.sqrt H)) *
              Real.exp (H * (Psi E lam u - u * PsiDeriv E lam u))
          c * target ≤ cnt ∧ cnt ≤ C * target := by
  sorry

end Paper

end ShaTwistTails
