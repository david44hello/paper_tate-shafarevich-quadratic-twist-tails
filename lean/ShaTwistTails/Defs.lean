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
# Core definitions and cited arithmetic/analytic inputs for quadratic twist tails

This file defines all mathematical objects appearing in the main theorems and supporting results:
- Short integral Weierstrass models of rational elliptic curves and their quadratic twists `E_d`;
- Galois splitting densities `δ_1, δ_2, δ_4` of the two-torsion cubic `f(x) = x³ + A x + B`;
- The rank-zero fundamental discriminant family `R_E(X)`, analytic continuations of `L(E_d, s)`,
  the continuous-cohomology Tate–Shafarevich group `Sha(E_d/ℚ)`, and the normalized order `S_d`;
- The large-deviation rate function `Ψ_λ(u)`, center `μ_λ`, variance `σ_λ²`, and interpolation `Y_λ`;
- Local prime data `a_p, c_p, χ_d(n), D(d), P(x, d)`, prime-block decompositions, finite-space
  independent probability laws `E_0, E_1`, and smooth progression measures `ν_0, ν_1`;
- Typed interfaces for the cited published/preprint results used as inputs.

## Attribution
The continuous-cohomology definition `tateShafarevich` for `WeierstrassCurve.Affine` follows the
standard formulation over `Mathlib`'s `ContinuousCohomology.tateShafarevich` (Edison Xie and
David Kurniadi Angdinata, Apache-2.0) and the `ShaFiniteness` comparator convention
(`ShaFiniteness/Comparator.lean`, Apache-2.0).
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

/-- The underlying Weierstrass curve over `ℚ`. -/
def toWeierstrass (E : ShortEllipticCurve) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, (E.A : ℚ), (E.B : ℚ)⟩

/-- The underlying integral Weierstrass curve over `ℤ`. -/
def toIntWeierstrass (E : ShortEllipticCurve) : WeierstrassCurve ℤ :=
  ⟨0, 0, 0, E.A, E.B⟩

/-- The quadratic twist `E_d : y² = x³ + d² A x + d³ B` over `ℚ`. -/
def quadTwist (E : ShortEllipticCurve) (d : ℤ) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, (d : ℚ) ^ 2 * (E.A : ℚ), (d : ℚ) ^ 3 * (E.B : ℚ)⟩

/-- The integral quadratic twist `E_d : y² = x³ + d² A x + d³ B` over `ℤ`. -/
def quadTwistInt (E : ShortEllipticCurve) (d : ℤ) : WeierstrassCurve ℤ :=
  ⟨0, 0, 0, d ^ 2 * E.A, d ^ 3 * E.B⟩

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

/-- Second derivative `Ψ_λ''(u)`. -/
noncomputable def PsiDeriv2 (E : ShortEllipticCurve) (lam u : ℝ) : ℝ :=
  1 + lam ^ 2 *
    (E.galoisDensity 1 * (Real.log 1) ^ 2 * (1 : ℝ) ^ (-lam * u) +
     E.galoisDensity 2 * (Real.log 2) ^ 2 * (2 : ℝ) ^ (-lam * u) +
     E.galoisDensity 4 * (Real.log 4) ^ 2 * (4 : ℝ) ^ (-lam * u))

/-- Third derivative `Ψ_λ'''(u)`. -/
noncomputable def PsiDeriv3 (E : ShortEllipticCurve) (lam u : ℝ) : ℝ :=
  -(lam ^ 3 *
    (E.galoisDensity 1 * (Real.log 1) ^ 3 * (1 : ℝ) ^ (-lam * u) +
     E.galoisDensity 2 * (Real.log 2) ^ 3 * (2 : ℝ) ^ (-lam * u) +
     E.galoisDensity 4 * (Real.log 4) ^ 3 * (4 : ℝ) ^ (-lam * u)))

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

/-! ## 4. Quadratic character, prime sums, smooth weights, and independent laws -/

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

/-- Prime-divisor Tamagawa sum `D(d) = ∑_{p ∣ d, p ∉ B} log c_p`. -/
noncomputable def D_sum (E : ShortEllipticCurve) (B : Finset ℕ) (d : ℤ) : ℝ :=
  ∑ p ∈ d.natAbs.primeFactors \ B, Real.log (E.cp p : ℝ)

/-- Smoothing weight `w_x(n) = n^{-1 / log x} (1 - log n / log x)_+`. -/
noncomputable def wSmooth (x : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-(1 / Real.log x)) * max 0 (1 - Real.log (n : ℝ) / Real.log x)

/-- Smoothed prime sum `P(x, d)` from Section 3. -/
noncomputable def P_sum (E : ShortEllipticCurve) (B : Finset ℕ) (x : ℝ) (d : ℤ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊ \ B,
    (E.ap p * (chiQuad d p : ℝ) / Real.sqrt (p : ℝ) * wSmooth x p +
     ((E.ap p) ^ 2 - 2) * ((chiQuad d p : ℝ) ^ 2) / (2 * (p : ℝ)) * wSmooth x (p ^ 2))

/-- Prime-only part `P'(x, d)` of `P(x, d)` (omitting prime-square terms). -/
noncomputable def P_prime (E : ShortEllipticCurve) (B : Finset ℕ) (x : ℝ) (d : ℤ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊ \ B,
    E.ap p * (chiQuad d p : ℝ) / Real.sqrt (p : ℝ) * wSmooth x p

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

/-- Normalized progression average `∫ F dν_r` for `r = 0` (`L_d^0 = 1`) and `r = 1` (`L_d^1 = L_d`). -/
noncomputable def progAvg (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) (M_r X : ℝ)
    (Lval : ℤ → ℝ) (r : Fin 2) (F : ℤ → ℝ) : ℝ :=
  M_r⁻¹ * ∑ d ∈ coprimeProgFinset N₀ κ a X,
    Φ.Φ ((κ : ℝ) * (d : ℝ) / X) * (if r = 0 then 1 else Lval d) * F d

/-- Three-valued assignment `val3 : Fin 3 → ℤ` mapping `0 ↦ 0, 1 ↦ 1, 2 ↦ -1`. -/
def val3 : Fin 3 → ℤ := ![0, 1, -1]

/-- Ordinary local distribution `P_0(ξ_p = x)` at prime `p`. -/
noncomputable def prob0 (p : ℕ) (x : ℤ) : ℝ :=
  if x = 0 then 1 / ((p : ℝ) + 1)
  else if x = 1 ∨ x = -1 then (p : ℝ) / (2 * ((p : ℝ) + 1))
  else 0

/-- Tilting factor `F_p(x) = (1 - a_p x / √p + x² / p)⁻¹`. -/
noncomputable def tiltF (E : ShortEllipticCurve) (p : ℕ) (x : ℤ) : ℝ :=
  (1 - E.ap p * (x : ℝ) / Real.sqrt (p : ℝ) + (x : ℝ) ^ 2 / (p : ℝ))⁻¹

/-- Normalization constant `∑_{x ∈ {0,1,-1}} P_0(ξ_p = x) F_p(x)` for the tilted law `E_1`. -/
noncomputable def norm1 (E : ShortEllipticCurve) (p : ℕ) : ℝ :=
  prob0 p 0 * tiltF E p 0 + prob0 p 1 * tiltF E p 1 + prob0 p (-1) * tiltF E p (-1)

/-- Tilted local distribution `P_1(ξ_p = x)` at prime `p`. -/
noncomputable def prob1 (E : ShortEllipticCurve) (p : ℕ) (x : ℤ) : ℝ :=
  prob0 p x * tiltF E p x / norm1 E p

/-- Unified local distribution `P_r(ξ_p = x)` for `r ∈ {0, 1}`. -/
noncomputable def probR (E : ShortEllipticCurve) (r : Fin 2) (p : ℕ) (x : ℤ) : ℝ :=
  if r = 0 then prob0 p x else prob1 E p x

/-- Single-prime independent expectation `E_r[g(ξ_p)]`. -/
noncomputable def indepExpSingle (E : ShortEllipticCurve) (r : Fin 2) (p : ℕ)
    (g : ℤ → ℝ) : ℝ :=
  ∑ i : Fin 3, probR E r p (val3 i) * g (val3 i)

/-- Finite-product independent expectation `E_r[g]` over a finite set of primes `S`. -/
noncomputable def indepExp (E : ShortEllipticCurve) (r : Fin 2) (S : Finset ℕ)
    (g : (S → Fin 3) → ℝ) : ℝ :=
  ∑ assign : S → Fin 3, (∏ p : S, probR E r p.1 (val3 (assign p))) * g assign

/-- Independent monomial expectation `E_r[ξ(n)] = ∏_{p ∣ n} E_r[ξ_p^{v_p(n)}]`. -/
noncomputable def indepMonomialExp (E : ShortEllipticCurve) (r : Fin 2) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, indepExpSingle E r p (fun x => (x : ℝ) ^ (n.factorization p))

/-- Local Euler factor ratio from Radziwiłł–Soundararajan (2015), §10.2 eq. (35) at `s = 0, v = 1`:
for a prime `p` and exponent `k`, returns `1` at `k = 0`, and for `k ≥ 1`,
- unrestricted factor `G_p(1; 1, 1) = (1 - w)² (1 + w + w D_p)`,
- odd exponent factor `(1 - w)² · a_p √w`,
- positive even exponent factor `(1 - w) (1 - w²)`,
where `w = 1/p` and `D_p = (1 + w)² - a_p² w`. -/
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

/-! ## 5. Prime-block parameters and truncated Taylor polynomials (Sections 4–5) -/

/-- Even Taylor polynomial `T_m(z) = ∑_{h=0}^m z^h / h!`. -/
noncomputable def taylorPoly (m : ℕ) (z : ℝ) : ℝ :=
  ∑ h ∈ Finset.range (m + 1), z ^ h / (Nat.factorial h : ℝ)

/-- Complex Taylor polynomial `T_m(z) = ∑_{h=0}^m z^h / h!`. -/
noncomputable def taylorPolyC (m : ℕ) (z : ℂ) : ℂ :=
  ∑ h ∈ Finset.range (m + 1), z ^ h / (Nat.factorial h : ℂ)

/-- Block exponent `θ_i = 2^(i - 1) H^(-4)` for 1-indexed block `i ≥ 1`. -/
noncomputable def blockTheta (H : ℝ) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ (i - 1) * H ^ (-4 : ℤ)

/-- Block cutoff `x_i = X^{θ_i}` (with `x_0 = 1`). -/
noncomputable def blockX (X : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 1 else X ^ (blockTheta (logLog X) i)

/-- Largest block index `J ≥ 1` with `2^(J-1) * H^(-4) ≤ δ`, computed via
`Nat.floor (log(δ H^4) / log 2) + 1` when `H^(-4) ≤ δ` (0 if none). -/
noncomputable def blockJ (H δ : ℝ) : ℕ :=
  if H ^ (-4 : ℤ) ≤ δ then
    ⌊Real.log (δ * H ^ 4) / Real.log 2⌋₊ + 1
  else 0

/-- Even Taylor degree `m_i = 2 ⌈θ_i^{-3/4} / 2⌉`. -/
noncomputable def blockM (H : ℝ) (i : ℕ) : ℕ :=
  2 * ⌈(blockTheta H i) ^ (-(3 / 4 : ℝ)) / 2⌉₊

/-- Double log at block `j`: `H_j = log log x_j`. -/
noncomputable def blockH (X : ℝ) (j : ℕ) : ℝ :=
  logLog (blockX X j)

/-- Prime block `B_i = {p ∉ B : x_{i-1} < p ≤ x_i}`. -/
noncomputable def primeBlock (B : Finset ℕ) (X : ℝ) (i : ℕ) : Finset ℕ :=
  (Nat.primesLE ⌊blockX X i⌋₊ \ Nat.primesLE ⌊blockX X (i - 1)⌋₊) \ B

/-- Block prime sum `P_i^{(j)}` evaluated on an arbitrary character assignment `χ : ℕ → ℤ`. -/
noncomputable def blockP (E : ShortEllipticCurve) (B : Finset ℕ) (X : ℝ)
    (j i : ℕ) (χ : ℕ → ℤ) : ℝ :=
  let xj := blockX X j
  ∑ p ∈ primeBlock B X i,
    (E.ap p * (χ p : ℝ) / Real.sqrt (p : ℝ) * wSmooth xj p +
     ((E.ap p) ^ 2 - 2) * ((χ p : ℝ) ^ 2) / (2 * (p : ℝ)) * wSmooth xj (p ^ 2))

/-- Block Tamagawa sum `D_i` evaluated on `χ : ℕ → ℤ`. -/
noncomputable def blockD (E : ShortEllipticCurve) (B : Finset ℕ) (X : ℝ)
    (i : ℕ) (χ : ℕ → ℤ) : ℝ :=
  ∑ p ∈ primeBlock B X i, Real.log (E.cp p : ℝ) * (1 - (χ p : ℝ) ^ 2)

/-- Combined block sum `S_i = P_i - λ D_i`. -/
noncomputable def blockS (E : ShortEllipticCurve) (B : Finset ℕ) (X lam : ℝ)
    (j i : ℕ) (χ : ℕ → ℤ) : ℝ :=
  blockP E B X j i χ - lam * blockD E B X i χ

/-- Prefix sum `S^{[n]} = ∑_{i=1}^n S_i` (with fixed smoothing cutoff `j`). -/
noncomputable def prefixS (E : ShortEllipticCurve) (B : Finset ℕ) (X lam : ℝ)
    (j n : ℕ) (χ : ℕ → ℤ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, blockS E B X lam j i χ

/-- Block Taylor weight `W_i = T_{m_i}((u - r) P_i) · T_{m_i}(-u λ D_i)`. -/
noncomputable def blockW (E : ShortEllipticCurve) (B : Finset ℕ) (X u lam : ℝ)
    (r : Fin 2) (j i : ℕ) (χ : ℕ → ℤ) : ℝ :=
  let m := blockM (logLog X) i
  taylorPoly m ((u - (r.1 : ℝ)) * blockP E B X j i χ) *
    taylorPoly m (-u * lam * blockD E B X i χ)

/-- Extend a finite block assignment `assign : S → Fin 3` to `ℕ → ℤ` (0 outside `S`). -/
noncomputable def extAssign (S : Finset ℕ) (assign : S → Fin 3) (p : ℕ) : ℤ :=
  open scoped Classical in
  if h : p ∈ S then val3 (assign ⟨p, h⟩) else 0

/-- Independent normalizer `Z_i = E_r[W_i]`. -/
noncomputable def blockZ (E : ShortEllipticCurve) (B : Finset ℕ) (X u lam : ℝ)
    (r : Fin 2) (j i : ℕ) : ℝ :=
  let S := primeBlock B X i
  indepExp E r S fun assign => blockW E B X u lam r j i (extAssign S assign)

/-- Normalized block weight `W_i / Z_i`. -/
noncomputable def blockWNorm (E : ShortEllipticCurve) (B : Finset ℕ) (X u lam : ℝ)
    (r : Fin 2) (j i : ℕ) (χ : ℕ → ℤ) : ℝ :=
  blockW E B X u lam r j i χ / blockZ E B X u lam r j i

/-- Product of normalized block weights `W^{[n]} = ∏_{i=1}^n W_i / Z_i`. -/
noncomputable def prefixWNorm (E : ShortEllipticCurve) (B : Finset ℕ) (X u lam : ℝ)
    (r : Fin 2) (j n : ℕ) (χ : ℕ → ℤ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 n, blockWNorm E B X u lam r j i χ

/-- A character polynomial `∑_{n ∈ supp} coeff n · χ(n)` on primes outside `B`, with
explicit length bound and coefficient-norm bound (`∑ |coeff n|`). -/
structure CharPoly (B : Finset ℕ) where
  supp : Finset ℕ
  coeff : ℕ → ℝ
  coprime_B : ∀ n ∈ supp, 1 ≤ n ∧ ∀ p ∈ B, ¬ p ∣ n

namespace CharPoly

/-- Evaluate a character polynomial at an assignment `χ : ℕ → ℤ` (multiplicatively on prime factors). -/
noncomputable def eval {B : Finset ℕ} (P : CharPoly B) (χ : ℕ → ℤ) : ℝ :=
  ∑ n ∈ P.supp, P.coeff n * ∏ p ∈ n.primeFactors, (χ p : ℝ) ^ (n.factorization p)

/-- Coefficient norm `∑_{n ∈ supp} |coeff n|`. -/
noncomputable def coeffNorm {B : Finset ℕ} (P : CharPoly B) : ℝ :=
  ∑ n ∈ P.supp, |P.coeff n|

/-- Length `max_{n ∈ supp} n` (0 if empty). -/
def length {B : Finset ℕ} (P : CharPoly B) : ℕ :=
  P.supp.sup id

/-- Independent expectation `E_r[P] = ∑_{n ∈ supp} coeff n · E_r[ξ(n)]`. -/
noncomputable def indepMean {B : Finset ℕ} (P : CharPoly B) (E : ShortEllipticCurve)
    (r : Fin 2) : ℝ :=
  ∑ n ∈ P.supp, P.coeff n * indepMonomialExp E r n

/-- Supported only on primes strictly greater than `x_n`. -/
def supportedAbove {B : Finset ℕ} (P : CharPoly B) (x : ℝ) : Prop :=
  ∀ n ∈ P.supp, ∀ p ∈ n.primeFactors, x < (p : ℝ)

/-- Nonnegative on all `{-1, 0, 1}`-valued prime assignments. -/
def nonnegOnAssign {B : Finset ℕ} (P : CharPoly B) : Prop :=
  ∀ χ : ℕ → ℤ, (∀ p : ℕ, χ p = 0 ∨ χ p = 1 ∨ χ p = -1) → 0 ≤ P.eval χ

end CharPoly

/-! ## 6. Cited literature input interfaces (zero axioms; all typed hypotheses) -/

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

/-- Cited rank-zero BSD inputs for a curve `E` and all its fundamental quadratic twists `E_d`:
- Rank equality `[OAI386BSD]` (Thm 1.1);
- Finiteness of `Sha` `[OAI386Sha]` (Thm 1.1);
- Finiteness of rational torsion (Mordell–Weil theorem, Silverman *AEC* Ch. VIII Thm 6.7);
- Exact rank-zero BSD leading-term formula `[OAI002BSD]` (Thm 1.1, (1.2)). -/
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

namespace RankZeroBSDInput

/-- Nonnegativity `L(E_d, 1) ≥ 0` on fundamental discriminants, proved from the exact
rank-zero BSD leading-term formula (`normShaOrder ≥ 0`, positive period/Tamagawa/torsion). -/
lemma L_one_nonneg {E : ShortEllipticCurve} (bsd : RankZeroBSDInput E)
    (d : ℤ) (hd : Int.IsFundamentalDiscr d) :
    0 ≤ (bsd.LCont d 1).re := by
  by_cases h0 : (bsd.LCont d 1).re = 0
  · exact h0.symm.le
  · have hrank : Module.rank ℤ (E.quadTwist d).toAffine.Point = 0 :=
      (bsd.rank_zero_iff d hd).mpr h0
    have hbsd := bsd.exact_bsd_rank_zero d hd hrank
    have hS_nn : 0 ≤ normShaOrder E d := by
      unfold normShaOrder
      exact div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    haveI : Finite (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) :=
      bsd.torsion_finite d hd
    haveI : Nonempty (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) :=
      ⟨⟨0, AddSubgroup.zero_mem _⟩⟩
    have ht_pos : (0 : ℝ) <
        (Nat.card (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) : ℝ) :=
      Nat.cast_pos.mpr Nat.card_pos
    have hd_pos : (0 : ℝ) < (|d| : ℝ) := by
      exact_mod_cast abs_pos.mpr hd.ne_zero
    have hden_pos : 0 < Real.sqrt (|d| : ℝ) * bsd.realPeriod d * (bsd.tamagawaProd d : ℝ) :=
      mul_pos (mul_pos (Real.sqrt_pos.mpr hd_pos) (bsd.realPeriod_pos d hd))
        (Nat.cast_pos.mpr (bsd.tamagawaProd_pos d hd))
    have hmul : 0 ≤ (bsd.LCont d 1).re *
        (Nat.card (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) : ℝ) ^ 2 := by
      have h1 := mul_nonneg (hbsd ▸ hS_nn) hden_pos.le
      rwa [div_mul_cancel₀ _ hden_pos.ne'] at h1
    exact nonneg_of_mul_nonneg_left hmul (sq_pos_of_pos ht_pos)

end RankZeroBSDInput

/-- Cited classical and local arithmetic inputs for quadratic twists of `E`:
- Hasse bound `|a_p| ≤ 2` (Silverman *AEC* Ch. V Thm 1.1);
- Uniformly bounded torsion across quadratic twists (Mazur 1977, *Publ. Math. IHÉS* 47, Thm 8);
- Global minimal Weierstrass scaling `u_min d` (`u_min^12 ∣ Δ(E_d)`) and real-period change of
  variables `Ω(E_d) = u_min(d) · Ω_{sgn(d)} / √|d|` (Silverman *AEC* Ch. III §1, Ch. VII Prop. 1.3,
  Ch. VIII Cor. 8.3);
- Local Tamagawa product at good primes `p ∉ B` via Tate's algorithm auxiliary cubic
  `[LocalData]` (Barrios et al., Thm 4.1 Case 3 & Table 4, type `I_0` and `v(d) = 1`) and
  local square-class dependence at `p ∈ B` (modulo `64 ∏_{p ∈ B} p²`);
- Root number formula `ε(E_d) = ε(E) χ_d(-N)` for `(d, 2N) = 1`.
Note: `B` is strictly a finite set of primes (`B_prime`), containing all prime divisors of
`6 N (4 A³ + 27 B²)`; `c_p ∈ {1, 2, 4}`, period scaling `√|d| Ω(E_d) ≍ 1`, and Tamagawa
factorization `∏ c_p(E_d) ≍ ∏_{p ∣ d, p ∉ B} E.cp p` are all proved in Lean (`Arithmetic.lean`). -/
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

/-- Cited prime-sum inputs (Section 2.2):
- Hasse bound `|a_p| ≤ 2` outside `B` (Silverman *AEC* Ch. V Thm 1.1);
- Mertens' first and second estimates and Chebyshev upper bound `π(t) ≪ t / log t`;
- Symmetric-square Euler-product log bound at `1 + 1 / log y` from `[OAI386RH]`
  (Def 1.2 & Thm 1.3);
- Effective Chebotarev prime counting `[LO77]` (Lagarias–Odlyzko 1977, Thm 1.3). -/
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

/-- Cited twisted first-moment inputs `[RS15]` (Radziwiłł–Soundararajan, *Invent. Math.* 202,
2015, Propositions 1 and 2 at `v = 1`, §10.2 eqs. (34)–(35)) and symmetric-square holomorphy /
nonvanishing at `s = 1` (`[OAI386RH]` Def 1.2 & Thm 1.3; positivity for `s > 1` by Shimura 1975 /
Gelbart–Jacquet 1978) for a coprime positive-root-number progression `E(κ, a)`.
Positivity of the leading constants `c0 > 0` (`hc0`) and `c1 > 0` (`hc1`) is proved in Lean
from these cited formulas (see `RS15ProgressionInput.hc0` and `RS15ProgressionInput.hc1`). -/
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

namespace RS15ProgressionInput

private lemma smoothWeight_integral_pos (Φ : SmoothWeight) :
    0 < ∫ t in (0 : ℝ)..3, Φ.Φ t := by
  have hcont : Continuous Φ.Φ := Φ.smooth.continuous
  have hint01 : IntervalIntegrable Φ.Φ MeasureTheory.volume 0 1 := hcont.intervalIntegrable 0 1
  have hint12 : IntervalIntegrable Φ.Φ MeasureTheory.volume 1 2 := hcont.intervalIntegrable 1 2
  have hint23 : IntervalIntegrable Φ.Φ MeasureTheory.volume 2 3 := hcont.intervalIntegrable 2 3
  have hint02 : IntervalIntegrable Φ.Φ MeasureTheory.volume 0 2 := hcont.intervalIntegrable 0 2
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint01 hint12
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hint02 hint23
  have h01 : 0 ≤ ∫ t in (0 : ℝ)..1, Φ.Φ t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => Φ.nonneg t)
  have h23 : 0 ≤ ∫ t in (2 : ℝ)..3, Φ.Φ t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => Φ.nonneg t)
  have h12 : ∫ t in (1 : ℝ)..2, Φ.Φ t = 1 := by
    calc ∫ t in (1 : ℝ)..2, Φ.Φ t
        = ∫ _t in (1 : ℝ)..2, (1 : ℝ) :=
          intervalIntegral.integral_congr fun t ht => by
            rw [Set.uIcc_of_le (by norm_num)] at ht
            exact Φ.eq_one_on t ht
      _ = 1 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  linarith

private lemma local_pair_factor_pos {r : ℝ} (hr : 1 < r) {α β : ℂ}
    (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1)
    (hconj : (α.im = 0 ∧ β.im = 0) ∨ β = starRingEnd ℂ α) :
    let z : ℂ := (1 - α / (r : ℂ)) * (1 - β / (r : ℂ))
    z.im = 0 ∧ 0 < z.re := by
  intro z
  have hr_pos : 0 < r := by linarith
  rcases hconj with ⟨hαi, hβi⟩ | hβeq
  · have hαeq : α = (α.re : ℂ) := Complex.ext rfl (by simp [hαi])
    have hβeq' : β = (β.re : ℂ) := Complex.ext rfl (by simp [hβi])
    have hz_eq : z = (((1 - α.re / r) * (1 - β.re / r) : ℝ) : ℂ) := by
      dsimp only [z]; rw [hαeq, hβeq']; push_cast; rfl
    rw [hz_eq, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, mul_pos ?_ ?_⟩
    · have h1 : α.re ≤ 1 := le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm α)) hα
      have h2 : α.re / r < 1 := (div_lt_one hr_pos).mpr (lt_of_le_of_lt h1 hr)
      linarith
    · have h1 : β.re ≤ 1 := le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm β)) hβ
      have h2 : β.re / r < 1 := (div_lt_one hr_pos).mpr (lt_of_le_of_lt h1 hr)
      linarith
  · let w : ℂ := 1 - α / (r : ℂ)
    have hconj_w : 1 - β / (r : ℂ) = starRingEnd ℂ w := by
      dsimp only [w]
      rw [hβeq, map_sub, map_one, map_div₀, Complex.conj_ofReal]
    have hz_eq : z = (Complex.normSq w : ℂ) := by
      dsimp only [z]
      rw [hconj_w, Complex.mul_conj]
    rw [hz_eq, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, Complex.normSq_pos.mpr ?_⟩
    intro hw0
    have h1 : (1 : ℂ) = α / (r : ℂ) := sub_eq_zero.mp hw0
    have hn := congr_arg norm h1
    rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] at hn
    have hle : ‖α‖ / r ≤ 1 / r := div_le_div_of_nonneg_right hα hr_pos.le
    have hlt : 1 / r < 1 := (div_lt_one hr_pos).mpr hr
    linarith

private lemma ofReal_prod_pos {ι : Type*} (s : Finset ι) (f : ι → ℂ) (x : ℝ)
    (hf : ∀ i ∈ s, (f i).im = 0 ∧ 0 < (f i).re)
    (hx : (x : ℂ) = ∏ i ∈ s, f i) :
    0 < x := by
  have hprod : ∏ i ∈ s, f i = ((∏ i ∈ s, (f i).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro i hi
    exact Complex.ext rfl (by simp [(hf i hi).1])
  rw [hprod] at hx
  have hxeq : x = ∏ i ∈ s, (f i).re := Complex.ofReal_injective hx
  rw [hxeq]
  exact Finset.prod_pos fun i hi => (hf i hi).2

private lemma rs15EulerFactorVal_ge_exp {p : ℕ} {apVal : ℝ}
    (hp3 : 3 ≤ p) (hap : |apVal| ≤ 2) :
    Real.exp (-18 / (p : ℝ) ^ 2) ≤ rs15EulerFactorVal p apVal := by
  unfold rs15EulerFactorVal
  set w : ℝ := 1 / (p : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hw_pos : 0 < w := by positivity
  have hw_le : w ≤ 1 / 3 := by
    dsimp only [w]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp3)
  have ha2_nn : 0 ≤ apVal ^ 2 := sq_nonneg _
  have ha2_le : apVal ^ 2 ≤ 4 := by
    rw [← sq_abs apVal]
    exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hap 2) (by norm_num)
  have hexpand : (1 - w) ^ 2 * (1 + w + w * ((1 + w) ^ 2 - apVal ^ 2 * w)) =
      1 - (1 + apVal ^ 2) * w ^ 2 + (2 * apVal ^ 2 - 1) * w ^ 3 -
        apVal ^ 2 * w ^ 4 + w ^ 5 := by ring
  rw [hexpand]
  have hge_poly : 1 - 6 * w ^ 2 ≤
      1 - (1 + apVal ^ 2) * w ^ 2 + (2 * apVal ^ 2 - 1) * w ^ 3 -
        apVal ^ 2 * w ^ 4 + w ^ 5 := by
    have h1 : (1 + apVal ^ 2) * w ^ 2 ≤ 5 * w ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg w)
    have h2 : -((1 / 3 : ℝ) * w ^ 2) ≤ (2 * apVal ^ 2 - 1) * w ^ 3 := by
      have hw3 : w ^ 3 ≤ (1 / 3 : ℝ) * w ^ 2 := by
        calc w ^ 3 = w * w ^ 2 := by ring
          _ ≤ (1 / 3 : ℝ) * w ^ 2 := mul_le_mul_of_nonneg_right hw_le (sq_nonneg w)
      have ha_ge : (-1 : ℝ) ≤ 2 * apVal ^ 2 - 1 := by linarith
      have hm := mul_le_mul_of_nonneg_right ha_ge (pow_nonneg hw_pos.le 3)
      linarith
    have h3 : apVal ^ 2 * w ^ 4 ≤ (4 / 9 : ℝ) * w ^ 2 := by
      have hw2 : w ^ 2 ≤ 1 / 9 := by
        have := pow_le_pow_left₀ hw_pos.le hw_le 2; linarith
      have hw4 : w ^ 4 ≤ (1 / 9 : ℝ) * w ^ 2 := by
        calc w ^ 4 = w ^ 2 * w ^ 2 := by ring
          _ ≤ (1 / 9 : ℝ) * w ^ 2 := mul_le_mul_of_nonneg_right hw2 (sq_nonneg w)
      exact le_trans (mul_le_mul ha2_le hw4 (by positivity) (by norm_num)) (by linarith)
    have h4 : 0 ≤ w ^ 5 := by positivity
    have hw2_nn : 0 ≤ w ^ 2 := sq_nonneg w
    linarith
  have hden_ge : (1 / 3 : ℝ) ≤ 1 - 6 * w ^ 2 := by nlinarith
  have hprod_ge : 1 ≤ Real.exp (18 * w ^ 2) * (1 - 6 * w ^ 2) := by
    have h1 : 1 ≤ (1 + 18 * w ^ 2) * (1 - 6 * w ^ 2) := by nlinarith
    have h2 : 1 + 18 * w ^ 2 ≤ Real.exp (18 * w ^ 2) := by
      linarith [Real.add_one_le_exp (18 * w ^ 2)]
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (by linarith))
  have hexp_le : Real.exp (-(18 * w ^ 2)) ≤ 1 - 6 * w ^ 2 := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have harg : -18 / (p : ℝ) ^ 2 = -(18 * w ^ 2) := by
    dsimp only [w]; field_simp [hp_pos.ne']
  rw [harg]
  exact le_trans hexp_le hge_poly

private lemma rs15EulerFactor_ge_exp (E : ShortEllipticCurve) {p : ℕ}
    (hp3 : 3 ≤ p) (hap : |E.ap p| ≤ 2) :
    Real.exp (-18 / (p : ℝ) ^ 2) ≤ rs15EulerFactor E p :=
  rs15EulerFactorVal_ge_exp hp3 hap

private lemma sum_inv_sq_primes_le_one (B : Finset ℕ) (M : ℕ) :
    ∑ p ∈ Nat.primesLE M \ B, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  have hsub : Nat.primesLE M \ B ⊆ Finset.Icc 2 M := by
    intro p hp
    have h1 := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
    exact Finset.mem_Icc.mpr ⟨h1.2.two_le, Nat.lt_succ_iff.mp h1.1⟩
  calc ∑ p ∈ Nat.primesLE M \ B, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ m ∈ Finset.Icc 2 M, (1 : ℝ) / (m : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ m ∈ Finset.Icc 2 M, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
        apply Finset.sum_le_sum; intro m hm
        have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
        have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [hm1_eq, div_sub_div _ _ (by linarith) hm_pos.ne']
        have hnum : 1 * (m : ℝ) - ((m : ℝ) - 1) * 1 = 1 := by ring
        rw [hnum]
        exact one_div_le_one_div_of_le (mul_pos (by linarith) hm_pos) (by nlinarith)
    _ ≤ 1 := by
        by_cases hM : M < 2
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
        · have hM2 : 2 ≤ M := Nat.le_of_not_lt hM
          have htele : ∑ m ∈ Finset.Icc 2 M, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
              1 - 1 / (M : ℝ) := by
            clear hsub hM
            induction M, hM2 using Nat.le_induction with
            | base => norm_num
            | succ k hk ih =>
                rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1), ih]
                have : k + 1 - 1 = k := by omega
                rw [this]; ring
          rw [htele]
          have : 0 ≤ 1 / (M : ℝ) := by positivity
          linarith

/-- Positivity `0 < rs.c0` of the ordinary counting leading constant (Section 2.3),
proved from the squarefree density formula and `Φ = 1` on `[1, 2]`. -/
lemma hc0 {E : ShortEllipticCurve} {B : Finset ℕ} {N₀ : ℕ} {κ a : ℤ}
    {Φ : SmoothWeight} {Lval : ℤ → ℝ}
    (rs : RS15ProgressionInput E B N₀ κ a Φ Lval) : 0 < rs.c0 := by
  rw [rs.c0_eq]
  have hN0 : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr rs.hN0_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hprod : 0 < ∏ p ∈ N₀.primeFactors, (1 - 1 / (p : ℝ) ^ 2)⁻¹ := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    have hlt : 1 / (p : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    exact inv_pos.mpr (by linarith)
  have hΦ := smoothWeight_integral_pos Φ
  positivity

/-- Positivity `0 < rs.c1` of the twisted first-moment leading constant (Section 2.3),
proved from `∫ Φ > 0`, `L_a(1/2) > 0`, `L(1, sym² E) > 0`, and `G(1; 1, 1) > 0`. -/
lemma hc1 {E : ShortEllipticCurve} {B : Finset ℕ} {N₀ : ℕ} {κ a : ℤ}
    {Φ : SmoothWeight} {Lval : ℤ → ℝ}
    (rs : RS15ProgressionInput E B N₀ κ a Φ Lval) : 0 < rs.c1 := by
  rw [rs.c1_eq]
  have hN0 : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr rs.hN0_pos
  have hΦ := smoothWeight_integral_pos Φ
  -- 1. Positivity of L(1, sym² E) from continuity, nonvanishing at 1, and positivity for s > 1
  have hLsym2_pos : 0 < rs.L_sym2 1 := by
    by_contra hle
    have hlt : rs.L_sym2 1 < 0 := lt_of_le_of_ne (not_lt.mp hle) rs.L_sym2_ne_zero
    have hev : ∀ᶠ s in nhds (1 : ℝ), rs.L_sym2 s < 0 :=
      rs.L_sym2_cont.eventually (Iio_mem_nhds hlt)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hlt_s : rs.L_sym2 (1 + ε / 2) < 0 := by
      apply hball
      rw [Real.dist_eq]
      have : 1 + ε / 2 - 1 = ε / 2 := by ring
      rw [this, abs_of_pos (by linarith)]
      linarith
    exact not_lt.mpr (rs.L_sym2_pos_right (1 + ε / 2) (by linarith)).le hlt_s
  -- 2. Positivity of L_a(1/2) from bounded Satake parameters (real or conjugate pairs)
  have hLa_pos : 0 < rs.L_a_half := by
    obtain ⟨S_a, α, β, hcond, hprod⟩ := rs.L_a_factors
    refine ofReal_prod_pos S_a _ rs.L_a_half (fun p hp => ?_) hprod
    obtain ⟨hp2, hα, hβ, hconj⟩ := hcond p hp
    have hsqrt_gt1 : 1 < Real.sqrt (p : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]
      exact_mod_cast (by omega : 1 < p)
    obtain ⟨him, hre⟩ := local_pair_factor_pos hsqrt_gt1 hα hβ hconj
    set z : ℂ := (1 - α p / (Real.sqrt (p : ℝ) : ℂ)) * (1 - β p / (Real.sqrt (p : ℝ) : ℂ))
    have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hz, ← Complex.ofReal_inv, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, inv_pos.mpr hre⟩
  -- 3. Positivity of G_bad at primes p ∈ B
  have hGbad_pos : 0 < rs.G_bad := by
    obtain ⟨α, β, hcond, hp3_good, hprod⟩ := rs.G_bad_factors
    refine ofReal_prod_pos B _ rs.G_bad (fun p hp => ?_) hprod
    split_ifs with hdvd
    · obtain ⟨hα, hβ, hconj⟩ := hcond p hp
      have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (rs.hB_prime p hp).one_lt
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hα2 : ‖(α p) ^ 2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg (α p)]
      have hβ2 : ‖(β p) ^ 2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg (β p)]
      have hconj2 : ((α p) ^ 2).im = 0 ∧ ((β p) ^ 2).im = 0 ∨
          (β p) ^ 2 = starRingEnd ℂ ((α p) ^ 2) := by
        rcases hconj with ⟨hαi, hβi⟩ | hβeq
        · left
          have hαeq : α p = ((α p).re : ℂ) := Complex.ext rfl (by simp [hαi])
          have hβeq' : β p = ((β p).re : ℂ) := Complex.ext rfl (by simp [hβi])
          rw [hαeq, hβeq']; simp [sq]
        · right; rw [hβeq, map_pow]
      have h1 := local_pair_factor_pos hp_gt1 hα2 hβ2 hconj2
      have hab_im : (α p * β p).im = 0 := by
        rcases hconj with ⟨hαi, hβi⟩ | hβeq
        · simp [Complex.mul_im, hαi, hβi]
        · rw [hβeq, Complex.mul_conj]; simp
      have hab_norm : ‖α p * β p‖ ≤ 1 := by
        rw [norm_mul]; exact le_trans (mul_le_mul hα hβ (norm_nonneg _) (by norm_num)) (by norm_num)
      have hab_re_le : (α p * β p).re ≤ 1 :=
        le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)) hab_norm
      have hz2_eq : 1 - α p * β p / (p : ℂ) = ((1 - (α p * β p).re / (p : ℝ) : ℝ) : ℂ) := by
        have hab_eq : α p * β p = ((α p * β p).re : ℂ) := Complex.ext rfl (by simp [hab_im])
        rw [hab_eq]; push_cast; rfl
      have hz2_re : 0 < 1 - (α p * β p).re / (p : ℝ) := by
        have : (α p * β p).re / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (lt_of_le_of_lt hab_re_le hp_gt1)
        linarith
      set z1 : ℂ := (1 - (α p) ^ 2 / (p : ℂ)) * (1 - (β p) ^ 2 / (p : ℂ))
      have hz1_im : z1.im = 0 := by simpa [z1] using h1.1
      have hz1_re : 0 < z1.re := by simpa [z1] using h1.2
      have hz1_eq : z1 = (z1.re : ℂ) := Complex.ext rfl (by simp [hz1_im])
      rw [hz1_eq, hz2_eq, ← Complex.ofReal_mul, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, mul_pos hz1_re hz2_re⟩
    · have hp3 : 3 ≤ p := hp3_good p hp hdvd
      obtain ⟨hα, hβ, _⟩ := hcond p hp
      have hap : |(α p + β p).re| ≤ 2 := by
        calc |(α p + β p).re| ≤ ‖α p + β p‖ := Complex.abs_re_le_norm _
          _ ≤ ‖α p‖ + ‖β p‖ := norm_add_le _ _
          _ ≤ 2 := by linarith
      rw [Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, lt_of_lt_of_le (Real.exp_pos _) (rs15EulerFactorVal_ge_exp hp3 hap)⟩
  -- 4. Positivity of G_good = lim_{M → ∞} ∏_{p ≤ M, p ∉ B} G_p(1; 1, 1) ≥ exp(-18) > 0
  have hGgood_pos : 0 < rs.G_good := by
    have hge : Real.exp (-18) ≤ rs.G_good := by
      apply ge_of_tendsto rs.G_good_tendsto
      refine Filter.Eventually.of_forall fun M => ?_
      calc Real.exp (-18)
          = Real.exp (-18 * 1) := by ring_nf
        _ ≤ Real.exp (-18 * ∑ p ∈ Nat.primesLE M \ B, (1 : ℝ) / (p : ℝ) ^ 2) :=
            Real.exp_le_exp.mpr (by linarith [sum_inv_sq_primes_le_one B M])
        _ = Real.exp (∑ p ∈ Nat.primesLE M \ B, -18 / (p : ℝ) ^ 2) := by
            congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
        _ = ∏ p ∈ Nat.primesLE M \ B, Real.exp (-18 / (p : ℝ) ^ 2) :=
            Real.exp_sum _ _
        _ ≤ ∏ p ∈ Nat.primesLE M \ B, rs15EulerFactor E p := by
            have hstep : ∀ s : Finset ℕ,
                (∀ p ∈ s, Real.exp (-18 / (p : ℝ) ^ 2) ≤ rs15EulerFactor E p) →
                ∏ p ∈ s, Real.exp (-18 / (p : ℝ) ^ 2) ≤ ∏ p ∈ s, rs15EulerFactor E p := by
              intro s; induction s using Finset.induction_on with
              | empty => intro _; simp
              | insert a s ha ih =>
                  intro hall
                  rw [Finset.prod_insert ha, Finset.prod_insert ha]
                  have ha_le := hall a (Finset.mem_insert_self a s)
                  have ha_nn := le_trans (Real.exp_pos _).le ha_le
                  exact mul_le_mul ha_le
                    (ih fun p hp => hall p (Finset.mem_insert_of_mem hp))
                    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) ha_nn
            apply hstep; intro p hp
            have hpr := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2
            have hpB := (Finset.mem_sdiff.mp hp).2
            have hpne2 : p ≠ 2 := fun h => hpB (h ▸ rs.h2B)
            have hp3 : 3 ≤ p := by have := hpr.two_le; omega
            exact rs15EulerFactor_ge_exp E hp3 (rs.hhasse_B p hpr hpB)
    exact lt_of_lt_of_le (Real.exp_pos _) hge
  positivity

end RS15ProgressionInput

/-- Cited analytic inputs for the elliptic-curve RH upper bound (Proposition 3.1):
- Elliptic-curve Riemann hypothesis `[OAI386RH]` (Thm 1.1): all nontrivial zeros of
  `L(E_d, s + 1/2)` have `Re(ρ) = 1/2` (`ρ_k = 1/2 + i γ_k`);
- Local Satake parameters `α_p, β_p` of `E_d` with `‖α_p‖, ‖β_p‖ ≤ 1`, trace `a_p χ_d(p)` and
  determinant `χ_d(p)²` outside `B` (Silverman *AEC* Ch. V Thm 1.1; `[RS15]` §3);
- Hadamard logarithmic-derivative identity on the real ray `s > 1/2` (Iwaniec–Kowalski 2004,
  *Analytic Number Theory*, Prop. 5.7, p. 104);
- Unintegrated Mellin explicit formula for the Riesz-1 weight `log(x / n)` (Soundararajan 2009,
  *Ann. of Math.* 170, Lemma 1 & Prop., pp. 982–983; Chandee 2009, *Q. J. Math.* 60, Lemma 2.1 &
  Thm 2.1, pp. 146–150; Iwaniec–Kowalski 2004, Thm 5.12, p. 109).
The Hadamard integration bound, Mellin integration over `[s₀, ∞)`, zero absorption, Satake
prime/prime-square identities, and prime-power truncation are all proved in Lean (`Prop31.lean`). -/
structure EllipticRHExplicitInput (E : ShortEllipticCurve) (B : Finset ℕ) (N : ℕ)
    (dom : ℤ → Prop) (Lval : ℤ → ℝ) where
  C_Γ : ℝ
  C_M : ℝ
  hCΓ : 0 ≤ C_Γ
  hCM : 0 ≤ C_M
  analytic_data : ∀ d : ℤ, Int.IsFundamentalDiscr d → dom d → 0 < Lval d →
    ∃ (α β : ℕ → ℂ) (logL D_L D_L' : ℝ → ℝ) (γ : ℕ → ℝ),
      -- Satake parameter bounds and good-prime trace/determinant (Hasse–Weil / [RS15] §3)
      (∀ p : ℕ, p.Prime → ‖α p‖ ≤ 1 ∧ ‖β p‖ ≤ 1) ∧
      (∀ p : ℕ, p.Prime → p ∉ B →
        α p + β p = ((E.ap p * (chiQuad d p : ℝ) : ℝ) : ℂ) ∧
        α p * β p = (((chiQuad d p : ℝ) ^ 2 : ℝ) : ℂ)) ∧
      -- Real-axis regularity and Dirichlet-series limits as s → ∞
      logL (1 / 2) = Real.log (Lval d) ∧
      ContinuousOn logL (Set.Ici (1 / 2 : ℝ)) ∧
      (∀ s : ℝ, 1 / 2 < s → HasDerivAt logL (-D_L s) s) ∧
      (∀ s : ℝ, 1 / 2 < s → HasDerivAt D_L (D_L' s) s) ∧
      ContinuousOn D_L' (Set.Ioi (1 / 2 : ℝ)) ∧
      Filter.Tendsto logL Filter.atTop (nhds 0) ∧
      Filter.Tendsto D_L Filter.atTop (nhds 0) ∧
      -- Hadamard product identity under [OAI386RH] Thm 1.1 (Iwaniec–Kowalski Prop. 5.7)
      (∀ s : ℝ, 1 / 2 < s → Summable (fun k : ℕ => 1 / ((s - 1 / 2) ^ 2 + (γ k) ^ 2))) ∧
      (∀ s : ℝ, 1 / 2 < s → s ≤ 1 / 2 + 1 / Real.log 2 →
        |D_L s - (Real.log (Real.sqrt (N : ℝ) * (|d| : ℝ) / (2 * Real.pi)) -
          ∑' k : ℕ, (s - 1 / 2) / ((s - 1 / 2) ^ 2 + (γ k) ^ 2))| ≤ C_Γ) ∧
      -- Unintegrated Mellin explicit formula (Soundararajan 2009 Lemma 1 / Chandee 2009 Lemma 2.1)
      (∀ x : ℝ, 2 ≤ x → ∀ s : ℝ, 1 / 2 < s →
        |(∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
            satakeCoeff α β n * (n : ℝ) ^ (-s) * Real.log (x / (n : ℝ))) -
          (D_L s * Real.log x + D_L' s)| ≤
          (x : ℝ) ^ ((1 / 2 : ℝ) - s) * (∑' k : ℕ, 1 / ((s - 1 / 2) ^ 2 + (γ k) ^ 2)) +
          C_M * (x : ℝ) ^ ((1 / 2 : ℝ) - s) * Real.log x)

/-- The finite set of fundamental discriminants `d₀` whose prime divisors lie in `B`
(with `2`-part in `{1, -4, 8, -8}`). Every fundamental discriminant `d` splits uniquely as
`d = d₀ * d'` with `d₀` in this set and `d'` a fundamental discriminant coprime to `B`
satisfying `d' ≡ 1 mod 4`. -/
noncomputable def badDiscFactors (B : Finset ℕ) : Finset ℤ :=
  open scoped Classical in
  let bound : ℤ := 8 * (∏ p ∈ B, (p : ℤ))
  (Finset.Icc (-bound) bound).filter fun d₀ =>
    Int.IsFundamentalDiscr d₀ ∧ ∀ p ∈ d₀.natAbs.primeFactors, p ∈ B

/-- Complete package of external inputs (cited literature inputs together with five Section 2–3
arithmetic/analytic sub-steps documented in `formalization.yaml`) for a rational elliptic curve `E`
and its finitely many fixed twists `E_{d₀}` (`d₀` supported on `B`) used in Theorems 1.1 and 1.2.
Each twist `E_{d₀}` carries its true conductor `N_twist d₀` (with `N_twist 1 = loc.N` and prime
divisors contained in `loc.B`), its nonnegative central `L`-value family
`Lval_twist d₀ d' = L((E_{d₀})_{d'}, 1)`, and its root-number family
`rootNumber_twist d₀ d' = ε((E_{d₀})_{d'})` on fundamental discriminants `d'`,
agreeing with `E_{d₀ * d'}` whenever `d'` is coprime to `loc.B` (`(E_{d₀})_{d'} ≅ E_{d₀ * d'}`). -/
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

end ShaTwistTails
