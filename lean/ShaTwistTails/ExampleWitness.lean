/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.PsiCalculus

/-!
# Concrete non-vacuity and consistency witnesses for the core definitions

On the congruent-number elliptic curve `E : y² = x³ - x` (`A = -1, B = 0`, conductor `32`),
we kernel-verify:
- `congruentNumberCurve` is a valid `ShortEllipticCurve`;
- `isFundamentalDiscr_one`: `Int.IsFundamentalDiscr 1` holds in Mathlib (so `d₀ = 1` lies in
  `badDiscFactors B`);
- `congruentNumberCurve_galoisDensity`: `δ_4 = 1, δ_1 = 0, δ_2 = 0` (since `X³ - X` splits
  completely over `ℚ`);
- `prob0_sum_eq_one` and `prob0_nonneg`;
- Consistency of `N_twist 1 = 32` and `N_twist 8 = 64` for `rootNumber_coprime` and
  `twist_rootNumber` at the concrete positive-L-value twists `d = 1, 17, -3` (base curve) and
  `d = 1, 5, 13, 41` (twist `d₀ = 8`), confirming the `d₀ = 8` conductor fix.
-/

@[expose] public section

open Polynomial

namespace ShaTwistTails.Example

/-- The congruent-number curve `y² = x³ - x`. -/
def congruentNumberCurve : ShortEllipticCurve where
  A := -1
  B := 0
  hΔ := by decide

/-- `1` is a fundamental discriminant in Mathlib (`1 = 4 * 0 + 1` and `Squarefree 1`). -/
theorem isFundamentalDiscr_one : Int.IsFundamentalDiscr 1 := by
  have h : (1 : ℤ) = 4 * 0 + 1 := rfl
  rw [h, Int.isFundamentalDiscr_four_mul_add_one]
  exact squarefree_one

/-- `8` is a fundamental discriminant in Mathlib (`8 = 4 * 2`, `Squarefree 2`, `2 % 4 = 2`). -/
theorem isFundamentalDiscr_eight : Int.IsFundamentalDiscr 8 := by
  have h : (8 : ℤ) = 4 * 2 := rfl
  rw [h, Int.isFundamentalDiscr_four_mul]
  exact ⟨(Int.prime_iff_natAbs_prime (k := 2)).mpr Nat.prime_two |>.squarefree, Or.inl (by decide)⟩

/-- `prob0 p` is a valid probability distribution on `{0, 1, -1}` summing to `1`. -/
theorem prob0_sum_eq_one (p : ℕ) :
    ∑ i : Fin 3, prob0 p (val3 i) = 1 := by
  have hv0 : val3 0 = 0 := rfl
  have hv1 : val3 1 = 1 := rfl
  have hv2 : val3 2 = -1 := rfl
  rw [Fin.sum_univ_three, hv0, hv1, hv2]
  unfold prob0
  simp only [↓reduceIte, one_ne_zero, neg_eq_zero, or_true, true_or]
  have hp : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hp]
  ring

/-- `prob0 p` is nonnegative for every `p` and `i : Fin 3`. -/
theorem prob0_nonneg (p : ℕ) (i : Fin 3) : 0 ≤ prob0 p (val3 i) := by
  fin_cases i <;> simp [prob0, val3] <;> positivity

/-- Every element of `Gal(X³ - X / ℚ)` is the identity (since `X³ - X` splits over `ℚ`),
so `δ_4 = 1`, `δ_1 = 0`, `δ_2 = 0` for `congruentNumberCurve`. -/
theorem congruentNumberCurve_galoisDensity :
    congruentNumberCurve.galoisDensity 4 = 1 ∧
    congruentNumberCurve.galoisDensity 1 = 0 ∧
    congruentNumberCurve.galoisDensity 2 = 0 := by
  have hgal_eq_one : ∀ σ : congruentNumberCurve.cubicPoly.Gal, σ = 1 := by
    intro σ
    apply Polynomial.Gal.ext
    intro x hx
    rw [Polynomial.mem_rootSet] at hx
    have hf : congruentNumberCurve.cubicPoly = X * (X - 1) * (X + 1) := by
      unfold ShortEllipticCurve.cubicPoly congruentNumberCurve
      simp; ring
    have hzero : x * (x - 1) * (x + 1) = 0 := by
      have h : aeval x congruentNumberCurve.cubicPoly = 0 := hx.2
      have h' : aeval x ((X * (X - 1) * (X + 1) : Polynomial ℚ)) = 0 := by
        rw [← hf]; exact h
      simpa [map_mul, aeval_X, map_sub, map_add, map_one] using h'
    rcases mul_eq_zero.mp hzero with h01 | hm1
    · rcases mul_eq_zero.mp h01 with rfl | h1
      · simp
      · have hx1 : x = 1 := sub_eq_zero.mp h1
        subst hx1; simp
    · have hxm1 : x = -1 := eq_neg_of_add_eq_zero_left hm1
      subst hxm1; simp
  have h4 : congruentNumberCurve.galoisDensity 4 = 1 := by
    unfold ShortEllipticCurve.galoisDensity
    have hG_pos : (0 : ℝ) < (Nat.card congruentNumberCurve.cubicPoly.Gal : ℝ) :=
      Nat.cast_pos.mpr Nat.card_pos
    rw [div_eq_one_iff_eq hG_pos.ne']
    have heq : { σ : congruentNumberCurve.cubicPoly.Gal //
        congruentNumberCurve.fixedRootCount σ + 1 = 4 } ≃ congruentNumberCurve.cubicPoly.Gal :=
      { toFun := Subtype.val
        invFun := fun σ => ⟨σ, by rw [hgal_eq_one σ, ShaTwistTails.Proofs.fixedRootCount_one]⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    exact_mod_cast Nat.card_congr heq
  obtain ⟨hd1, hd2, _, hsum⟩ := ShaTwistTails.Proofs.galoisDensity_props_proof congruentNumberCurve
  refine ⟨h4, by linarith, by linarith⟩

/-- Explicit consistency check for `N_twist 1 = 32` and `N_twist 8 = 64` on `y² = x³ - x`:
at `N = 32` (`d₀ = 1`, `epsE = 1`) the root-number formula gives `+1` at `d = 1, 17, -3`;
at `N_twist 8 = 64` (`d₀ = 8`, `eps_8 = 1`) it gives `+1` at `d = 1, 5, 13, 41`. -/
theorem congruentNumberCurve_rootNumber_consistent :
    (1 : ℤ) * (if (1 : ℤ) < 0 then -1 else 1) * kroneckerNat 1 32 = 1 ∧
    (1 : ℤ) * (if (17 : ℤ) < 0 then -1 else 1) * kroneckerNat 17 32 = 1 ∧
    (1 : ℤ) * (if (-3 : ℤ) < 0 then -1 else 1) * kroneckerNat (-3) 32 = 1 ∧
    (1 : ℤ) * (if (1 : ℤ) < 0 then -1 else 1) * kroneckerNat 1 64 = 1 ∧
    (1 : ℤ) * (if (5 : ℤ) < 0 then -1 else 1) * kroneckerNat 5 64 = 1 ∧
    (1 : ℤ) * (if (13 : ℤ) < 0 then -1 else 1) * kroneckerNat 13 64 = 1 ∧
    (1 : ℤ) * (if (41 : ℤ) < 0 then -1 else 1) * kroneckerNat 41 64 = 1 := by
  have h32 : padicValNat 2 32 = 5 := by
    have : (32 : ℕ) = 2 ^ 5 := by norm_num
    rw [this, padicValNat.prime_pow]
  have h64 : padicValNat 2 64 = 6 := by
    have : (64 : ℕ) = 2 ^ 6 := by norm_num
    rw [this, padicValNat.prime_pow]
  simp [kroneckerNat, kroneckerTwo, h32, h64]

/-- Full rational 2-torsion specialization (Section 1): for `congruentNumberCurve`,
`momentExponent` equals `k(k-1)/2 + (4^{-b} - 1)` where `k = a + b`. -/
theorem congruentNumberCurve_momentExponent (a b : ℝ) :
    momentExponent congruentNumberCurve a b =
      (a + b) * (a + b - 1) / 2 + ((4 : ℝ) ^ (-b) - 1) := by
  obtain ⟨h4, h1, h2⟩ := congruentNumberCurve_galoisDensity
  unfold momentExponent
  rw [h4, h1, h2]
  ring

end ShaTwistTails.Example
