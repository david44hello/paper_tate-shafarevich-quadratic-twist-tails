-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ShaTwistTails.Defs

@[expose] public section

namespace ShaTwistTails

/-- Bound both endpoints directly, including the trivial group. -/
theorem MazurShape.card_bounds {G : Type} [AddCommGroup G] (shape : MazurShape G) :
    1 ≤ Nat.card G ∧ Nat.card G ≤ 16 := by
  rcases shape with ⟨m, hm, hmax, ⟨iso⟩⟩ | ⟨n, hn, hmax, ⟨iso⟩⟩
  · have : NeZero m := ⟨by omega⟩
    rw [Nat.card_congr iso.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
    omega
  · have : NeZero n := ⟨by omega⟩
    rw [Nat.card_congr iso.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, ZMod.card, ZMod.card]
    omega

/-- Iterating the integral twist and then passing to rationals multiplies its parameters. -/
lemma ShortEllipticCurve.twistCurve_quadTwist (E : ShortEllipticCurve)
    (d₀ d : ℤ) (hd₀ : d₀ ≠ 0) :
    (E.twistCurve d₀ hd₀).quadTwist d = E.quadTwist (d₀ * d) := by
  simp only [ShortEllipticCurve.quadTwist, ShortEllipticCurve.twistCurve,
    Int.cast_mul, Int.cast_pow]
  congr 1 <;> ring

/-- Uniformity holds for all nonzero twists, even with no squarefreeness condition. -/
theorem MazurInput.twist_bounds (mazur : MazurInput) (E : ShortEllipticCurve)
    (d : ℤ) (hd : d ≠ 0) :
    1 ≤ Nat.card (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) ∧
    Nat.card (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) ≤ 16 := by
  have h := (mazur (E.twistCurve d hd)).card_bounds
  rwa [ShortEllipticCurve.twistCurve_quadTwist, mul_one] at h

theorem LocalTwistArithmeticInput.torsion_bound {E : ShortEllipticCurve}
    {bsd : RankZeroBSDInput E} (loc : LocalTwistArithmeticInput E bsd) :
    ∃ C_tors : ℝ, 1 ≤ C_tors ∧ ∀ d : ℤ, Int.IsFundamentalDiscr d →
      1 ≤ Nat.card (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) ∧
      (Nat.card (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) : ℝ) ≤ C_tors := by
  refine ⟨16, by norm_num, fun d hd => ?_⟩
  obtain ⟨hmin, hmax⟩ := loc.mazur.twist_bounds E d hd.ne_zero
  exact ⟨hmin, by exact_mod_cast hmax⟩

example : MazurShape (ZMod 2 × ZMod 8) :=
  .inr ⟨4, by decide, by decide, ⟨AddEquiv.refl _⟩⟩

end ShaTwistTails
