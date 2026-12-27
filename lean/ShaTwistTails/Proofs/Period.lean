-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ShaTwistTails.Defs
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The real period of a quadratic twist (Section 2.1) -/

@[expose] public section

namespace ShaTwistTails

/-! ## Change of variables -/

open MeasureTheory
open scoped Pointwise

/-- Substitute `x = c X` and use `√(c³) = c √c`. The domain may be disconnected. -/
theorem shortModelPeriod_scale {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ x, f (c * x) = c ^ 3 * g x) :
    shortModelPeriod f = shortModelPeriod g / Real.sqrt c := by
  have hs : c • {x | 0 < g x} = {x | 0 < f x} := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', smul_eq_mul, Set.mem_ofPred_eq,
      Set.mem_ofPred_eq, ← mul_pos_iff_of_pos_left (pow_pos hc 3), ← h,
      mul_inv_cancel_left₀ hc.ne']
  have hy (x : ℝ) : 2 / (2 * Real.sqrt (f (c * x))) =
      c⁻¹ * ((2 / (2 * Real.sqrt (g x))) / Real.sqrt c) := by
    rw [h, Real.sqrt_mul (pow_nonneg hc.le 3), pow_succ c 2, Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq hc.le]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  apply mul_left_cancel₀ (inv_ne_zero hc.ne')
  simpa only [shortModelPeriod, hs, Module.finrank_self, pow_one, smul_eq_mul, hy,
    integral_const_mul, integral_div] using
    (Measure.setIntegral_comp_smul_of_pos volume (fun x => 2 / (2 * Real.sqrt (f x)))
      {x | 0 < g x} hc).symm

/-- For negative twists the normalized cubic is `X³ + A X - B`. -/
theorem ShortEllipticCurve.naivePeriod_scale (E : ShortEllipticCurve) (d : ℤ) (hd : d ≠ 0) :
    E.naivePeriod d =
      (if 0 < d then E.naivePeriod 1 else E.naivePeriod (-1)) / Real.sqrt (|d| : ℝ) := by
  have hc : 0 < (|d| : ℝ) := by exact_mod_cast abs_pos.mpr hd
  rw [← apply_ite E.naivePeriod]
  apply shortModelPeriod_scale hc
  intro x
  simp only [rawTwistCubic, quadTwistInt, Int.cast_mul, Int.cast_pow]
  split_ifs with hp
  · have he : (|d| : ℝ) = (d : ℝ) := by exact_mod_cast abs_of_pos hp
    rw [he, Int.cast_one]
    ring
  · have he : (|d| : ℝ) = -(d : ℝ) := by
      exact_mod_cast abs_of_neg (lt_of_le_of_ne (le_of_not_gt hp) hd)
    rw [he, Int.cast_neg, Int.cast_one]
    ring

/-! ## Consequences of the raw comparison -/

namespace RankZeroBSDInput.HasRawPeriods

variable {E : ShortEllipticCurve} {bsd : RankZeroBSDInput E} {u_min : ℤ → ℕ}

/-- The period formula in the form used by the local arithmetic estimates. -/
theorem period_eq (h : bsd.HasRawPeriods u_min) (d : ℤ) (hd : Int.IsFundamentalDiscr d) :
    bsd.realPeriod d =
      (u_min d : ℝ) * (if 0 < d then E.naivePeriod 1 else E.naivePeriod (-1)) /
        Real.sqrt (|d| : ℝ) := by
  rw [h d hd, E.naivePeriod_scale d hd.ne_zero, mul_div_assoc]

/-- Use the fundamental discriminants `1` and `-4` to witness both signs. -/
theorem signPeriods_pos (h : bsd.HasRawPeriods u_min) :
    0 < E.naivePeriod 1 ∧ 0 < E.naivePeriod (-1) := by
  have hpos (d : ℤ) (hd : Int.IsFundamentalDiscr d) : 0 < E.naivePeriod d := by
    have hp := bsd.realPeriod_pos d hd
    rw [h d hd] at hp
    exact pos_of_mul_pos_right hp (Nat.cast_nonneg _)
  have h1 : Int.IsFundamentalDiscr 1 :=
    (Int.isFundamentalDiscr_four_mul_add_one (m := 0)).mpr squarefree_one
  have hm4 : Int.IsFundamentalDiscr (-4) :=
    (Int.isFundamentalDiscr_four_mul (m := -1)).mpr
      ⟨isUnit_one.neg.squarefree, Or.inr (by decide)⟩
  have hp := hpos (-4) hm4
  rw [E.naivePeriod_scale (-4) hm4.ne_zero, ite_eq_right (by decide),
    div_pos_iff_of_pos_right (by positivity)] at hp
  exact ⟨hpos 1 h1, hp⟩

/-- Positivity extends from the two signs to all nonzero integer twists. -/
theorem naivePeriod_pos (h : bsd.HasRawPeriods u_min) (d : ℤ) (hd : d ≠ 0) :
    0 < E.naivePeriod d := by
  rw [E.naivePeriod_scale d hd]
  refine div_pos ?_ (Real.sqrt_pos.mpr (by exact_mod_cast abs_pos.mpr hd))
  split
  · exact h.signPeriods_pos.1
  · exact h.signPeriods_pos.2

/-- Positivity rules out the zero value assigned to a nonintegrable function. -/
theorem integrableOn (h : bsd.HasRawPeriods u_min) (d : ℤ) (hd : d ≠ 0) :
    IntegrableOn (fun x => 2 / (2 * Real.sqrt (E.rawTwistCubic d x)))
      {x | 0 < E.rawTwistCubic d x} := by
  exact Integrable.of_integral_ne_zero (h.naivePeriod_pos d hd).ne'

end RankZeroBSDInput.HasRawPeriods

-- Check both signs on y² = x³ + x + 1. The nonzero constant term detects a sign error.
example :
    shortModelPeriod (fun x => x ^ 3 + 25 * x + 125) =
      shortModelPeriod (fun x => x ^ 3 + x + 1) / Real.sqrt 5 ∧
    shortModelPeriod (fun x => x ^ 3 + 16 * x - 64) =
      shortModelPeriod (fun x => x ^ 3 + x - 1) / 2 := by
  let E : ShortEllipticCurve := ⟨1, 1, by decide⟩
  have h := And.intro (E.naivePeriod_scale 5 (by decide)) (E.naivePeriod_scale (-4) (by decide))
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold ShortEllipticCurve.naivePeriod ShortEllipticCurve.rawTwistCubic at h
  norm_num [E, ShortEllipticCurve.quadTwistInt, sub_eq_add_neg, hs] at h ⊢
  exact h

end ShaTwistTails
