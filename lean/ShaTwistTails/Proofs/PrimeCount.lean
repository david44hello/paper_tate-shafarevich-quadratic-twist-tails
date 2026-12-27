-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ShaTwistTails.Defs

/-! # Effective Chebotarev at a fixed splitting field

The exponent of a possible exceptional zero and the exponential decay constant
are fixed before the counting variable. Both errors satisfy an elementary bound
with two powers of the logarithm in the denominator.
-/

@[expose] public section

namespace ShaTwistTails

/-- Absorb a possible exceptional real zero at a fixed exponent below one. -/
theorem fixed_power_error {β t : ℝ} (hβ : β < 1) (ht : 3 ≤ t) :
    t ^ β * (Real.log t) ^ 2 ≤ (2 / (1 - β) ^ 2) * t := by
  have ht' : 0 < t := by linarith
  have hl : 0 < Real.log t := Real.log_pos (by linarith)
  have hb : 0 < 1 - β := by linarith
  have hf := Real.pow_div_factorial_le_exp _ (mul_pos hl hb).le 2
  norm_num [Nat.factorial] at hf
  have hid : t ^ β * Real.exp (Real.log t * (1 - β)) = t := by
    rw [Real.rpow_def_of_pos ht', ← Real.exp_add,
      show Real.log t * β + Real.log t * (1 - β) = Real.log t by ring, Real.exp_log ht']
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ = 2 * (t ^ β * ((Real.log t * (1 - β)) ^ 2 / 2)) := by ring
    _ ≤ 2 * (t ^ β * Real.exp (Real.log t * (1 - β))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (by positivity)) (by norm_num)
    _ = _ := by rw [hid]

/-- The fourth exponential-series term controls the square of the logarithm. -/
theorem fixed_exponential_error {a t : ℝ} (ha : 0 < a) (ht : 3 ≤ t) :
    t * Real.exp (-(a * Real.sqrt (Real.log t))) * (Real.log t) ^ 2 ≤
      (24 / a ^ 4) * t := by
  have ht' : 0 < t := by linarith
  have hl : 0 < Real.log t := Real.log_pos (by linarith)
  have hf := Real.pow_div_factorial_le_exp _ (mul_nonneg ha.le (Real.sqrt_nonneg (Real.log t))) 4
  have hs : Real.sqrt (Real.log t) ^ 4 = Real.log t ^ 2 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hl.le]
  rw [mul_pow, hs] at hf
  norm_num [Nat.factorial] at hf
  rw [Real.exp_neg, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ = 24 * t * ((a ^ 4 * Real.log t ^ 2 / 24) *
          (Real.exp (a * Real.sqrt (Real.log t)))⁻¹) := by ring
    _ ≤ 24 * t * (Real.exp (a * Real.sqrt (Real.log t)) *
          (Real.exp (a * Real.sqrt (Real.log t)))⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (by positivity)) (by positivity)
    _ = _ := by rw [mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]

theorem PrimeSumCitedInput.chebotarev_effective {E : ShortEllipticCurve} {B : Finset ℕ}
    (primes : PrimeSumCitedInput E B) (c : ℕ) (hc : c ∈ ({1, 2, 4} : Finset ℕ)) :
    ∃ C_ch : ℝ, 0 < C_ch ∧ ∀ t : ℝ, 3 ≤ t →
      |(((Nat.primesLE ⌊t⌋₊ \ B).filter fun p => E.cp p = c).card : ℝ) -
        E.galoisDensity c * (∫ u in (2 : ℝ)..t, 1 / Real.log u)| ≤
          C_ch * t / (Real.log t) ^ 2 := by
  obtain ⟨C, a, β, hC, ha, hβ, hcount⟩ := primes.chebotarev_count c hc
  have hb : 0 < 1 - β := sub_pos.mpr hβ
  refine ⟨C * (2 / (1 - β) ^ 2 + 24 / a ^ 4), by positivity, fun t ht => ?_⟩
  have hl : 0 < Real.log t := Real.log_pos (by linarith)
  refine (hcount t ht).trans ?_
  rw [le_div_iff₀ (sq_pos_of_pos hl), mul_assoc C, mul_assoc C, add_mul, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (fixed_power_error hβ ht)
    (fixed_exponential_error ha ht)) hC.le

end ShaTwistTails
