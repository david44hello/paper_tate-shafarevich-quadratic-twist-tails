-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Modified from the version 1 formalization. Earlier material retains its Apache-2.0 grant.
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.RSProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Proof of Proposition 2.1 (`ar:transfer`)

Identifies the local Euler factor ratios of Radziwiłł–Soundararajan (2015), §10.2 eq. (35),
with the single-prime moments of the tilted independent law `E_1` and proves the monomial
transfer bound `|∫ χ_d(n) dν_r - E_r[ξ(n)]| ≤ C X^{-1/11}` for `1 ≤ n ≤ X^{1/100}` coprime to `B`.
-/

@[expose] public section

open scoped BigOperators

namespace ShaTwistTails.Proofs

lemma prime_ge_three_of_not_mem_B {B : Finset ℕ} (h2B : 2 ∈ B) {p : ℕ}
    (hp : p.Prime) (hpB : p ∉ B) : 3 ≤ p := by
  have hp2 : p ≠ 2 := fun h => hpB (h ▸ h2B)
  have hge2 : 2 ≤ p := hp.two_le
  omega

lemma local_denom_pos {p : ℕ} (hp3 : 3 ≤ p) {a : ℝ} (ha : |a| ≤ 2) :
    let w : ℝ := 1 / (p : ℝ)
    let Dp : ℝ := (1 + w) ^ 2 - a ^ 2 * w
    0 < w ∧ w < 1 ∧ 0 < 1 - w ∧ 0 < 1 + w ∧
    0 < 1 - a / Real.sqrt (p : ℝ) + w ∧
    0 < 1 + a / Real.sqrt (p : ℝ) + w ∧
    0 < Dp ∧ 0 < 1 + w + w * Dp := by
  intro w Dp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hw_pos : 0 < w := by positivity
  have hw_le : w ≤ 1 / 3 := by
    dsimp only [w]
    rw [div_le_div_iff₀ hp_pos (by norm_num)]
    linarith
  have hw_lt1 : w < 1 := by linarith
  have h1mw : 0 < 1 - w := by linarith
  have h1pw : 0 < 1 + w := by linarith
  have ha_sq : a ^ 2 ≤ 4 := by
    have := sq_le_sq.mpr (show |a| ≤ |(2 : ℝ)| by simpa using ha)
    linarith
  have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hDp_eq : Dp = (1 - a / Real.sqrt (p : ℝ) + w) * (1 + a / Real.sqrt (p : ℝ) + w) := by
    dsimp only [Dp, w]
    have : (a / Real.sqrt (p : ℝ)) ^ 2 = a ^ 2 * (1 / (p : ℝ)) := by
      rw [div_pow, hsq]; ring
    linarith [this]
  have hDp_pos : 0 < Dp := by
    dsimp only [Dp]
    have h4w : a ^ 2 * w ≤ 4 * w := by nlinarith
    have : (1 + w) ^ 2 - 4 * w = (1 - w) ^ 2 := by ring
    have hsq1mw : 0 < (1 - w) ^ 2 := sq_pos_of_pos h1mw
    linarith
  have h1_minus : 0 < 1 - a / Real.sqrt (p : ℝ) + w := by
    have hle : a ≤ 2 := (abs_le.mp ha).2
    have hdiv : a / Real.sqrt (p : ℝ) ≤ 2 / Real.sqrt (p : ℝ) :=
      div_le_div_of_nonneg_right hle hsqrt_pos.le
    have h_amgm : 2 / Real.sqrt (p : ℝ) < 1 + w := by
      dsimp only [w]
      have hgt1 : 1 < Real.sqrt (p : ℝ) := by
        rw [Real.lt_sqrt (by norm_num)]; linarith
      have hsq_pos : 0 < (Real.sqrt (p : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
      have hcalc : (1 + 1 / (p : ℝ)) - 2 / Real.sqrt (p : ℝ) =
          (Real.sqrt (p : ℝ) - 1) ^ 2 / (p : ℝ) := by
        field_simp [hp_pos.ne', hsqrt_pos.ne']
        nlinarith [hsq]
      have : 0 < (Real.sqrt (p : ℝ) - 1) ^ 2 / (p : ℝ) := div_pos hsq_pos hp_pos
      linarith
    linarith
  have h1_plus : 0 < 1 + a / Real.sqrt (p : ℝ) + w := by
    have hge : -2 ≤ a := (abs_le.mp ha).1
    have hdiv : -(2 / Real.sqrt (p : ℝ)) ≤ a / Real.sqrt (p : ℝ) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hge hsqrt_pos.le
    have h_amgm : 2 / Real.sqrt (p : ℝ) < 1 + w := by
      dsimp only [w]
      have hgt1 : 1 < Real.sqrt (p : ℝ) := by
        rw [Real.lt_sqrt (by norm_num)]; linarith
      have hsq_pos : 0 < (Real.sqrt (p : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
      have hcalc : (1 + 1 / (p : ℝ)) - 2 / Real.sqrt (p : ℝ) =
          (Real.sqrt (p : ℝ) - 1) ^ 2 / (p : ℝ) := by
        field_simp [hp_pos.ne', hsqrt_pos.ne']
        nlinarith [hsq]
      have : 0 < (Real.sqrt (p : ℝ) - 1) ^ 2 / (p : ℝ) := div_pos hsq_pos hp_pos
      linarith
    linarith
  have h1wwD : 0 < 1 + w + w * Dp := by nlinarith
  exact ⟨hw_pos, hw_lt1, h1mw, h1pw, h1_minus, h1_plus, hDp_pos, h1wwD⟩

lemma norm1_eq (E : ShortEllipticCurve) {p : ℕ} (hp3 : 3 ≤ p) (ha : |E.ap p| ≤ 2) :
    let w : ℝ := 1 / (p : ℝ)
    let Dp : ℝ := (1 + w) ^ 2 - (E.ap p) ^ 2 * w
    norm1 E p = (1 + w + w * Dp) / ((1 + w) * Dp) := by
  intro w Dp
  obtain ⟨hw_pos, _, _, h1pw, h1m, h1p, hDp, _⟩ := local_denom_pos hp3 ha
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
  have h1m' : 1 - E.ap p * (1 : ℝ) / Real.sqrt (p : ℝ) + (1 : ℝ) ^ 2 / (p : ℝ) =
      1 - E.ap p / Real.sqrt (p : ℝ) + w := by dsimp [w]; ring
  have h1p' : 1 - E.ap p * (-1 : ℝ) / Real.sqrt (p : ℝ) + (-1 : ℝ) ^ 2 / (p : ℝ) =
      1 + E.ap p / Real.sqrt (p : ℝ) + w := by dsimp [w]; ring
  have hprod : (1 - E.ap p / Real.sqrt (p : ℝ) + w) * (1 + E.ap p / Real.sqrt (p : ℝ) + w) = Dp := by
    dsimp only [Dp, w]
    have : (E.ap p / Real.sqrt (p : ℝ)) ^ 2 = (E.ap p) ^ 2 * (1 / (p : ℝ)) := by
      rw [div_pow, hsq]; ring
    linarith [this]
  unfold norm1 prob0 tiltF
  have ht0 : (1 - E.ap p * ((0 : ℤ) : ℝ) / Real.sqrt (p : ℝ) + ((0 : ℤ) : ℝ) ^ 2 / (p : ℝ))⁻¹ = 1 := by
    norm_num
  have ht1 : (1 - E.ap p * ((1 : ℤ) : ℝ) / Real.sqrt (p : ℝ) + ((1 : ℤ) : ℝ) ^ 2 / (p : ℝ))⁻¹ =
      (1 - E.ap p / Real.sqrt (p : ℝ) + w)⁻¹ := by
    dsimp [w]; congr 1; ring
  have ht2 : (1 - E.ap p * ((-1 : ℤ) : ℝ) / Real.sqrt (p : ℝ) + ((-1 : ℤ) : ℝ) ^ 2 / (p : ℝ))⁻¹ =
      (1 + E.ap p / Real.sqrt (p : ℝ) + w)⁻¹ := by
    dsimp [w]; congr 1; ring
  rw [ht0, ht1, ht2]
  simp only [↓reduceIte, mul_one, one_ne_zero, neg_eq_zero, or_true, true_or]
  have h1m_ne : 1 - E.ap p / Real.sqrt (p : ℝ) + w ≠ 0 := h1m.ne'
  have h1p_ne : 1 + E.ap p / Real.sqrt (p : ℝ) + w ≠ 0 := h1p.ne'
  have hw_eq : (1 : ℝ) / ((p : ℝ) + 1) = w / (1 + w) := by
    dsimp only [w]; field_simp [hp_pos.ne', hp1_ne]
  have hp_eq : (p : ℝ) / (2 * ((p : ℝ) + 1)) = 1 / (2 * (1 + w)) := by
    dsimp only [w]; field_simp [hp_pos.ne', hp1_ne]
  rw [hw_eq, hp_eq]
  have hsum_inv :
      (1 - E.ap p / Real.sqrt (p : ℝ) + w)⁻¹ + (1 + E.ap p / Real.sqrt (p : ℝ) + w)⁻¹ =
        2 * (1 + w) / Dp := by
    rw [← hprod, inv_add_inv h1m_ne h1p_ne]
    congr 1; ring
  calc w / (1 + w) + 1 / (2 * (1 + w)) * (1 - E.ap p / Real.sqrt (p : ℝ) + w)⁻¹ +
        1 / (2 * (1 + w)) * (1 + E.ap p / Real.sqrt (p : ℝ) + w)⁻¹
      = w / (1 + w) + 1 / (2 * (1 + w)) *
          ((1 - E.ap p / Real.sqrt (p : ℝ) + w)⁻¹ + (1 + E.ap p / Real.sqrt (p : ℝ) + w)⁻¹) := by ring
    _ = w / (1 + w) + 1 / (2 * (1 + w)) * (2 * (1 + w) / Dp) := by rw [hsum_inv]
    _ = (1 + w + w * Dp) / ((1 + w) * Dp) := by
        have h2 : (2 : ℝ) ≠ 0 := by norm_num
        have hstep : 1 / (2 * (1 + w)) * (2 * (1 + w) / Dp) = 1 / Dp := by
          rw [← mul_div_assoc, one_div_mul_cancel (mul_ne_zero h2 h1pw.ne')]
        rw [hstep, div_add_div _ _ h1pw.ne' hDp.ne']
        congr 1; ring

lemma indepExpSingle_zero_pow (E : ShortEllipticCurve) (p k : ℕ) (hk : 1 ≤ k) :
    indepExpSingle E 0 p (fun x => (x : ℝ) ^ k) =
      if Even k then (p : ℝ) / ((p : ℝ) + 1) else 0 := by
  have hv0 : val3 0 = 0 := rfl
  have hv1 : val3 1 = 1 := rfl
  have hv2 : val3 2 = -1 := rfl
  unfold indepExpSingle probR
  rw [Fin.sum_univ_three, hv0, hv1, hv2]
  simp only [↓reduceIte, prob0, Int.cast_zero, Int.cast_one, Int.cast_neg,
    zero_pow (by omega : k ≠ 0), mul_zero, zero_add, one_pow, mul_one,
    one_ne_zero, neg_eq_zero, or_true, true_or]
  by_cases he : Even k
  · simp only [he, ↓reduceIte, he.neg_one_pow]
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hp1]
    ring
  · simp only [he, ↓reduceIte]
    have ho : Odd k := Nat.not_even_iff_odd.mp he
    rw [ho.neg_one_pow]
    ring

lemma indepExpSingle_one_pow (E : ShortEllipticCurve) {p : ℕ} (hp3 : 3 ≤ p)
    (ha : |E.ap p| ≤ 2) {k : ℕ} (hk : 1 ≤ k) :
    indepExpSingle E 1 p (fun x => (x : ℝ) ^ k) = rs15LocalRatio E p k := by
  set w : ℝ := 1 / (p : ℝ)
  set Dp : ℝ := (1 + w) ^ 2 - (E.ap p) ^ 2 * w
  obtain ⟨hw_pos, _, h1mw, h1pw, h1m, h1p, hDp, h1wwD⟩ := local_denom_pos hp3 ha
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
  have hsqrt_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
  have hnorm : norm1 E p = (1 + w + w * Dp) / ((1 + w) * Dp) := norm1_eq E hp3 ha
  have hprod : (1 - E.ap p / Real.sqrt (p : ℝ) + w) * (1 + E.ap p / Real.sqrt (p : ℝ) + w) = Dp := by
    dsimp only [Dp, w]
    have : (E.ap p / Real.sqrt (p : ℝ)) ^ 2 = (E.ap p) ^ 2 * (1 / (p : ℝ)) := by
      rw [div_pow, hsq]; ring
    linarith [this]
  have hp_eq : (p : ℝ) / (2 * ((p : ℝ) + 1)) = 1 / (2 * (1 + w)) := by
    dsimp only [w]; field_simp [hp_pos.ne', hp1_ne]
  have hsqrt_w : Real.sqrt w = 1 / Real.sqrt (p : ℝ) := by
    dsimp only [w]; rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  have hv0 : val3 0 = 0 := rfl
  have hv1 : val3 1 = 1 := rfl
  have hv2 : val3 2 = -1 := rfl
  unfold indepExpSingle probR prob1 prob0 tiltF rs15LocalRatio
  rw [if_neg (by omega : k ≠ 0)]
  rw [Fin.sum_univ_three, hv0, hv1, hv2]
  have ht1 : (1 - E.ap p * ((1 : ℤ) : ℝ) / Real.sqrt (p : ℝ) + ((1 : ℤ) : ℝ) ^ 2 / (p : ℝ))⁻¹ =
      (1 - E.ap p / Real.sqrt (p : ℝ) + w)⁻¹ := by dsimp [w]; congr 1; ring
  have ht2 : (1 - E.ap p * ((-1 : ℤ) : ℝ) / Real.sqrt (p : ℝ) + ((-1 : ℤ) : ℝ) ^ 2 / (p : ℝ))⁻¹ =
      (1 + E.ap p / Real.sqrt (p : ℝ) + w)⁻¹ := by dsimp [w]; congr 1; ring
  rw [ht1, ht2]
  simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte,
    Int.cast_zero, Int.cast_one, Int.cast_neg, zero_pow (by omega : k ≠ 0), mul_zero,
    zero_add, one_pow, mul_one, one_ne_zero, neg_eq_zero, or_true, true_or]
  rw [hp_eq, hnorm]
  have h1m_ne : 1 - E.ap p / Real.sqrt (p : ℝ) + w ≠ 0 := h1m.ne'
  have h1p_ne : 1 + E.ap p / Real.sqrt (p : ℝ) + w ≠ 0 := h1p.ne'
  by_cases ho : Odd k
  · simp only [ho, ↓reduceIte, ho.neg_one_pow]
    have hdiff_inv :
        (1 - E.ap p / Real.sqrt (p : ℝ) + w)⁻¹ - (1 + E.ap p / Real.sqrt (p : ℝ) + w)⁻¹ =
          2 * (E.ap p / Real.sqrt (p : ℝ)) / Dp := by
      rw [← hprod, inv_sub_inv h1m_ne h1p_ne]
      congr 1; ring
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    calc 1 / (2 * (1 + w)) * (1 - E.ap p / Real.sqrt (p : ℝ) + w)⁻¹ /
            ((1 + w + w * Dp) / ((1 + w) * Dp)) +
          1 / (2 * (1 + w)) * (1 + E.ap p / Real.sqrt (p : ℝ) + w)⁻¹ /
            ((1 + w + w * Dp) / ((1 + w) * Dp)) * -1
        = (1 / (2 * (1 + w)) *
            ((1 - E.ap p / Real.sqrt (p : ℝ) + w)⁻¹ - (1 + E.ap p / Real.sqrt (p : ℝ) + w)⁻¹)) /
            ((1 + w + w * Dp) / ((1 + w) * Dp)) := by ring
      _ = (1 / (2 * (1 + w)) * (2 * (E.ap p / Real.sqrt (p : ℝ)) / Dp)) /
            ((1 + w + w * Dp) / ((1 + w) * Dp)) := by rw [hdiff_inv]
      _ = (1 - w) ^ 2 * (E.ap p * Real.sqrt w) / ((1 - w) ^ 2 * (1 + w + w * Dp)) := by
          rw [hsqrt_w]
          have hstep1 : 1 / (2 * (1 + w)) * (2 * (E.ap p / Real.sqrt (p : ℝ)) / Dp) =
              E.ap p / (Real.sqrt (p : ℝ) * (1 + w) * Dp) := by
            have hne1 : 2 * (1 + w) ≠ 0 := mul_ne_zero h2 h1pw.ne'
            have hne2 : Real.sqrt (p : ℝ) ≠ 0 := hsqrt_pos.ne'
            have hne3 : Real.sqrt (p : ℝ) * (1 + w) * Dp ≠ 0 :=
              mul_ne_zero (mul_ne_zero hne2 h1pw.ne') hDp.ne'
            rw [eq_div_iff hne3]
            have h1 : 1 / (2 * (1 + w)) * (2 * (E.ap p / Real.sqrt (p : ℝ)) / Dp) *
                (Real.sqrt (p : ℝ) * (1 + w) * Dp) =
                (1 / (2 * (1 + w)) * (2 * (1 + w))) * (E.ap p / Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) *
                  (Dp / Dp) := by ring
            rw [h1, one_div_mul_cancel hne1, one_mul, div_mul_cancel₀ _ hne2, div_self hDp.ne', mul_one]
          rw [hstep1, div_div_div_eq]
          have hden1 : Real.sqrt (p : ℝ) * (1 + w) * Dp * (1 + w + w * Dp) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero hsqrt_pos.ne' h1pw.ne') hDp.ne') h1wwD.ne'
          have hden2 : (1 - w) ^ 2 * (1 + w + w * Dp) ≠ 0 :=
            mul_ne_zero (pow_ne_zero 2 h1mw.ne') h1wwD.ne'
          rw [div_eq_div_iff hden1 hden2]
          have : E.ap p * (1 / Real.sqrt (p : ℝ)) * (Real.sqrt (p : ℝ) * (1 + w) * Dp * (1 + w + w * Dp)) =
              E.ap p * ((1 + w) * Dp * (1 + w + w * Dp)) := by
            have hne : Real.sqrt (p : ℝ) ≠ 0 := hsqrt_pos.ne'
            calc E.ap p * (1 / Real.sqrt (p : ℝ)) * (Real.sqrt (p : ℝ) * (1 + w) * Dp * (1 + w + w * Dp))
                = E.ap p * (1 / Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) * ((1 + w) * Dp * (1 + w + w * Dp)) := by ring
              _ = E.ap p * ((1 + w) * Dp * (1 + w + w * Dp)) := by rw [one_div_mul_cancel hne, mul_one]
          calc E.ap p * ((1 + w) * Dp) * ((1 - w) ^ 2 * (1 + w + w * Dp))
              = (1 - w) ^ 2 * (E.ap p * ((1 + w) * Dp * (1 + w + w * Dp))) := by ring
            _ = (1 - w) ^ 2 * (E.ap p * (1 / Real.sqrt (p : ℝ)) *
                  (Real.sqrt (p : ℝ) * (1 + w) * Dp * (1 + w + w * Dp))) := by rw [← this]
            _ = (1 - w) ^ 2 * (E.ap p * (1 / Real.sqrt (p : ℝ))) *
                  (Real.sqrt (p : ℝ) * (1 + w) * Dp * (1 + w + w * Dp)) := by ring
  · simp only [ho, ↓reduceIte]
    have he : Even k := Nat.not_odd_iff_even.mp ho
    rw [he.neg_one_pow, mul_one]
    have hsum_inv :
        (1 - E.ap p / Real.sqrt (p : ℝ) + w)⁻¹ + (1 + E.ap p / Real.sqrt (p : ℝ) + w)⁻¹ =
          2 * (1 + w) / Dp := by
      rw [← hprod, inv_add_inv h1m_ne h1p_ne]
      congr 1; ring
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    calc 1 / (2 * (1 + w)) * (1 - E.ap p / Real.sqrt (p : ℝ) + w)⁻¹ /
            ((1 + w + w * Dp) / ((1 + w) * Dp)) +
          1 / (2 * (1 + w)) * (1 + E.ap p / Real.sqrt (p : ℝ) + w)⁻¹ /
            ((1 + w + w * Dp) / ((1 + w) * Dp))
        = (1 / (2 * (1 + w)) *
            ((1 - E.ap p / Real.sqrt (p : ℝ) + w)⁻¹ + (1 + E.ap p / Real.sqrt (p : ℝ) + w)⁻¹)) /
            ((1 + w + w * Dp) / ((1 + w) * Dp)) := by ring
      _ = (1 / (2 * (1 + w)) * (2 * (1 + w) / Dp)) /
            ((1 + w + w * Dp) / ((1 + w) * Dp)) := by rw [hsum_inv]
      _ = (1 - w) * (1 - w ^ 2) / ((1 - w) ^ 2 * (1 + w + w * Dp)) := by
          have hstep1 : 1 / (2 * (1 + w)) * (2 * (1 + w) / Dp) = 1 / Dp := by
            rw [← mul_div_assoc, one_div_mul_cancel (mul_ne_zero h2 h1pw.ne')]
          rw [hstep1, div_div_div_eq]
          rw [div_eq_div_iff (mul_ne_zero hDp.ne' h1wwD.ne')
            (mul_ne_zero (pow_ne_zero 2 h1mw.ne') h1wwD.ne')]
          ring

lemma indepMonomialExp_zero (E : ShortEllipticCurve) {n : ℕ} (hn : 1 ≤ n) :
    indepMonomialExp E 0 n =
      if IsSquare n then ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) + 1) else 0 := by
  unfold indepMonomialExp
  by_cases hsq : IsSquare n
  · rw [if_pos hsq]
    apply Finset.prod_congr rfl
    intro p hp
    have hk : 1 ≤ n.factorization p := by
      have := Nat.mem_primeFactors.mp hp
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp))
    have hev : Even (n.factorization p) := by
      obtain ⟨m, rfl⟩ := hsq
      have hm : m ≠ 0 := by intro h; subst h; omega
      rw [← sq, Nat.factorization_pow]
      exact ⟨m.factorization p, by simp [two_mul]⟩
    rw [indepExpSingle_zero_pow E p _ hk, if_pos hev]
  · rw [if_neg hsq]
    have hex : ∃ p ∈ n.primeFactors, ¬ Even (n.factorization p) := by
      by_contra hall
      push_neg at hall
      apply hsq
      have haux : ∀ m : ℕ, 1 ≤ m → (∀ p ∈ m.primeFactors, Even (m.factorization p)) → IsSquare m := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro hm1 hev
          by_cases hm_eq : m = 1
          · exact ⟨1, by omega⟩
          · let p := m.minFac
            have hp : p.Prime := Nat.minFac_prime hm_eq
            have hpdvd : p ∣ m := Nat.minFac_dvd m
            have hpmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩
            have hpeven : Even (m.factorization p) := hev p hpmem
            have hppos : 1 ≤ m.factorization p :=
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hpmem))
            have hp2 : 2 ≤ m.factorization p := by obtain ⟨r, hr⟩ := hpeven; omega
            have hp2dvd : p ^ 2 ∣ m :=
              (hp.pow_dvd_iff_le_factorization (by omega)).mpr hp2
            obtain ⟨k, hk⟩ := hp2dvd
            have hk1 : 1 ≤ k := by
              by_contra h0; push Not at h0; have : k = 0 := by omega
              subst this; simp at hk; omega
            have hklt : k < m := by
              have hp2gt1 : 1 < p ^ 2 := by nlinarith [hp.two_le]
              nlinarith
            have hkev : ∀ q ∈ k.primeFactors, Even (k.factorization q) := by
              intro q hq
              have hqdvd : q ∣ k := (Nat.mem_primeFactors.mp hq).2.1
              have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
              have hqmem : q ∈ m.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hqp, hqdvd.trans (hk ▸ dvd_mul_left k (p ^ 2)), by omega⟩
              have hfac : m.factorization q = (p ^ 2).factorization q + k.factorization q := by
                rw [hk, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) (by omega), Finsupp.add_apply]
              have hfacp : Even ((p ^ 2).factorization q) := by
                rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
                exact ⟨p.factorization q, by ring⟩
              have htot := hev q hqmem
              rw [hfac] at htot
              obtain ⟨a, ha⟩ := htot
              obtain ⟨b, hb⟩ := hfacp
              exact ⟨a - b, by omega⟩
            obtain ⟨r, hr⟩ := ih k hklt hk1 hkev
            exact ⟨p * r, by rw [hk, hr]; ring⟩
      exact haux n hn hall
    obtain ⟨p, hp, hnot⟩ := hex
    apply Finset.prod_eq_zero hp
    have hk : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp))
    rw [indepExpSingle_zero_pow E p _ hk, if_neg hnot]

lemma indepMonomialExp_one (E : ShortEllipticCurve) {B : Finset ℕ} (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    {n : ℕ} (hnB : ∀ p ∈ B, ¬ p ∣ n) :
    indepMonomialExp E 1 n =
      ∏ p ∈ n.primeFactors, rs15LocalRatio E p (n.factorization p) := by
  unfold indepMonomialExp
  apply Finset.prod_congr rfl
  intro p hp
  have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ n := (Nat.mem_primeFactors.mp hp).2.1
  have hpB : p ∉ B := fun h => hnB p h hp_dvd
  have hp3 : 3 ≤ p := prime_ge_three_of_not_mem_B h2B hp_prime hpB
  have hk : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp))
  exact indepExpSingle_one_pow E hp3 (hhasse p hp_prime hpB) hk

/-- Proof of **Proposition 2.1 (`ar:transfer`)**. -/
theorem prop_2_1_transfer_proof (E : ShortEllipticCurve) (B : Finset ℕ)
    (h2B : 2 ∈ B) (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) (Lval : ℤ → ℝ)
    (rs : RS15ProgressionInput E B N₀ κ a Φ Lval) (r : Fin 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ n : ℕ, 1 ≤ n →
      (∀ p ∈ B, ¬ p ∣ n) → (n : ℝ) ≤ X ^ (1 / 100 : ℝ) →
      let M_r := (if r = 0 then rs.c0 else rs.c1) * X
      |progAvg N₀ κ a Φ M_r X Lval r (fun d => (chiQuad d n : ℝ)) -
        indepMonomialExp E r n| ≤ C * X ^ (-(1 / 11 : ℝ)) := by
  fin_cases r
  · -- Case r = 0
    obtain ⟨Cε, hCε, hprop1⟩ := rs.prop1 (1 / 1000) (by norm_num) (by norm_num)
    refine ⟨Cε / rs.c0, div_pos hCε rs.hc0, ?_⟩
    intro X hX n hn hnB hnX
    simp only [Fin.zero_eta, ↓reduceIte]
    have hXpos : 0 < X := by linarith
    have hX1 : 1 ≤ X := by linarith
    have hn_le : (n : ℝ) ≤ X ^ ((1 / 2 : ℝ) - 1 / 1000) := by
      exact le_trans hnX (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
    have h1 := hprop1 X hX n hn hnB hn_le
    rw [indepMonomialExp_zero E hn]
    have havg : progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => (chiQuad d n : ℝ)) -
        (if IsSquare n then ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) + 1) else 0) =
        ((∑ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) * (chiQuad d n : ℝ)) -
          rs.c0 * X * (if IsSquare n then ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) + 1) else 0)) /
          (rs.c0 * X) := by
      unfold progAvg
      have hc0 : rs.c0 ≠ 0 := rs.hc0.ne'
      have hX0 : X ≠ 0 := hXpos.ne'
      simp only [↓reduceIte, mul_one]
      field_simp [hc0, hX0]
    rw [havg, abs_div, abs_of_pos (mul_pos rs.hc0 hXpos)]
    have hn_pow : (n : ℝ) ^ (1 / 2 : ℝ) ≤ X ^ ((1 / 100 : ℝ) * (1 / 2 : ℝ)) := by
      calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ (X ^ (1 / 100 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hnX (by norm_num)
        _ = X ^ ((1 / 100 : ℝ) * (1 / 2 : ℝ)) := (Real.rpow_mul hXpos.le _ _).symm
    have hpow_comb :
        X ^ ((1 / 2 : ℝ) + 1 / 1000) * X ^ ((1 / 100 : ℝ) * (1 / 2 : ℝ)) / X ≤
          X ^ (-(1 / 11 : ℝ)) := by
      rw [← Real.rpow_add hXpos, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hXpos]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    calc |((∑ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) * (chiQuad d n : ℝ)) -
            rs.c0 * X * (if IsSquare n then ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) + 1) else 0))| /
            (rs.c0 * X)
        ≤ (Cε * X ^ ((1 / 2 : ℝ) + 1 / 1000) * (n : ℝ) ^ (1 / 2 : ℝ)) / (rs.c0 * X) :=
          div_le_div_of_nonneg_right h1 (mul_pos rs.hc0 hXpos).le
      _ ≤ (Cε * X ^ ((1 / 2 : ℝ) + 1 / 1000) * X ^ ((1 / 100 : ℝ) * (1 / 2 : ℝ))) / (rs.c0 * X) := by
          apply div_le_div_of_nonneg_right _ (mul_pos rs.hc0 hXpos).le
          have : 0 ≤ Cε * X ^ ((1 / 2 : ℝ) + 1 / 1000) := by positivity
          exact mul_le_mul_of_nonneg_left hn_pow this
      _ = (Cε / rs.c0) * (X ^ ((1 / 2 : ℝ) + 1 / 1000) * X ^ ((1 / 100 : ℝ) * (1 / 2 : ℝ)) / X) := by
          ring
      _ ≤ (Cε / rs.c0) * X ^ (-(1 / 11 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_comb (div_pos hCε rs.hc0).le
  · -- Case r = 1
    obtain ⟨Cε, hCε, hprop2⟩ := rs.prop2 (1 / 1000) (by norm_num) (by norm_num)
    refine ⟨Cε / rs.c1, div_pos hCε rs.hc1, ?_⟩
    intro X hX n hn hnB hnX
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.mk_one, h10, ↓reduceIte]
    have hXpos : 0 < X := by linarith
    have hX1 : 1 ≤ X := by linarith
    have hn_le : (n : ℝ) ≤ X ^ (1 / 3 : ℝ) := by
      exact le_trans hnX (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
    have h2 := hprop2 X hX n hn hnB hn_le
    have main_eq :
        (2 / (N₀ : ℝ)) * (∫ t in (0 : ℝ)..3, Φ.Φ t) * rs.L_a_half * rs.L_sym2 1 *
          (rs.G_bad * (rs15TwistedG E B n * rs15SquarefreeCoeff E n)) * X =
        rs.c1 * X * (∏ p ∈ n.primeFactors, rs15LocalRatio E p (n.factorization p)) := by
      rw [rs15TwistedG_mul_rs15SquarefreeCoeff rs.G_good_tendsto hhasse hn hnB, rs.c1_eq]
      ring
    rw [main_eq] at h2
    rw [indepMonomialExp_one E h2B hhasse hnB]
    have havg : progAvg N₀ κ a Φ (rs.c1 * X) X Lval 1 (fun d => (chiQuad d n : ℝ)) -
        (∏ p ∈ n.primeFactors, rs15LocalRatio E p (n.factorization p)) =
        ((∑ d ∈ coprimeProgFinset N₀ κ a X,
            Φ.Φ ((κ : ℝ) * (d : ℝ) / X) * Lval d * (chiQuad d n : ℝ)) -
          rs.c1 * X * (∏ p ∈ n.primeFactors, rs15LocalRatio E p (n.factorization p))) /
          (rs.c1 * X) := by
      unfold progAvg
      have hc1 : rs.c1 ≠ 0 := rs.hc1.ne'
      have hX0 : X ≠ 0 := hXpos.ne'
      simp only [h10, ↓reduceIte]
      field_simp [hc1, hX0]
    rw [havg, abs_div, abs_of_pos (mul_pos rs.hc1 hXpos)]
    have hn_pow : (n : ℝ) ^ (3 / 8 : ℝ) ≤ X ^ ((1 / 100 : ℝ) * (3 / 8 : ℝ)) := by
      calc (n : ℝ) ^ (3 / 8 : ℝ) ≤ (X ^ (1 / 100 : ℝ)) ^ (3 / 8 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hnX (by norm_num)
        _ = X ^ ((1 / 100 : ℝ) * (3 / 8 : ℝ)) := (Real.rpow_mul hXpos.le _ _).symm
    have hpow_comb :
        X ^ ((7 / 8 : ℝ) + 1 / 1000) * X ^ ((1 / 100 : ℝ) * (3 / 8 : ℝ)) / X ≤
          X ^ (-(1 / 11 : ℝ)) := by
      rw [← Real.rpow_add hXpos, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hXpos]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    calc |(∑ d ∈ coprimeProgFinset N₀ κ a X,
            Φ.Φ ((κ : ℝ) * (d : ℝ) / X) * Lval d * (chiQuad d n : ℝ)) -
          rs.c1 * X * (∏ p ∈ n.primeFactors, rs15LocalRatio E p (n.factorization p))| /
          (rs.c1 * X)
        ≤ (Cε * X ^ ((7 / 8 : ℝ) + 1 / 1000) * (n : ℝ) ^ (3 / 8 : ℝ)) / (rs.c1 * X) :=
          div_le_div_of_nonneg_right h2 (mul_pos rs.hc1 hXpos).le
      _ ≤ (Cε * X ^ ((7 / 8 : ℝ) + 1 / 1000) * X ^ ((1 / 100 : ℝ) * (3 / 8 : ℝ))) / (rs.c1 * X) := by
          apply div_le_div_of_nonneg_right _ (mul_pos rs.hc1 hXpos).le
          have : 0 ≤ Cε * X ^ ((7 / 8 : ℝ) + 1 / 1000) := by positivity
          exact mul_le_mul_of_nonneg_left hn_pow this
      _ = (Cε / rs.c1) * (X ^ ((7 / 8 : ℝ) + 1 / 1000) * X ^ ((1 / 100 : ℝ) * (3 / 8 : ℝ)) / X) := by
          ring
      _ ≤ (Cε / rs.c1) * X ^ (-(1 / 11 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_comb (div_pos hCε rs.hc1).le

end ShaTwistTails.Proofs
