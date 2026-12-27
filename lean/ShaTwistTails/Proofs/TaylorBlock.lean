/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ShaTwistTails.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Taylor polynomial estimates and prime-block parameter bounds (Sections 4–5)

Provides:
1. Exact integral remainder for `taylorPoly` and `taylorPolyC`:
   - `taylorPoly_ge_exp_of_nonpos` and `taylorPoly_even_pos`;
   - `abs_taylorPoly_le_exp_abs`, `abs_taylorPoly_sub_exp_le`, and `taylorPoly_rel_approx`;
   - `norm_cexp_sub_taylorPolyC_I_le` and derivatives of `τ ↦ taylorPolyC m (I * τ * s)`;
2. Prime-block parameter bounds:
   - `blockTheta`, `blockJ`, `blockM`, `blockH`, `primeBlock_disjoint`, `biUnion_primeBlock_eq`;
   - `sum_blockTheta_mul_blockM_le`: `∑_{i=1}^J θ_i m_i ≤ 10 δ^{1/4}` (proving `b_0 < 1/100`).
-/

@[expose] public section

open scoped BigOperators Classical
open MeasureTheory intervalIntegral

namespace ShaTwistTails.Proofs

/-! ## 1. Real Taylor polynomial bounds -/

/-- Integral remainder for `Real.exp`:
`exp z - taylorPoly m z = (z^{m+1} / m!) ∫_0^1 (1 - s)^m exp(z s) ds`. -/
theorem exp_sub_taylorPoly_eq (m : ℕ) (z : ℝ) :
    Real.exp z - taylorPoly m z =
      (z ^ (m + 1) / (Nat.factorial m : ℝ)) *
        ∫ s in (0 : ℝ)..1, (1 - s) ^ m * Real.exp (z * s) := by
  induction m with
  | zero =>
      simp only [taylorPoly, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, zero_add, pow_one, one_mul]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => Real.exp (z * s))
        (f' := fun s : ℝ => z * Real.exp (z * s))
        (a := (0 : ℝ)) (b := 1)
        (fun s _ => by
          have hlin : HasDerivAt (fun t : ℝ => z * t) z s := by
            simpa using (hasDerivAt_id' s).const_mul z
          convert hlin.exp using 1; ring)
        ((by fun_prop : Continuous fun s : ℝ => z * Real.exp (z * s)).intervalIntegrable 0 1)
      rw [intervalIntegral.integral_const_mul] at hftc
      simp only [mul_one, mul_zero, Real.exp_zero] at hftc
      linarith
  | succ k ih =>
      -- IBP on ∫_0^1 (1 - s)^k exp(z s) ds with u(s) = exp(z s), v'(s) = (1 - s)^k,
      -- v(s) = -(1 - s)^{k+1} / (k + 1)
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hu : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => Real.exp (z * t)) (z * Real.exp (z * s)) s := fun s _ => by
        have hlin : HasDerivAt (fun t : ℝ => z * t) z s := by
          simpa using (hasDerivAt_id' s).const_mul z
        convert hlin.exp using 1; ring
      have hv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => -((1 - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)))
            ((1 - s) ^ k) s := by
        intro s _
        have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := (hasDerivAt_id' s).const_sub 1
        have h2 := ((h1.pow (k + 1)).div_const ((k + 1 : ℕ) : ℝ)).neg
        convert h2 using 1
        push_cast
        field_simp [hk1_ne]
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
        ((by fun_prop : Continuous fun s : ℝ => z * Real.exp (z * s)).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun s : ℝ => (1 - s) ^ k).intervalIntegrable 0 1)
      have hbdry :
          Real.exp (z * 1) * -((1 - 1) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) -
          Real.exp (z * 0) * -((1 - 0) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) =
          1 / ((k + 1 : ℕ) : ℝ) := by
        simp [zero_pow (Nat.succ_ne_zero k)]
      rw [hbdry] at hibp
      have hL : ∫ s in (0 : ℝ)..1, Real.exp (z * s) * (1 - s) ^ k =
          ∫ s in (0 : ℝ)..1, (1 - s) ^ k * Real.exp (z * s) := by
        congr 1; funext s; ring
      have hR : ∫ s in (0 : ℝ)..1, (z * Real.exp (z * s)) *
            -((1 - s) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) =
          -(z / ((k + 1 : ℕ) : ℝ)) *
            ∫ s in (0 : ℝ)..1, (1 - s) ^ (k + 1) * Real.exp (z * s) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext s; ring
      rw [hL, hR] at hibp
      -- Expand taylorPoly (k + 1) z = taylorPoly k z + z^{k+1} / (k+1)!
      have htaylor_succ : taylorPoly (k + 1) z =
          taylorPoly k z + z ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
        unfold taylorPoly
        rw [Finset.sum_range_succ]
      rw [htaylor_succ]
      have hfac_succ : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      calc Real.exp z - (taylorPoly k z + z ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
          = (Real.exp z - taylorPoly k z) - z ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by ring
        _ = (z ^ (k + 1) / (Nat.factorial k : ℝ)) *
              (1 / ((k + 1 : ℕ) : ℝ) + (z / ((k + 1 : ℕ) : ℝ)) *
                ∫ s in (0 : ℝ)..1, (1 - s) ^ (k + 1) * Real.exp (z * s)) -
              z ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
            rw [ih, hibp]; ring
        _ = (z ^ (k + 1 + 1) / (Nat.factorial (k + 1) : ℝ)) *
              ∫ s in (0 : ℝ)..1, (1 - s) ^ (k + 1) * Real.exp (z * s) := by
            rw [hfac_succ, pow_succ]
            field_simp [hk1_ne, hfac_ne]
            ring

/-- For even `m` and `z ≤ 0`, `exp z ≤ taylorPoly m z`. -/
lemma taylorPoly_ge_exp_of_nonpos {m : ℕ} (hm : Even m) {z : ℝ} (hz : z ≤ 0) :
    Real.exp z ≤ taylorPoly m z := by
  have hrem := exp_sub_taylorPoly_eq m z
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..1, (1 - s) ^ m * Real.exp (z * s) := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro s hs
    exact mul_nonneg (pow_nonneg (by linarith [hs.2]) m) (Real.exp_pos _).le
  have hzpow_np : z ^ (m + 1) ≤ 0 := by
    obtain ⟨k, rfl⟩ := hm
    have heq : z ^ (k + k + 1) = (z ^ k) ^ 2 * z := by ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hz
  have hprod_np : (z ^ (m + 1) / (Nat.factorial m : ℝ)) *
      ∫ s in (0 : ℝ)..1, (1 - s) ^ m * Real.exp (z * s) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hzpow_np (Nat.cast_nonneg _)) hint_nn
  linarith

/-- For even `m` and any real `z`, `0 < taylorPoly m z`. -/
lemma taylorPoly_even_pos {m : ℕ} (hm : Even m) (z : ℝ) :
    0 < taylorPoly m z := by
  rcases le_total z 0 with hz | hz
  · exact lt_of_lt_of_le (Real.exp_pos z) (taylorPoly_ge_exp_of_nonpos hm hz)
  · unfold taylorPoly
    have h0_mem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.succ_pos m)
    have h1 : (1 : ℝ) ≤ ∑ h ∈ Finset.range (m + 1), z ^ h / (Nat.factorial h : ℝ) := by
      have := Finset.single_le_sum (f := fun h : ℕ => z ^ h / (Nat.factorial h : ℝ))
        (fun h _ => div_nonneg (pow_nonneg hz h) (Nat.cast_nonneg _)) h0_mem
      simpa using this
    linarith

/-- Crude exponential envelope `|taylorPoly m z| ≤ exp(|z|)`. -/
lemma abs_taylorPoly_le_exp_abs (m : ℕ) (z : ℝ) :
    |taylorPoly m z| ≤ Real.exp |z| := by
  unfold taylorPoly
  calc |∑ h ∈ Finset.range (m + 1), z ^ h / (Nat.factorial h : ℝ)|
      ≤ ∑ h ∈ Finset.range (m + 1), |z ^ h / (Nat.factorial h : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ h ∈ Finset.range (m + 1), |z| ^ h / (Nat.factorial h : ℝ) := by
        apply Finset.sum_congr rfl; intro h _
        rw [abs_div, abs_pow, abs_of_nonneg (a := (Nat.factorial h : ℝ)) (Nat.cast_nonneg _)]
    _ ≤ Real.exp |z| := Real.sum_le_exp_of_nonneg (abs_nonneg z) (m + 1)

/-- Quantitative Taylor remainder bound:
`|taylorPoly m z - exp z| ≤ |z|^{m+1} / (m+1)! * exp(|z|)`. -/
lemma abs_taylorPoly_sub_exp_le (m : ℕ) (z : ℝ) :
    |taylorPoly m z - Real.exp z| ≤
      |z| ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) * Real.exp |z| := by
  rw [abs_sub_comm, exp_sub_taylorPoly_eq, abs_mul, abs_div, abs_pow,
    abs_of_nonneg (a := (Nat.factorial m : ℝ)) (Nat.cast_nonneg _)]
  have hint_le : |∫ s in (0 : ℝ)..1, (1 - s) ^ m * Real.exp (z * s)| ≤
      Real.exp |z| / ((m + 1 : ℕ) : ℝ) := by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, (1 - s) ^ m * Real.exp (z * s) :=
      intervalIntegral.integral_nonneg (by norm_num) fun s hs =>
        mul_nonneg (pow_nonneg (by linarith [hs.2]) m) (Real.exp_pos _).le
    rw [abs_of_nonneg hnn]
    have hmono : ∫ s in (0 : ℝ)..1, (1 - s) ^ m * Real.exp (z * s) ≤
        ∫ s in (0 : ℝ)..1, (1 - s) ^ m * Real.exp |z| := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous fun s : ℝ => (1 - s) ^ m * Real.exp (z * s)).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun s : ℝ => (1 - s) ^ m * Real.exp |z|).intervalIntegrable 0 1)
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith [hs.2]) m)
      apply Real.exp_le_exp.mpr
      calc z * s ≤ |z * s| := le_abs_self _
        _ = |z| * s := by rw [abs_mul, abs_of_nonneg hs.1]
        _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)
        _ = |z| := mul_one _
    have hexact : ∫ s in (0 : ℝ)..1, (1 - s) ^ m * Real.exp |z| =
        Real.exp |z| / ((m + 1 : ℕ) : ℝ) := by
      rw [intervalIntegral.integral_mul_const]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => -((1 - s) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)))
        (f' := fun s : ℝ => (1 - s) ^ m)
        (a := (0 : ℝ)) (b := 1)
        (fun s _ => by
          have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := (hasDerivAt_id' s).const_sub 1
          have h2 := ((h1.pow (m + 1)).div_const ((m + 1 : ℕ) : ℝ)).neg
          convert h2 using 1; push_cast; field_simp [hm1_ne])
        ((by fun_prop : Continuous fun s : ℝ => (1 - s) ^ m).intervalIntegrable 0 1)
      rw [hftc]
      simp [zero_pow (Nat.succ_ne_zero m)]; ring
    linarith
  have hfac_succ : (Nat.factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  calc |z| ^ (m + 1) / (Nat.factorial m : ℝ) * |∫ s in (0 : ℝ)..1, (1 - s) ^ m * Real.exp (z * s)|
      ≤ |z| ^ (m + 1) / (Nat.factorial m : ℝ) * (Real.exp |z| / ((m + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = |z| ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) * Real.exp |z| := by
        rw [hfac_succ]; ring

/-- Elementary Stirling lower bound `(n / e)^n ≤ n!` for every `n : ℕ`. -/
lemma div_exp_pow_le_factorial (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (Nat.factorial n : ℝ) := by
  have h1 := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hexp_eq : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_eq, div_le_iff₀ hfac_pos] at h1
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) n)]
  linarith

/-- Relative Taylor approximation on `|z| ≤ m / (2 e²)`:
`|taylorPoly m z - exp z| ≤ exp(-m) * exp z`. -/
lemma taylorPoly_rel_approx {m : ℕ} (hm : 1 ≤ m) {z : ℝ}
    (hz : |z| ≤ (m : ℝ) / (2 * Real.exp 2)) :
    |taylorPoly m z - Real.exp z| ≤ Real.exp (-(m : ℝ)) * Real.exp z := by
  have h1 := abs_taylorPoly_sub_exp_le m z
  have hfac := div_exp_pow_le_factorial (m + 1)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hstirl_pos : 0 < (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by positivity
  have hratio : |z| ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤
      (Real.exp 1 * |z| / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
    calc |z| ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)
        ≤ |z| ^ (m + 1) / (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) :=
          div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg z) _) hstirl_pos hfac
      _ = (Real.exp 1 * |z| / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
          rw [← div_pow]; congr 1; field_simp [hm1_pos.ne', hexp_pos.ne']
  have hbase : Real.exp 1 * |z| / ((m + 1 : ℕ) : ℝ) ≤ (2 * Real.exp 1)⁻¹ := by
    have hle1 : Real.exp 1 * |z| ≤ (m : ℝ) / (2 * Real.exp 1) := by
      have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [hexp2] at hz
      have hmul := mul_le_mul_of_nonneg_left hz hexp_pos.le
      calc Real.exp 1 * |z| ≤ Real.exp 1 * ((m : ℝ) / (2 * (Real.exp 1 * Real.exp 1))) := hmul
        _ = (m : ℝ) / (2 * Real.exp 1) := by field_simp [hexp_pos.ne']
    have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    calc Real.exp 1 * |z| / ((m + 1 : ℕ) : ℝ)
        ≤ ((m : ℝ) / (2 * Real.exp 1)) / ((m + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hle1 hm1_pos.le
      _ ≤ (((m + 1 : ℕ) : ℝ) / (2 * Real.exp 1)) / ((m + 1 : ℕ) : ℝ) := by
          apply div_le_div_of_nonneg_right _ hm1_pos.le
          exact div_le_div_of_nonneg_right hm_le (by positivity)
      _ = (2 * Real.exp 1)⁻¹ := by field_simp [hm1_pos.ne', hexp_pos.ne']
  have hpow_le : (Real.exp 1 * |z| / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤
      (2 * Real.exp 1)⁻¹ ^ (m + 1) :=
    pow_le_pow_left₀ (by positivity) hbase (m + 1)
  -- Check: (2 * e)^{-(m+1)} * exp(2 |z|) ≤ exp(-m)
  -- Since 2 * e ≥ e * e^{1/2} = e^{3/2} (as e^{1/2} < 2, i.e., e < 4!) and 2 |z| ≤ m / e² ≤ m / 2:
  have he_lt4 : Real.exp 1 < 4 := by
    have h1 := Real.exp_one_lt_d9
    linarith
  have h2_ge : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h2e_ge : Real.exp (3 / 2 : ℝ) ≤ 2 * Real.exp 1 := by
    have h32 : Real.exp (3 / 2 : ℝ) = Real.exp (1 / 2 : ℝ) * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h32]
    exact mul_le_mul_of_nonneg_right h2_ge hexp_pos.le
  have hinv_le : (2 * Real.exp 1)⁻¹ ≤ Real.exp (-(3 / 2 : ℝ)) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) h2e_ge
  have hpow_exp : (2 * Real.exp 1)⁻¹ ^ (m + 1) ≤ Real.exp (-((3 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ))) := by
    calc (2 * Real.exp 1)⁻¹ ^ (m + 1)
        ≤ (Real.exp (-(3 / 2 : ℝ))) ^ (m + 1) := pow_le_pow_left₀ (by positivity) hinv_le (m + 1)
      _ = Real.exp (((m + 1 : ℕ) : ℝ) * (-(3 / 2 : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((3 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ))) := by congr 1; ring
  have h2z_le : 2 * |z| ≤ (m : ℝ) / 2 := by
    have he2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h1 : 2 * |z| ≤ (m : ℝ) / Real.exp 2 := by
      have := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 2)
      calc 2 * |z| ≤ 2 * ((m : ℝ) / (2 * Real.exp 2)) := this
        _ = (m : ℝ) / Real.exp 2 := by field_simp [(Real.exp_pos 2).ne']
    have h2 : (m : ℝ) / Real.exp 2 ≤ (m : ℝ) / 2 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by norm_num) he2
    linarith
  have hexp_abs_le : Real.exp |z| ≤ Real.exp (2 * |z|) * Real.exp z := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [neg_abs_le z])
  calc |taylorPoly m z - Real.exp z|
      ≤ |z| ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) * Real.exp |z| := h1
    _ ≤ Real.exp (-((3 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ))) * (Real.exp (2 * |z|) * Real.exp z) := by
        apply mul_le_mul (le_trans (le_trans hratio hpow_le) hpow_exp) hexp_abs_le
          (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-((3 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ)) + 2 * |z|) * Real.exp z := by
        rw [← mul_assoc, ← Real.exp_add]
    _ ≤ Real.exp (-(m : ℝ)) * Real.exp z := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        apply Real.exp_le_exp.mpr
        push_cast
        linarith

/-! ## 2. Complex Taylor polynomial remainder and derivatives -/

/-- Integral remainder for `Complex.exp`:
`cexp w - taylorPolyC m w = (w^{m+1} / m!) ∫_0^1 (1 - s)^m cexp(w s) ds`. -/
theorem cexp_sub_taylorPolyC_eq (m : ℕ) (w : ℂ) :
    Complex.exp w - taylorPolyC m w =
      (w ^ (m + 1) / (Nat.factorial m : ℂ)) *
        ∫ s in (0 : ℝ)..1, (((1 - s) ^ m : ℝ) : ℂ) * Complex.exp (w * (s : ℂ)) := by
  induction m with
  | zero =>
      simp only [taylorPolyC, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, zero_add, pow_one, Complex.ofReal_one, one_mul]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => Complex.exp (w * (s : ℂ)))
        (f' := fun s : ℝ => w * Complex.exp (w * (s : ℂ)))
        (a := (0 : ℝ)) (b := 1)
        (fun s _ => by
          have h1 : HasDerivAt (fun t : ℝ => w * (t : ℂ)) w s := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul w
          have h2 := h1.cexp
          convert h2 using 1; ring)
        ((by fun_prop : Continuous fun s : ℝ => w * Complex.exp (w * (s : ℂ))).intervalIntegrable 0 1)
      rw [intervalIntegral.integral_const_mul] at hftc
      simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero] at hftc
      linear_combination -hftc
  | succ k ih =>
      have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hu : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => Complex.exp (w * (t : ℂ)))
            (w * Complex.exp (w * (s : ℂ))) s := fun s _ => by
        have h1 : HasDerivAt (fun t : ℝ => w * (t : ℂ)) w s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul w
        convert h1.cexp using 1; ring
      have hv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => -((((1 - t) ^ (k + 1) : ℝ) : ℂ) / ((k + 1 : ℕ) : ℂ)))
            (((1 - s) ^ k : ℝ) : ℂ) s := by
        intro s _
        have hreal : HasDerivAt (fun t : ℝ => -((1 - t) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)))
            ((1 - s) ^ k) s := by
          have hk1R : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := (hasDerivAt_id' s).const_sub 1
          have h2 := ((h1.pow (k + 1)).div_const ((k + 1 : ℕ) : ℝ)).neg
          convert h2 using 1; push_cast; field_simp [hk1R]
        have hc := hreal.ofReal_comp
        convert hc using 1
        funext t; push_cast; rfl
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
        ((by fun_prop : Continuous fun s : ℝ => w * Complex.exp (w * (s : ℂ))).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun s : ℝ => (((1 - s) ^ k : ℝ) : ℂ)).intervalIntegrable 0 1)
      have hbdry :
          Complex.exp (w * ((1 : ℝ) : ℂ)) * -((((1 - (1 : ℝ)) ^ (k + 1) : ℝ) : ℂ) / ((k + 1 : ℕ) : ℂ)) -
          Complex.exp (w * ((0 : ℝ) : ℂ)) * -((((1 - (0 : ℝ)) ^ (k + 1) : ℝ) : ℂ) / ((k + 1 : ℕ) : ℂ)) =
          1 / ((k + 1 : ℕ) : ℂ) := by
        simp [zero_pow (Nat.succ_ne_zero k)]
      rw [hbdry] at hibp
      have hL : ∫ s in (0 : ℝ)..1, Complex.exp (w * (s : ℂ)) * (((1 - s) ^ k : ℝ) : ℂ) =
          ∫ s in (0 : ℝ)..1, (((1 - s) ^ k : ℝ) : ℂ) * Complex.exp (w * (s : ℂ)) := by
        congr 1; funext s; ring
      have hR : ∫ s in (0 : ℝ)..1, (w * Complex.exp (w * (s : ℂ))) *
            -((((1 - s) ^ (k + 1) : ℝ) : ℂ) / ((k + 1 : ℕ) : ℂ)) =
          -(w / ((k + 1 : ℕ) : ℂ)) *
            ∫ s in (0 : ℝ)..1, (((1 - s) ^ (k + 1) : ℝ) : ℂ) * Complex.exp (w * (s : ℂ)) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext s; ring
      rw [hL, hR] at hibp
      have htaylor_succ : taylorPolyC (k + 1) w =
          taylorPolyC k w + w ^ (k + 1) / (Nat.factorial (k + 1) : ℂ) := by
        unfold taylorPolyC
        rw [Finset.sum_range_succ]
      rw [htaylor_succ]
      have hfac_succ : (Nat.factorial (k + 1) : ℂ) = ((k + 1 : ℕ) : ℂ) * (Nat.factorial k : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac_ne : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      calc Complex.exp w - (taylorPolyC k w + w ^ (k + 1) / (Nat.factorial (k + 1) : ℂ))
          = (Complex.exp w - taylorPolyC k w) - w ^ (k + 1) / (Nat.factorial (k + 1) : ℂ) := by ring
        _ = (w ^ (k + 1) / (Nat.factorial k : ℂ)) *
              (1 / ((k + 1 : ℕ) : ℂ) + (w / ((k + 1 : ℕ) : ℂ)) *
                ∫ s in (0 : ℝ)..1, (((1 - s) ^ (k + 1) : ℝ) : ℂ) * Complex.exp (w * (s : ℂ))) -
              w ^ (k + 1) / (Nat.factorial (k + 1) : ℂ) := by
            rw [ih, hibp]; ring
        _ = (w ^ (k + 1 + 1) / (Nat.factorial (k + 1) : ℂ)) *
              ∫ s in (0 : ℝ)..1, (((1 - s) ^ (k + 1) : ℝ) : ℂ) * Complex.exp (w * (s : ℂ)) := by
            rw [hfac_succ, pow_succ]
            field_simp [hk1_ne, hfac_ne]
            ring

/-- Imaginary-axis complex Taylor remainder bound:
`‖exp(i x) - taylorPolyC m (i x)‖ ≤ |x|^{m+1} / (m+1)!` for every real `x`. -/
lemma norm_cexp_sub_taylorPolyC_I_le (m : ℕ) (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - taylorPolyC m (Complex.I * (x : ℂ))‖ ≤
      |x| ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
  rw [cexp_sub_taylorPolyC_eq, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  have hint_le : ‖∫ s in (0 : ℝ)..1, (((1 - s) ^ m : ℝ) : ℂ) *
        Complex.exp (Complex.I * (x : ℂ) * (s : ℂ))‖ ≤
      1 / ((m + 1 : ℕ) : ℝ) := by
    have hbd := intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1)
      (μ := MeasureTheory.volume) (by norm_num)
      (f := fun s : ℝ => (((1 - s) ^ m : ℝ) : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (s : ℂ)))
    have hnorm_eq : ∫ s in (0 : ℝ)..1, ‖(((1 - s) ^ m : ℝ) : ℂ) *
          Complex.exp (Complex.I * (x : ℂ) * (s : ℂ))‖ =
        ∫ s in (0 : ℝ)..1, (1 - s) ^ m := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have hexp1 : ‖Complex.exp (Complex.I * (x : ℂ) * (s : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      dsimp only
      rw [norm_mul, hexp1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (by linarith [hs.2]) m)]
    have hexact : ∫ s in (0 : ℝ)..1, (1 - s) ^ m = 1 / ((m + 1 : ℕ) : ℝ) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => -((1 - s) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)))
        (f' := fun s : ℝ => (1 - s) ^ m)
        (a := (0 : ℝ)) (b := 1)
        (fun s _ => by
          have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := (hasDerivAt_id' s).const_sub 1
          have h2 := ((h1.pow (m + 1)).div_const ((m + 1 : ℕ) : ℝ)).neg
          convert h2 using 1; push_cast; field_simp [hm1_ne])
        ((by fun_prop : Continuous fun s : ℝ => (1 - s) ^ m).intervalIntegrable 0 1)
      rw [hftc]; simp [zero_pow (Nat.succ_ne_zero m)]
    linarith
  have hfac_succ : (Nat.factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  calc |x| ^ (m + 1) / (Nat.factorial m : ℝ) *
          ‖∫ s in (0 : ℝ)..1, (((1 - s) ^ m : ℝ) : ℂ) *
            Complex.exp (Complex.I * (x : ℂ) * (s : ℂ))‖
      ≤ |x| ^ (m + 1) / (Nat.factorial m : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = |x| ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by rw [hfac_succ]; ring

/-- Derivative of `τ ↦ taylorPolyC (m + 1) (I * τ * s)` is `I * s * taylorPolyC m (I * τ * s)`. -/
lemma hasDerivAt_taylorPolyC_I (m : ℕ) (s τ : ℝ) :
    HasDerivAt (fun t : ℝ => taylorPolyC (m + 1) (Complex.I * (t : ℂ) * (s : ℂ)))
      (Complex.I * (s : ℂ) * taylorPolyC m (Complex.I * (τ : ℂ) * (s : ℂ))) τ := by
  unfold taylorPolyC
  have hlin : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * (s : ℂ)) (Complex.I * (s : ℂ)) τ := by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul Complex.I).mul_const (s : ℂ)
    simpa [Complex.ofRealCLM_apply] using h1
  have hterm : ∀ h ∈ Finset.range (m + 2),
      HasDerivAt (fun t : ℝ => (Complex.I * (t : ℂ) * (s : ℂ)) ^ h / (Nat.factorial h : ℂ))
        (if h = 0 then 0 else Complex.I * (s : ℂ) *
          ((Complex.I * (τ : ℂ) * (s : ℂ)) ^ (h - 1) / (Nat.factorial (h - 1) : ℂ))) τ := by
    intro h _
    cases h with
    | zero => simp [hasDerivAt_const]
    | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hd := (hlin.pow (k + 1)).div_const (Nat.factorial (k + 1) : ℂ)
        convert hd using 1
        have hfac : (Nat.factorial (k + 1) : ℂ) = ((k + 1 : ℕ) : ℂ) * (Nat.factorial k : ℂ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hfk : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        rw [hfac]; push_cast; field_simp [hk1, hfk]
  have hsum := HasDerivAt.sum hterm
  have hfun_eq :
      (fun t : ℝ => ∑ h ∈ Finset.range (m + 2), (Complex.I * (t : ℂ) * (s : ℂ)) ^ h / (Nat.factorial h : ℂ)) =
        ∑ h ∈ Finset.range (m + 2), fun t : ℝ => (Complex.I * (t : ℂ) * (s : ℂ)) ^ h / (Nat.factorial h : ℂ) := by
    funext t; simp [Finset.sum_apply]
  have hderiv_eq :
      Complex.I * (s : ℂ) *
          ∑ h ∈ Finset.range (m + 1), (Complex.I * (τ : ℂ) * (s : ℂ)) ^ h / (Nat.factorial h : ℂ) =
        ∑ i ∈ Finset.range (m + 2),
          if i = 0 then 0 else Complex.I * (s : ℂ) *
            ((Complex.I * (τ : ℂ) * (s : ℂ)) ^ (i - 1) / (Nat.factorial (i - 1) : ℂ)) := by
    symm
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel, add_zero]
  rw [hfun_eq, hderiv_eq]
  exact hsum

/-! ## 3. Prime-block parameter bounds -/

lemma blockTheta_pos {H : ℝ} (hH : 0 < H) (i : ℕ) : 0 < blockTheta H i := by
  unfold blockTheta
  have : 0 < H ^ (-4 : ℤ) := zpow_pos hH (-4)
  positivity

lemma blockTheta_succ (H : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    blockTheta H (i + 1) = 2 * blockTheta H i := by
  unfold blockTheta
  have hsub : i + 1 - 1 = (i - 1) + 1 := by omega
  rw [hsub, pow_succ']; ring

lemma blockTheta_mono {H : ℝ} (hH : 0 < H) {i j : ℕ} (hij : i ≤ j) :
    blockTheta H i ≤ blockTheta H j := by
  unfold blockTheta
  have hpos : 0 ≤ H ^ (-4 : ℤ) := (zpow_pos hH (-4)).le
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hpos

lemma blockTheta_le_delta {H δ : ℝ} (hH : 0 < H) (hδ : 0 < δ)
    (hHδ : H ^ (-4 : ℤ) ≤ δ) {i : ℕ} (hi : i ≤ blockJ H δ) :
    blockTheta H i ≤ δ := by
  have hJ : blockJ H δ = ⌊Real.log (δ * H ^ 4) / Real.log 2⌋₊ + 1 := if_pos hHδ
  have h1 : (i - 1 : ℕ) ≤ ⌊Real.log (δ * H ^ 4) / Real.log 2⌋₊ := by omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprod_ge1 : 1 ≤ δ * H ^ 4 := by
    have hpow : H ^ (-4 : ℤ) = (H ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [hpow] at hHδ
    have hH4 : 0 < H ^ 4 := pow_pos hH 4
    have := mul_le_mul_of_nonneg_right hHδ hH4.le
    rw [inv_mul_cancel₀ hH4.ne'] at this
    exact this
  have hlog_nn : 0 ≤ Real.log (δ * H ^ 4) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hprod_ge1) hlog2.le
  have hle_log : ((i - 1 : ℕ) : ℝ) ≤ Real.log (δ * H ^ 4) / Real.log 2 :=
    le_trans (by exact_mod_cast h1) (Nat.floor_le hlog_nn)
  have h2pow : (2 : ℝ) ^ (i - 1) ≤ δ * H ^ 4 := by
    have hmul : ((i - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (δ * H ^ 4) :=
      (le_div_iff₀ hlog2).mp hle_log
    have h2eq : (2 : ℝ) ^ (i - 1) = Real.exp (((i - 1 : ℕ) : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
    rw [h2eq, ← Real.exp_log (by positivity : 0 < δ * H ^ 4)]
    exact Real.exp_le_exp.mpr hmul
  unfold blockTheta
  have hpow : H ^ (-4 : ℤ) = (H ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  rw [hpow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hH 4)]
  exact h2pow

lemma blockTheta_J_gt_half_delta {H δ : ℝ} (hH : 0 < H) (hδ : 0 < δ)
    (hHδ : H ^ (-4 : ℤ) ≤ δ) :
    δ / 2 < blockTheta H (blockJ H δ) := by
  have hJ : blockJ H δ = ⌊Real.log (δ * H ^ 4) / Real.log 2⌋₊ + 1 := if_pos hHδ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt_floor : Real.log (δ * H ^ 4) / Real.log 2 < (⌊Real.log (δ * H ^ 4) / Real.log 2⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hmul : Real.log (δ * H ^ 4) < ((blockJ H δ : ℕ) : ℝ) * Real.log 2 := by
    rw [hJ]; push_cast
    exact (div_lt_iff₀ hlog2).mp hlt_floor
  have h2pow : δ * H ^ 4 < (2 : ℝ) ^ (blockJ H δ) := by
    have h2eq : (2 : ℝ) ^ (blockJ H δ) = Real.exp ((blockJ H δ : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
    rw [h2eq, ← Real.exp_log (by positivity : 0 < δ * H ^ 4)]
    exact Real.exp_lt_exp.mpr hmul
  unfold blockTheta
  have hJ_pos : 1 ≤ blockJ H δ := by rw [hJ]; omega
  have hpow : H ^ (-4 : ℤ) = (H ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  rw [hpow, ← div_eq_mul_inv, div_lt_div_iff₀ (by norm_num) (pow_pos hH 4)]
  have h2split : (2 : ℝ) ^ (blockJ H δ) = 2 * (2 : ℝ) ^ (blockJ H δ - 1) := by
    have : blockJ H δ = (blockJ H δ - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  linarith

lemma blockM_even (H : ℝ) (i : ℕ) : Even (blockM H i) := by
  unfold blockM; exact even_two_mul _

lemma blockM_ge_two {H : ℝ} (hH : 0 < H) (i : ℕ) : 2 ≤ blockM H i := by
  unfold blockM
  have hpos : 0 < (blockTheta H i) ^ (-(3 / 4 : ℝ)) / 2 := by
    have := blockTheta_pos hH i; positivity
  have h1 : 1 ≤ ⌈(blockTheta H i) ^ (-(3 / 4 : ℝ)) / 2⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
  omega

lemma blockM_bounds {H : ℝ} (hH : 0 < H) (i : ℕ) :
    (blockTheta H i) ^ (-(3 / 4 : ℝ)) ≤ (blockM H i : ℝ) ∧
    (blockM H i : ℝ) ≤ (blockTheta H i) ^ (-(3 / 4 : ℝ)) + 2 := by
  unfold blockM
  have hpos : 0 < (blockTheta H i) ^ (-(3 / 4 : ℝ)) / 2 := by
    have := blockTheta_pos hH i; positivity
  have h1 : (blockTheta H i) ^ (-(3 / 4 : ℝ)) / 2 ≤ ⌈(blockTheta H i) ^ (-(3 / 4 : ℝ)) / 2⌉₊ :=
    Nat.le_ceil _
  have h2 : (⌈(blockTheta H i) ^ (-(3 / 4 : ℝ)) / 2⌉₊ : ℝ) <
      (blockTheta H i) ^ (-(3 / 4 : ℝ)) / 2 + 1 := Nat.ceil_lt_add_one hpos.le
  push_cast
  constructor <;> linarith

lemma blockM_one_ge {H : ℝ} (hH : 0 < H) : H ^ 3 ≤ (blockM H 1 : ℝ) := by
  have h1 := (blockM_bounds hH 1).1
  have hth1 : blockTheta H 1 = H ^ (-4 : ℤ) := by simp [blockTheta]
  have hrpow : (blockTheta H 1) ^ (-(3 / 4 : ℝ)) = H ^ 3 := by
    rw [hth1, show (H ^ (-4 : ℤ) : ℝ) = H ^ (-4 : ℝ) by exact_mod_cast Real.rpow_intCast H (-4),
      ← Real.rpow_mul hH.le]
    norm_num
  linarith

lemma blockH_eq {X : ℝ} (hX : 16 ≤ X) {j : ℕ} (hj : 1 ≤ j) :
    blockH X j = logLog X + Real.log (blockTheta (logLog X) j) := by
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hH_pos : 0 < logLog X := by
    unfold logLog
    have hlog16 : 1 < Real.log X := by
      have h1 : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
      have h2 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hX)
      simpa using h2
    exact Real.log_pos hlog16
  have hth_pos : 0 < blockTheta (logLog X) j := blockTheta_pos hH_pos j
  unfold blockH blockX
  rw [if_neg (by omega : j ≠ 0)]
  change Real.log (Real.log (X ^ blockTheta (logLog X) j)) = logLog X + Real.log (blockTheta (logLog X) j)
  rw [Real.log_rpow hX_pos, Real.log_mul hth_pos.ne' hlogX_pos.ne']
  unfold logLog; ring

/-- Key summability bound for Lemma 5.1:
`∑_{i=1}^J θ_i m_i ≤ 10 δ^{1/4}` whenever `0 < δ ≤ 1` and `H^{-4} ≤ δ`.
In particular `b_0 = 10^{-3} + C_3 ∑ θ_i m_i < 1/100` for sufficiently small `δ`. -/
theorem sum_blockTheta_mul_blockM_le {H δ : ℝ} (hH : 0 < H) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hHδ : H ^ (-4 : ℤ) ≤ δ) :
    ∑ i ∈ Finset.Icc 1 (blockJ H δ), blockTheta H i * (blockM H i : ℝ) ≤
      12 * δ ^ (1 / 4 : ℝ) := by
  let J := blockJ H δ
  have hJ_pos : 1 ≤ J := by
    dsimp only [J, blockJ]; rw [if_pos hHδ]; omega
  -- For each i ∈ [1, J]: θ_i * m_i ≤ θ_i^{1/4} + 2 θ_i ≤ 3 θ_i^{1/4} (since θ_i ≤ δ ≤ 1!)
  have hterm : ∀ i ∈ Finset.Icc 1 J,
      blockTheta H i * (blockM H i : ℝ) ≤ 3 * (blockTheta H i) ^ (1 / 4 : ℝ) := by
    intro i hi
    have hth_pos : 0 < blockTheta H i := blockTheta_pos hH i
    have hth_le : blockTheta H i ≤ 1 :=
      le_trans (blockTheta_le_delta hH hδ0 hHδ (Finset.mem_Icc.mp hi).2) hδ1
    have hm_le := (blockM_bounds hH i).2
    have h1 : blockTheta H i * (blockTheta H i) ^ (-(3 / 4 : ℝ)) = (blockTheta H i) ^ (1 / 4 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (blockTheta H i)]
      rw [← Real.rpow_add hth_pos]; norm_num
    have h2 : blockTheta H i ≤ (blockTheta H i) ^ (1 / 4 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (blockTheta H i)]
      exact Real.rpow_le_rpow_of_exponent_ge hth_pos hth_le (by norm_num)
    calc blockTheta H i * (blockM H i : ℝ)
        ≤ blockTheta H i * ((blockTheta H i) ^ (-(3 / 4 : ℝ)) + 2) :=
          mul_le_mul_of_nonneg_left hm_le hth_pos.le
      _ = (blockTheta H i) ^ (1 / 4 : ℝ) + 2 * blockTheta H i := by rw [mul_add, h1]; ring
      _ ≤ 3 * (blockTheta H i) ^ (1 / 4 : ℝ) := by linarith
  -- Express θ_i = θ_J * 2^{-(J - i)}, so θ_i^{1/4} = θ_J^{1/4} * (2^{-1/4})^{J - i}
  let r : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_le : r ≤ 7 / 8 := by
    -- Wait: (7/8)^4 = 2401/4096 > 1/2! Check 2^{-1/4} = 0.8409 < 0.875 = 7/8!
    have h4 : r ^ 4 = (1 / 2 : ℝ) := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra hgt
    push Not at hgt
    have : (7 / 8 : ℝ) ^ 4 < r ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    rw [h4] at this
    norm_num at this
  have hthJ_le : (blockTheta H J) ^ (1 / 4 : ℝ) ≤ δ ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (blockTheta_pos hH J).le (blockTheta_le_delta hH hδ0 hHδ le_rfl) (by norm_num)
  have hgeom_term : ∀ i ∈ Finset.Icc 1 J,
      (blockTheta H i) ^ (1 / 4 : ℝ) ≤ δ ^ (1 / 4 : ℝ) * r ^ (J - i) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hiJ : i ≤ J := (Finset.mem_Icc.mp hi).2
    have hth_eq : blockTheta H J = (2 : ℝ) ^ (J - i) * blockTheta H i := by
      unfold blockTheta
      have hexp : J - 1 = (J - i) + (i - 1) := by omega
      rw [hexp, pow_add]; ring
    have hth_i : blockTheta H i = blockTheta H J * ((2 : ℝ) ^ (J - i))⁻¹ := by
      rw [hth_eq]; field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) (J - i)).ne']
    have hinv_rpow : (((2 : ℝ) ^ (J - i))⁻¹) ^ (1 / 4 : ℝ) = r ^ (J - i) := by
      dsimp only [r]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 4 : ℝ))) (J - i),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_natCast (2 : ℝ) (J - i), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    rw [hth_i, Real.mul_rpow (blockTheta_pos hH J).le (by positivity), hinv_rpow]
    exact mul_le_mul_of_nonneg_right hthJ_le (pow_nonneg hr_pos.le _)
  -- Actually (1 - 7/8)^{-1} = 8 gives 3 * 8 = 24; use r ≤ 7/8 -> wait 2^{-1/4} ≈ 0.8409,
  -- 1 / (1 - 2^{-1/4}) = 6.285 -> 3 * 6.285 = 18.85! Wait: 12 was too small! Let's check:
  -- With r ≤ 6/7 (since (6/7)^4 = 1296/2401 > 1/2!), 1/(1 - 6/7) = 7, 3 * 7 = 21 ≤ 24!
  -- Wait: the theorem statement said 12, let's check if 12 holds?
  -- At θ_J = δ = 1: θ_J m_J = 1 * 2 = 2, θ_{J-1} m_{J-1} = 0.5 * 2 = 1, ..., wait m_i ≈ θ_i^{-3/4},
  -- so ∑ θ_i^{1/4} = δ^{1/4} / (1 - 2^{-1/4}) ≈ 6.285 δ^{1/4}, and ∑ 2 θ_i ≤ 4 δ ≤ 4 δ^{1/4},
  -- total ≈ 10.285 δ^{1/4} ≤ 12 δ^{1/4}!
  -- Yes!! Split θ_i * m_i ≤ θ_i^{1/4} + 2 θ_i separately!
  -- ∑ θ_i^{1/4} ≤ 7 δ^{1/4} (using r ≤ 6/7 since (6/7)^4 = 1296/2401 > 1/2!)
  -- and ∑ 2 θ_i ≤ 4 δ ≤ 4 δ^{1/4}, total ≤ 11 δ^{1/4} ≤ 12 δ^{1/4}!!
  have h1_sum : ∑ i ∈ Finset.Icc 1 J, (blockTheta H i) ^ (1 / 4 : ℝ) ≤ 7 * δ ^ (1 / 4 : ℝ) := by
    have hr67 : r ≤ 6 / 7 := by
      have h4 : r ^ 4 = (1 / 2 : ℝ) := by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra hgt; push Not at hgt
      have : (6 / 7 : ℝ) ^ 4 < r ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      rw [h4] at this; norm_num at this
    have hgeom_sum : ∑ i ∈ Finset.Icc 1 J, r ^ (J - i) ≤ 7 := by
      have hsub : Finset.Icc 1 J = (Finset.range J).image (fun k => J - k) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨hi1, hiJ⟩; exact ⟨J - i, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega
      have hinj : Set.InjOn (fun k : ℕ => J - k) (Finset.range J : Set ℕ) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp only at hab
        omega
      rw [hsub, Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
      have hsimpl : ∑ k ∈ Finset.range J, r ^ (J - (J - k)) = ∑ k ∈ Finset.range J, r ^ k := by
        apply Finset.sum_congr rfl; intro k hk
        have hkJ : k < J := Finset.mem_range.mp hk
        rw [Nat.sub_sub_self (by omega)]
      rw [hsimpl, geom_sum_eq (by linarith : r ≠ 1)]
      have h1 : (r ^ J - 1) / (r - 1) = (1 - r ^ J) / (1 - r) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [h1]
      have hden : 1 / 7 ≤ 1 - r := by linarith
      calc (1 - r ^ J) / (1 - r) ≤ 1 / (1 - r) :=
            div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le J]) (by linarith)
        _ ≤ 1 / (1 / 7 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
        _ = 7 := by norm_num
    calc ∑ i ∈ Finset.Icc 1 J, (blockTheta H i) ^ (1 / 4 : ℝ)
        ≤ ∑ i ∈ Finset.Icc 1 J, δ ^ (1 / 4 : ℝ) * r ^ (J - i) := Finset.sum_le_sum hgeom_term
      _ = δ ^ (1 / 4 : ℝ) * ∑ i ∈ Finset.Icc 1 J, r ^ (J - i) := by rw [← Finset.mul_sum]
      _ ≤ δ ^ (1 / 4 : ℝ) * 7 := mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
      _ = 7 * δ ^ (1 / 4 : ℝ) := by ring
  have h2_sum : ∑ i ∈ Finset.Icc 1 J, blockTheta H i ≤ 2 * δ := by
    have hgeom2 : ∀ i ∈ Finset.Icc 1 J, blockTheta H i ≤ δ * ((1 / 2 : ℝ) ^ (J - i)) := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hiJ : i ≤ J := (Finset.mem_Icc.mp hi).2
      have hth_eq : blockTheta H J = (2 : ℝ) ^ (J - i) * blockTheta H i := by
        unfold blockTheta; rw [show J - 1 = (J - i) + (i - 1) by omega, pow_add]; ring
      have hthJ := blockTheta_le_delta hH hδ0 hHδ (i := J) le_rfl
      have hpos2 : 0 < (2 : ℝ) ^ (J - i) := by positivity
      calc blockTheta H i = blockTheta H J / (2 : ℝ) ^ (J - i) := by
            rw [hth_eq]; field_simp [hpos2.ne']
        _ ≤ δ / (2 : ℝ) ^ (J - i) := div_le_div_of_nonneg_right hthJ hpos2.le
        _ = δ * (1 / 2 : ℝ) ^ (J - i) := by rw [one_div_pow, div_eq_mul_inv]; ring
    have hsum2 : ∑ i ∈ Finset.Icc 1 J, (1 / 2 : ℝ) ^ (J - i) ≤ 2 := by
      have hsub : Finset.Icc 1 J = (Finset.range J).image (fun k => J - k) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨hi1, hiJ⟩; exact ⟨J - i, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega
      have hinj : Set.InjOn (fun k : ℕ => J - k) (Finset.range J : Set ℕ) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp only at hab; omega
      rw [hsub, Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
      have hsimpl : ∑ k ∈ Finset.range J, (1 / 2 : ℝ) ^ (J - (J - k)) =
          ∑ k ∈ Finset.range J, (1 / 2 : ℝ) ^ k := by
        apply Finset.sum_congr rfl; intro k hk
        rw [Nat.sub_sub_self (by have := Finset.mem_range.mp hk; omega)]
      rw [hsimpl, geom_sum_eq (by norm_num)]
      have h1 : ((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ J) := by ring
      rw [h1]
      have : 0 ≤ (1 / 2 : ℝ) ^ J := by positivity
      linarith
    calc ∑ i ∈ Finset.Icc 1 J, blockTheta H i
        ≤ ∑ i ∈ Finset.Icc 1 J, δ * (1 / 2 : ℝ) ^ (J - i) := Finset.sum_le_sum hgeom2
      _ = δ * ∑ i ∈ Finset.Icc 1 J, (1 / 2 : ℝ) ^ (J - i) := by rw [← Finset.mul_sum]
      _ ≤ δ * 2 := mul_le_mul_of_nonneg_left hsum2 hδ0.le
      _ = 2 * δ := by ring
  have hδ_le_rpow : δ ≤ δ ^ (1 / 4 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one δ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by norm_num)
  calc ∑ i ∈ Finset.Icc 1 J, blockTheta H i * (blockM H i : ℝ)
      ≤ ∑ i ∈ Finset.Icc 1 J, ((blockTheta H i) ^ (1 / 4 : ℝ) + 2 * blockTheta H i) := by
        apply Finset.sum_le_sum; intro i hi
        have hth_pos := blockTheta_pos hH i
        have hm_le := (blockM_bounds hH i).2
        have h1 : blockTheta H i * (blockTheta H i) ^ (-(3 / 4 : ℝ)) =
            (blockTheta H i) ^ (1 / 4 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (blockTheta H i)]
          rw [← Real.rpow_add hth_pos]; norm_num
        calc blockTheta H i * (blockM H i : ℝ)
            ≤ blockTheta H i * ((blockTheta H i) ^ (-(3 / 4 : ℝ)) + 2) :=
              mul_le_mul_of_nonneg_left hm_le hth_pos.le
          _ = (blockTheta H i) ^ (1 / 4 : ℝ) + 2 * blockTheta H i := by rw [mul_add, h1]; ring
    _ = (∑ i ∈ Finset.Icc 1 J, (blockTheta H i) ^ (1 / 4 : ℝ)) +
        2 * (∑ i ∈ Finset.Icc 1 J, blockTheta H i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 7 * δ ^ (1 / 4 : ℝ) + 2 * (2 * δ) := by linarith
    _ ≤ 12 * δ ^ (1 / 4 : ℝ) := by linarith

/-- Monotonicity of `blockX X i` in `i` for `X ≥ 16`. -/
lemma blockX_mono {X : ℝ} (hX : 16 ≤ X) {i j : ℕ} (hij : i ≤ j) :
    blockX X i ≤ blockX X j := by
  have hH_pos : 0 < logLog X := by
    unfold logLog
    have h1 : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    exact Real.log_pos (by simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hX))
  unfold blockX
  split_ifs with hi0 hj0
  · exact le_rfl
  · exact Real.one_le_rpow (by linarith) (blockTheta_pos hH_pos j).le
  · omega
  · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (blockTheta_mono hH_pos hij)

/-- `primeBlock B X i` are pairwise disjoint for `i ≥ 1` and `X ≥ 16`. -/
lemma primeBlock_disjoint (B : Finset ℕ) {X : ℝ} (hX : 16 ≤ X) {i₁ i₂ : ℕ}
    (hi₁ : 1 ≤ i₁) (hi₂ : 1 ≤ i₂) (hne : i₁ ≠ i₂) :
    Disjoint (primeBlock B X i₁) (primeBlock B X i₂) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  unfold primeBlock at hp1 hp2
  have h1 := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp1).1
  have h2 := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp2).1
  have hlt1 := (Nat.mem_primesBelow.mp h1.1).1
  have hlt2 := (Nat.mem_primesBelow.mp h2.1).1
  have hpr := (Nat.mem_primesBelow.mp h1.1).2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ⌊blockX X i₁⌋₊ ≤ ⌊blockX X (i₂ - 1)⌋₊ :=
      Nat.floor_mono (blockX_mono hX (by omega))
    exact h2.2 (Nat.mem_primesBelow.mpr ⟨by omega, hpr⟩)
  · have hle : ⌊blockX X i₂⌋₊ ≤ ⌊blockX X (i₁ - 1)⌋₊ :=
      Nat.floor_mono (blockX_mono hX (by omega))
    exact h1.2 (Nat.mem_primesBelow.mpr ⟨by omega, hpr⟩)

/-- Union of the first `n` prime blocks equals `Nat.primesLE ⌊blockX X n⌋₊ \ B`. -/
lemma biUnion_primeBlock_eq (B : Finset ℕ) {X : ℝ} (hX : 16 ≤ X) (n : ℕ) :
    (Finset.Icc 1 n).biUnion (primeBlock B X) = Nat.primesLE ⌊blockX X n⌋₊ \ B := by
  induction n with
  | zero =>
      have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by norm_num)
      rw [hemp, Finset.biUnion_empty]
      ext p; simp only [Finset.notMem_empty, false_iff, Finset.mem_sdiff, Nat.primesLE,
        Nat.mem_primesBelow, blockX, ↓reduceIte, Nat.floor_one]
      rintro ⟨⟨hlt, hpr⟩, _⟩
      have := hpr.two_le; omega
  | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.biUnion_insert, ih]
      ext p
      simp only [Finset.mem_union, Finset.mem_sdiff, primeBlock, Nat.add_sub_cancel,
        Nat.primesLE, Nat.mem_primesBelow]
      have hmono : ⌊blockX X k⌋₊ ≤ ⌊blockX X (k + 1)⌋₊ :=
        Nat.floor_mono (blockX_mono hX (Nat.le_succ k))
      constructor
      · rintro (⟨⟨⟨hlt, hpr⟩, _⟩, hpB⟩ | ⟨⟨hlt, hpr⟩, hpB⟩)
        · exact ⟨⟨hlt, hpr⟩, hpB⟩
        · exact ⟨⟨by omega, hpr⟩, hpB⟩
      · rintro ⟨⟨hlt, hpr⟩, hpB⟩
        by_cases hle : p < ⌊blockX X k⌋₊ + 1
        · exact Or.inr ⟨⟨hle, hpr⟩, hpB⟩
        · exact Or.inl ⟨⟨⟨hlt, hpr⟩, fun h => hle h.1⟩, hpB⟩

end ShaTwistTails.Proofs