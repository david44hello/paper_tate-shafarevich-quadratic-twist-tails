/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.Arithmetic
public import ShaTwistTails.Proofs.CharPolyAlg
public import ShaTwistTails.Proofs.Prop31
public import ShaTwistTails.Proofs.TaylorBlock

/-!
# Single-prime local law asymptotics and exponential MGF bounds (Section 4)

Proves:
1. Uniform single-prime `probR` asymptotics (zero-probability approximation for `probR`, sum-probability approximation for `probR`,
   difference-probability approximation for `probR`);
2. Smoothing error `0 ≤ 1 - wSmooth x n ≤ 2 log n / log x`;
3. Single-prime real exponential MGF expansion `expFactorSingle_approx` and general bounded-exponent
   envelope bounded-exponent envelope for `expFactorSingle`;
4. Block and prefix exponential normalizer bounds:
   - Unweighted exponential moments `E_r[exp(A(|P_i| + D_i))]` (`O_A(1)` for `i > 1`, `exp(O_A(H))`
     for `i = 1`);
   - Prefix normalizer product `∏_{i ≤ n} Z_i^{exp} ≍ exp(H_n Ψ_λ(u))`;
5. Tilted single-prime probability law `tiltProb E lam x_j u r p` with exact moments and
   characteristic-function decay `‖E_{r,u}[exp(i τ S_p)]‖ ≤ exp(-τ² a_p² w(p)² / (2 p) + O_T(p^{-3/2}))`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace ShaTwistTails.Proofs

/-! ## 1. Single-prime summands `pTerm`, `dTerm`, `sTerm` -/

noncomputable def pTerm (E : ShortEllipticCurve) (x_j : ℝ) (p : ℕ) (x : ℤ) : ℝ :=
  E.ap p * (x : ℝ) / Real.sqrt (p : ℝ) * wSmooth x_j p +
    ((E.ap p) ^ 2 - 2) * (x : ℝ) ^ 2 / (2 * (p : ℝ)) * wSmooth x_j (p ^ 2)

noncomputable def dTerm (E : ShortEllipticCurve) (p : ℕ) (x : ℤ) : ℝ :=
  Real.log (E.cp p : ℝ) * (1 - (x : ℝ) ^ 2)

noncomputable def sTerm (E : ShortEllipticCurve) (lam x_j : ℝ) (p : ℕ) (x : ℤ) : ℝ :=
  pTerm E x_j p x - lam * dTerm E p x

lemma pTerm_zero (E : ShortEllipticCurve) (x_j : ℝ) (p : ℕ) : pTerm E x_j p 0 = 0 := by
  simp [pTerm]

lemma dTerm_zero (E : ShortEllipticCurve) (p : ℕ) :
    dTerm E p 0 = Real.log (E.cp p : ℝ) := by
  simp [dTerm]

lemma dTerm_pm (E : ShortEllipticCurve) (p : ℕ) {x : ℤ} (hx : x = 1 ∨ x = -1) :
    dTerm E p x = 0 := by
  rcases hx with rfl | rfl <;> simp [dTerm]

lemma dTerm_nonneg (E : ShortEllipticCurve) {p : ℕ}
    (hcp : E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4) {x : ℤ} (hx : x = 0 ∨ x = 1 ∨ x = -1) :
    0 ≤ dTerm E p x := by
  have hlog_nn : 0 ≤ Real.log (E.cp p : ℝ) := by
    apply Real.log_nonneg
    rcases hcp with h | h | h <;> rw [h] <;> norm_num
  rcases hx with rfl | rfl | rfl
  · rw [dTerm_zero]; exact hlog_nn
  · rw [dTerm_pm E p (Or.inl rfl)]
  · rw [dTerm_pm E p (Or.inr rfl)]

lemma abs_pTerm_le (E : ShortEllipticCurve) {x_j : ℝ} (hxj : 2 ≤ x_j)
    {p : ℕ} (hp : 3 ≤ p) (hap : |E.ap p| ≤ 2) {x : ℤ} (hx : x = 0 ∨ x = 1 ∨ x = -1) :
    |pTerm E x_j p x| ≤ 3 / Real.sqrt (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hsqp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqp_ge1 : 1 ≤ Real.sqrt (p : ℝ) := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    simpa using Real.sqrt_le_sqrt this
  have hw1_nn : 0 ≤ wSmooth x_j p := wSmooth_nonneg x_j p
  have hw1_le : wSmooth x_j p ≤ 1 := wSmooth_le_one (by linarith) (by omega)
  have hw2_nn : 0 ≤ wSmooth x_j (p ^ 2) := wSmooth_nonneg x_j (p ^ 2)
  have hw2_le : wSmooth x_j (p ^ 2) ≤ 1 := wSmooth_le_one (by linarith) (by nlinarith)
  have hapsq : |(E.ap p) ^ 2 - 2| ≤ 2 := by
    have h1 : (E.ap p) ^ 2 ≤ 4 := by
      have := sq_le_sq.mpr (show |E.ap p| ≤ |(2 : ℝ)| by simpa using hap); linarith
    rw [abs_le]; constructor <;> linarith [sq_nonneg (E.ap p)]
  have hx1 : |(x : ℝ)| ≤ 1 := by rcases hx with rfl | rfl | rfl <;> norm_num
  have hx2 : |(x : ℝ) ^ 2| ≤ 1 := by rcases hx with rfl | rfl | rfl <;> norm_num
  unfold pTerm
  calc |E.ap p * (x : ℝ) / Real.sqrt (p : ℝ) * wSmooth x_j p +
          ((E.ap p) ^ 2 - 2) * (x : ℝ) ^ 2 / (2 * (p : ℝ)) * wSmooth x_j (p ^ 2)|
      ≤ |E.ap p * (x : ℝ) / Real.sqrt (p : ℝ) * wSmooth x_j p| +
        |((E.ap p) ^ 2 - 2) * (x : ℝ) ^ 2 / (2 * (p : ℝ)) * wSmooth x_j (p ^ 2)| := abs_add_le _ _
    _ ≤ 2 / Real.sqrt (p : ℝ) + 1 / (p : ℝ) := by
        have hA : |E.ap p * (x : ℝ) / Real.sqrt (p : ℝ) * wSmooth x_j p| ≤ 2 / Real.sqrt (p : ℝ) := by
          rw [abs_mul, abs_div, abs_mul, abs_of_pos hsqp_pos, abs_of_nonneg hw1_nn]
          calc |E.ap p| * |(x : ℝ)| / Real.sqrt (p : ℝ) * wSmooth x_j p
              ≤ 2 * 1 / Real.sqrt (p : ℝ) * 1 := by
                apply mul_le_mul _ hw1_le hw1_nn (by positivity)
                apply div_le_div_of_nonneg_right _ hsqp_pos.le
                exact mul_le_mul hap hx1 (abs_nonneg _) (by norm_num)
            _ = 2 / Real.sqrt (p : ℝ) := by ring
        have hB : |((E.ap p) ^ 2 - 2) * (x : ℝ) ^ 2 / (2 * (p : ℝ)) * wSmooth x_j (p ^ 2)| ≤
            1 / (p : ℝ) := by
          rw [abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * (p : ℝ)),
            abs_of_nonneg hw2_nn]
          calc |(E.ap p) ^ 2 - 2| * |(x : ℝ) ^ 2| / (2 * (p : ℝ)) * wSmooth x_j (p ^ 2)
              ≤ 2 * 1 / (2 * (p : ℝ)) * 1 := by
                apply mul_le_mul _ hw2_le hw2_nn (by positivity)
                apply div_le_div_of_nonneg_right _ (by positivity)
                exact mul_le_mul hapsq hx2 (abs_nonneg _) (by norm_num)
            _ = 1 / (p : ℝ) := by field_simp [hp_pos.ne']
        linarith
    _ ≤ 3 / Real.sqrt (p : ℝ) := by
        have hinv : 1 / (p : ℝ) ≤ 1 / Real.sqrt (p : ℝ) := by
          apply one_div_le_one_div_of_le hsqp_pos
          have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
          nlinarith
        have h3 : 2 / Real.sqrt (p : ℝ) + 1 / Real.sqrt (p : ℝ) = 3 / Real.sqrt (p : ℝ) := by ring
        linarith

/-! ## 2. Smoothing replacement bound `1 - wSmooth x n ≤ 2 log n / log x` -/

lemma one_sub_wSmooth_le {x : ℝ} (hx : 2 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ 1 - wSmooth x n ∧ 1 - wSmooth x n ≤ 2 * Real.log (n : ℝ) / Real.log x := by
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  refine ⟨by linarith [wSmooth_le_one (x := x) (by linarith) hn], ?_⟩
  let t : ℝ := Real.log (n : ℝ) / Real.log x
  have ht_nn : 0 ≤ t := div_nonneg hlogn_nn hlogx_pos.le
  have h2t_eq : 2 * t = 2 * Real.log (n : ℝ) / Real.log x := by dsimp only [t]; ring
  by_cases ht1 : t ≤ 1
  · have hw_eq : wSmooth x n = Real.exp (-t) * (1 - t) := by
      unfold wSmooth
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      rw [Real.rpow_def_of_pos hn_pos, max_eq_right (by linarith : 0 ≤ 1 - t)]
      congr 2; dsimp only [t]; ring
    have hexp_ge : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have hmul : (1 - t) ^ 2 ≤ Real.exp (-t) * (1 - t) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hexp_ge (by linarith)
    rw [hw_eq]
    have hsq : 1 - 2 * t ≤ (1 - t) ^ 2 := by nlinarith [sq_nonneg t]
    linarith
  · push Not at ht1
    have hw_nn : 0 ≤ wSmooth x n := wSmooth_nonneg x n
    linarith

lemma one_sub_wSmooth_sq_le {x : ℝ} (hx : 2 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ 1 - (wSmooth x n) ^ 2 ∧ 1 - (wSmooth x n) ^ 2 ≤ 4 * Real.log (n : ℝ) / Real.log x := by
  obtain ⟨h0, h1⟩ := one_sub_wSmooth_le hx hn
  have hwnn : 0 ≤ wSmooth x n := wSmooth_nonneg x n
  have hwle : wSmooth x n ≤ 1 := wSmooth_le_one (x := x) (by linarith) hn
  have hfac : 1 - (wSmooth x n) ^ 2 = (1 - wSmooth x n) * (1 + wSmooth x n) := by ring
  rw [hfac]
  refine ⟨mul_nonneg h0 (by linarith), ?_⟩
  have h2 : (1 - wSmooth x n) * (1 + wSmooth x n) ≤ (2 * Real.log (n : ℝ) / Real.log x) * 2 :=
    mul_le_mul h1 (by linarith) (by linarith)
      (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn)))
        (Real.log_pos (by linarith)).le)
  have h4 : (2 * Real.log (n : ℝ) / Real.log x) * 2 = 4 * Real.log (n : ℝ) / Real.log x := by ring
  linarith

/-! ## 3. Single-prime probability asymptotics for `probR` -/

/-- Uniform asymptotics for `probR E r p` at `p ≥ 40` and `|a_p| ≤ 2`:
- `|probR E r p 0 - 1 / p| ≤ 40 / p²`;
- `|probR E r p 1 + probR E r p (-1) - (1 - 1 / p)| ≤ 40 / p²`;
- `|probR E r p 1 - probR E r p (-1) - r a_p / √p| ≤ 100 / p^{3/2}`. -/
lemma probR_asymptotics (E : ShortEllipticCurve) (r : Fin 2) {p : ℕ}
    (hp : 40 ≤ p) (hap : |E.ap p| ≤ 2) :
    |probR E r p 0 - 1 / (p : ℝ)| ≤ 40 / (p : ℝ) ^ 2 ∧
    |probR E r p 1 + probR E r p (-1) - (1 - 1 / (p : ℝ))| ≤ 40 / (p : ℝ) ^ 2 ∧
    |probR E r p 1 - probR E r p (-1) - (r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ)| ≤
      100 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
  have hpR : (40 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  have hsqp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqp_ge6 : 6 ≤ Real.sqrt (p : ℝ) := by
    have : Real.sqrt 36 ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have h36 : Real.sqrt 36 = 6 := by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hsum1 := probR_sum_one E r (by omega : 3 ≤ p) hap
  have hsum1' : probR E r p 0 + probR E r p 1 + probR E r p (-1) = 1 := by
    have hv0 : val3 0 = 0 := rfl
    have hv1 : val3 1 = 1 := rfl
    have hv2 : val3 2 = -1 := rfl
    rw [Fin.sum_univ_three, hv0, hv1, hv2] at hsum1
    exact hsum1
  rcases (show r = 0 ∨ r = 1 by fin_cases r <;> simp) with rfl | rfl
  · -- r = 0
    simp only [probR, ↓reduceIte, Fin.val_zero, Nat.cast_zero, zero_mul, zero_div, sub_zero] at hsum1' ⊢
    have h0 : |prob0 p 0 - 1 / (p : ℝ)| ≤ 40 / (p : ℝ) ^ 2 := by
      unfold prob0; simp only [↓reduceIte]
      have hdiff : 1 / ((p : ℝ) + 1) - 1 / (p : ℝ) = -(1 / ((p : ℝ) * ((p : ℝ) + 1))) := by
        field_simp [hp_pos.ne', hp1_pos.ne']; ring
      rw [hdiff, abs_neg, abs_of_pos (by positivity)]
      calc 1 / ((p : ℝ) * ((p : ℝ) + 1)) ≤ 1 / (p : ℝ) ^ 2 :=
            one_div_le_one_div_of_le (sq_pos_of_pos hp_pos) (by nlinarith)
        _ ≤ 40 / (p : ℝ) ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    have hpm : prob0 p 1 - prob0 p (-1) = 0 := by simp [prob0]
    refine ⟨h0, ?_, ?_⟩
    · have heq : prob0 p 1 + prob0 p (-1) - (1 - 1 / (p : ℝ)) = -(prob0 p 0 - 1 / (p : ℝ)) := by
        linarith
      rw [heq, abs_neg]; exact h0
    · rw [hpm, abs_zero]; positivity
  · -- r = 1
    simp only [probR, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, Fin.val_one, Nat.cast_one,
      one_mul] at hsum1' ⊢
    have hap_sq : (E.ap p) ^ 2 ≤ 4 := by
      have := sq_le_sq.mpr (show |E.ap p| ≤ |(2 : ℝ)| by simpa using hap); linarith
    set a := 1 + 1 / (p : ℝ)
    set b := E.ap p / Real.sqrt (p : ℝ)
    let D : ℝ := a ^ 2 - (E.ap p) ^ 2 / (p : ℝ)
    have hD_ge : 1 / 2 ≤ D := by
      dsimp only [D]
      have h1 : (E.ap p) ^ 2 / (p : ℝ) ≤ 4 / 40 := by
        calc (E.ap p) ^ 2 / (p : ℝ) ≤ 4 / (p : ℝ) := div_le_div_of_nonneg_right hap_sq hp_pos.le
          _ ≤ 4 / 40 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpR
      have h2 : 1 ≤ a ^ 2 := by
        dsimp only [a]; nlinarith [show 0 < 1 / (p : ℝ) by positivity]
      linarith
    have hD_pos : 0 < D := by linarith
    have hb_abs : |b| ≤ 2 / 6 := by
      dsimp only [b]; rw [abs_div, abs_of_pos hsqp_pos]
      calc |E.ap p| / Real.sqrt (p : ℝ) ≤ 2 / Real.sqrt (p : ℝ) :=
            div_le_div_of_nonneg_right hap hsqp_pos.le
        _ ≤ 2 / 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqp_ge6
    have hd1_pos : 0 < a - b := by dsimp only [a]; linarith [(abs_le.mp hb_abs).2, show 0 < 1 / (p : ℝ) by positivity]
    have hd2_pos : 0 < a + b := by dsimp only [a]; linarith [(abs_le.mp hb_abs).1, show 0 < 1 / (p : ℝ) by positivity]
    have hprod_D : (a - b) * (a + b) = D := by
      dsimp only [D, b]
      have hsq : (E.ap p / Real.sqrt (p : ℝ)) ^ 2 = (E.ap p) ^ 2 / (p : ℝ) := by
        rw [div_pow, Real.sq_sqrt hp_pos.le]
      linear_combination -hsq
    -- Exact formulas for (tiltF 1 + tiltF (-1))/2 and (tiltF 1 - tiltF (-1))/2
    have hF0 : tiltF E p 0 = 1 := by simp [tiltF]
    have hF1 : tiltF E p 1 = (a - b)⁻¹ := by
      unfold tiltF; simp only [Int.cast_one, mul_one, one_pow]; congr 1; dsimp only [a, b]; ring
    have hFm1 : tiltF E p (-1) = (a + b)⁻¹ := by
      unfold tiltF; simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_sq, one_pow]
      congr 1; dsimp only [a, b]; ring
    have hFsum : (tiltF E p 1 + tiltF E p (-1)) / 2 = a / D := by
      rw [hF1, hFm1, ← hprod_D]
      field_simp [hd1_pos.ne', hd2_pos.ne']; ring
    have hFdiff : (tiltF E p 1 - tiltF E p (-1)) / 2 = b / D := by
      rw [hF1, hFm1, ← hprod_D]
      field_simp [hd1_pos.ne', hd2_pos.ne']; ring
    have hD_sub1 : |D - 1| ≤ 7 / (p : ℝ) := by
      have heq : D - 1 = (2 - (E.ap p) ^ 2) / (p : ℝ) + 1 / (p : ℝ) ^ 2 := by
        dsimp only [D, a]; ring
      rw [heq]
      have h1 : |(2 - (E.ap p) ^ 2) / (p : ℝ)| ≤ 2 / (p : ℝ) := by
        rw [abs_div, abs_of_pos hp_pos]
        apply div_le_div_of_nonneg_right _ hp_pos.le
        rw [abs_le]; constructor <;> linarith [sq_nonneg (E.ap p)]
      have h2 : |1 / (p : ℝ) ^ 2| ≤ 1 / (p : ℝ) := by
        rw [abs_of_pos (by positivity)]
        exact one_div_le_one_div_of_le hp_pos (by nlinarith)
      have hsum_le : 2 / (p : ℝ) + 1 / (p : ℝ) ≤ 7 / (p : ℝ) := by
        have : 2 / (p : ℝ) + 1 / (p : ℝ) = 3 / (p : ℝ) := by ring
        rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hp_pos.le
      calc |(2 - (E.ap p) ^ 2) / (p : ℝ) + 1 / (p : ℝ) ^ 2|
          ≤ |(2 - (E.ap p) ^ 2) / (p : ℝ)| + |1 / (p : ℝ) ^ 2| := abs_add_le _ _
        _ ≤ 2 / (p : ℝ) + 1 / (p : ℝ) := by linarith
        _ ≤ 7 / (p : ℝ) := hsum_le
    have hnorm1_eq : norm1 E p = 1 / ((p : ℝ) + 1) + ((p : ℝ) / ((p : ℝ) + 1)) * (a / D) := by
      unfold norm1
      rw [hF0]
      have hp0 : prob0 p 0 = 1 / ((p : ℝ) + 1) := by simp [prob0]
      have hp1 : prob0 p 1 = (p : ℝ) / (2 * ((p : ℝ) + 1)) := by simp [prob0]
      have hpm1 : prob0 p (-1) = (p : ℝ) / (2 * ((p : ℝ) + 1)) := by simp [prob0]
      rw [hp0, hp1, hpm1]
      have hlin : (p : ℝ) / (2 * ((p : ℝ) + 1)) * tiltF E p 1 +
          (p : ℝ) / (2 * ((p : ℝ) + 1)) * tiltF E p (-1) =
          ((p : ℝ) / ((p : ℝ) + 1)) * ((tiltF E p 1 + tiltF E p (-1)) / 2) := by
        field_simp [hp1_pos.ne']
      rw [mul_one, add_assoc, hlin, hFsum]
    have hmagic : ((p : ℝ) / ((p : ℝ) + 1)) * a = 1 := by
      dsimp only [a]; field_simp [hp_pos.ne', hp1_pos.ne']
    have hnorm_clean : norm1 E p = 1 / ((p : ℝ) + 1) + 1 / D := by
      rw [hnorm1_eq, ← mul_div_assoc, hmagic]
    have hnorm1_sub1 : |norm1 E p - 1| ≤ 16 / (p : ℝ) := by
      have hdiff_clean : norm1 E p - 1 = 1 / ((p : ℝ) + 1) + (1 - D) / D := by
        rw [hnorm_clean]; field_simp [hD_pos.ne']; ring
      rw [hdiff_clean]
      have h1 : |1 / ((p : ℝ) + 1)| ≤ 1 / (p : ℝ) := by
        rw [abs_of_pos (by positivity)]
        exact one_div_le_one_div_of_le hp_pos (by linarith)
      have h2 : |(1 - D) / D| ≤ 14 / (p : ℝ) := by
        rw [abs_div, abs_sub_comm, abs_of_pos hD_pos]
        calc |D - 1| / D ≤ (7 / (p : ℝ)) / (1 / 2) :=
              div_le_div₀ (by positivity) hD_sub1 (by norm_num) hD_ge
          _ = 14 / (p : ℝ) := by ring
      have h15 : 1 / (p : ℝ) + 14 / (p : ℝ) ≤ 16 / (p : ℝ) := by
        have : 1 / (p : ℝ) + 14 / (p : ℝ) = 15 / (p : ℝ) := by ring
        rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hp_pos.le
      calc |1 / ((p : ℝ) + 1) + (1 - D) / D| ≤ |1 / ((p : ℝ) + 1)| + |(1 - D) / D| := abs_add_le _ _
        _ ≤ 1 / (p : ℝ) + 14 / (p : ℝ) := by linarith
        _ ≤ 16 / (p : ℝ) := h15
    have hnorm1_ge : 1 / 2 ≤ norm1 E p := by
      have h16 : 16 / (p : ℝ) ≤ 16 / 40 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpR
      linarith [(abs_le.mp hnorm1_sub1).1]
    have hnorm1_pos : 0 < norm1 E p := by linarith
    -- 1. |prob1 E p 0 - 1 / p| ≤ 40 / p²
    have h0 : |prob1 E p 0 - 1 / (p : ℝ)| ≤ 40 / (p : ℝ) ^ 2 := by
      unfold prob1
      rw [hF0, mul_one]
      have hp0 : prob0 p 0 = 1 / ((p : ℝ) + 1) := by simp [prob0]
      rw [hp0]
      have hdiff : (1 / ((p : ℝ) + 1)) / norm1 E p - 1 / (p : ℝ) =
          (1 - norm1 E p) / (((p : ℝ) + 1) * norm1 E p) - 1 / ((p : ℝ) * ((p : ℝ) + 1)) := by
        field_simp [hp_pos.ne', hp1_pos.ne', hnorm1_pos.ne']; ring
      rw [hdiff]
      have hA : |(1 - norm1 E p) / (((p : ℝ) + 1) * norm1 E p)| ≤ 32 / (p : ℝ) ^ 2 := by
        rw [abs_div, abs_sub_comm, abs_of_pos (mul_pos hp1_pos hnorm1_pos)]
        calc |norm1 E p - 1| / (((p : ℝ) + 1) * norm1 E p)
            ≤ (16 / (p : ℝ)) / ((p : ℝ) * (1 / 2)) :=
              div_le_div₀ (by positivity) hnorm1_sub1 (by positivity) (by nlinarith)
          _ = 32 / (p : ℝ) ^ 2 := by field_simp [hp_pos.ne']; ring
      have hB : |1 / ((p : ℝ) * ((p : ℝ) + 1))| ≤ 1 / (p : ℝ) ^ 2 := by
        rw [abs_of_pos (by positivity)]
        exact one_div_le_one_div_of_le (sq_pos_of_pos hp_pos) (by nlinarith)
      have h33 : 32 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 2 ≤ 40 / (p : ℝ) ^ 2 := by
        have : 32 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 2 = 33 / (p : ℝ) ^ 2 := by ring
        rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
      calc |(1 - norm1 E p) / (((p : ℝ) + 1) * norm1 E p) - 1 / ((p : ℝ) * ((p : ℝ) + 1))|
          ≤ |(1 - norm1 E p) / (((p : ℝ) + 1) * norm1 E p)| + |1 / ((p : ℝ) * ((p : ℝ) + 1))| :=
            abs_sub _ _
        _ ≤ 32 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 2 := by linarith
        _ ≤ 40 / (p : ℝ) ^ 2 := h33
    -- 2. prob1 1 + prob1 (-1) - (1 - 1/p) = -(prob1 0 - 1/p)
    have hsum_pm : |prob1 E p 1 + prob1 E p (-1) - (1 - 1 / (p : ℝ))| ≤ 40 / (p : ℝ) ^ 2 := by
      have heq : prob1 E p 1 + prob1 E p (-1) - (1 - 1 / (p : ℝ)) = -(prob1 E p 0 - 1 / (p : ℝ)) := by
        linarith
      rw [heq, abs_neg]; exact h0
    -- 3. |prob1 1 - prob1 (-1) - a_p / √p| ≤ 100 / (p √p)
    have hdiff_pm : |prob1 E p 1 - prob1 E p (-1) - E.ap p / Real.sqrt (p : ℝ)| ≤
        100 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      have hformula : prob1 E p 1 - prob1 E p (-1) =
          ((p : ℝ) / ((p : ℝ) + 1)) * (b / (D * norm1 E p)) := by
        unfold prob1
        have hp1 : prob0 p 1 = (p : ℝ) / (2 * ((p : ℝ) + 1)) := by simp [prob0]
        have hpm1 : prob0 p (-1) = (p : ℝ) / (2 * ((p : ℝ) + 1)) := by simp [prob0]
        rw [hp1, hpm1]
        have hlin : (p : ℝ) / (2 * ((p : ℝ) + 1)) * tiltF E p 1 / norm1 E p -
            (p : ℝ) / (2 * ((p : ℝ) + 1)) * tiltF E p (-1) / norm1 E p =
            ((p : ℝ) / ((p : ℝ) + 1)) * (((tiltF E p 1 - tiltF E p (-1)) / 2) / norm1 E p) := by
          field_simp [hp1_pos.ne', hnorm1_pos.ne']
        rw [hlin, hFdiff]
        field_simp [hp1_pos.ne', hD_pos.ne', hnorm1_pos.ne']
      have hcoef : |((p : ℝ) / ((p : ℝ) + 1)) / (D * norm1 E p) - 1| ≤ 50 / (p : ℝ) := by
        have hDnorm_eq : D * norm1 E p = 1 + D / ((p : ℝ) + 1) := by
          rw [hnorm_clean, mul_add, mul_one_div_cancel hD_pos.ne', mul_one_div, add_comm]
        have hD_le2 : D ≤ 2 := by
          have h1 : 1 / (p : ℝ) ≤ 1 / 40 := one_div_le_one_div_of_le (by norm_num) hpR
          have h2 : 0 ≤ (E.ap p) ^ 2 / (p : ℝ) := by positivity
          have ha_le : a ≤ 41 / 40 := by dsimp only [a]; linarith only [h1]
          have ha_nn : 0 ≤ a := by dsimp only [a]; linarith [hp_pos]
          have ha2 : a ^ 2 ≤ (41 / 40 : ℝ) ^ 2 := by nlinarith only [ha_le, ha_nn]
          dsimp only [D]; linarith only [ha2, h2]
        have hDnorm_ge1 : 1 ≤ D * norm1 E p := by
          rw [hDnorm_eq]; linarith only [div_pos hD_pos hp1_pos]
        have hdiff_exact :
            ((p : ℝ) / ((p : ℝ) + 1)) / (D * norm1 E p) - 1 =
              -(1 + D) / (((p : ℝ) + 1) * (D * norm1 E p)) := by
          have hnum : (p : ℝ) - ((p : ℝ) + 1) * (D * norm1 E p) = -(1 + D) := by
            rw [hDnorm_eq, mul_add, mul_one, mul_div_cancel₀ D hp1_pos.ne']; ring
          rw [div_div, div_sub_one (mul_pos hp1_pos (mul_pos hD_pos hnorm1_pos)).ne', hnum]
        rw [hdiff_exact, abs_div, abs_neg, abs_of_pos (by linarith only [hD_pos] : 0 < 1 + D),
          abs_of_pos (mul_pos hp1_pos (mul_pos hD_pos hnorm1_pos))]
        calc (1 + D) / (((p : ℝ) + 1) * (D * norm1 E p))
            ≤ 3 / ((p : ℝ) * 1) := div_le_div₀ (by norm_num) (by linarith only [hD_le2])
              (by linarith only [hp_pos])
              (mul_le_mul (by linarith only [hp_pos]) hDnorm_ge1 (by norm_num) (by linarith only [hp_pos]))
          _ = 3 / (p : ℝ) := by ring
          _ ≤ 50 / (p : ℝ) := div_le_div_of_nonneg_right (by norm_num) hp_pos.le
      have hfac_eq : prob1 E p 1 - prob1 E p (-1) - E.ap p / Real.sqrt (p : ℝ) =
          b * (((p : ℝ) / ((p : ℝ) + 1)) / (D * norm1 E p) - 1) := by
        rw [hformula]; dsimp only [b]; ring
      rw [hfac_eq, abs_mul]
      have hb_le : |b| ≤ 2 / Real.sqrt (p : ℝ) := by
        dsimp only [b]; rw [abs_div, abs_of_pos hsqp_pos]
        exact div_le_div_of_nonneg_right hap hsqp_pos.le
      calc |b| * |((p : ℝ) / ((p : ℝ) + 1)) / (D * norm1 E p) - 1|
          ≤ (2 / Real.sqrt (p : ℝ)) * (50 / (p : ℝ)) :=
            mul_le_mul hb_le hcoef (abs_nonneg _) (by positivity)
        _ = 100 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
    exact ⟨h0, hsum_pm, hdiff_pm⟩

/-! ## 4. Single-prime real exponential MGF bounds -/

/-- General single-prime exponential envelope: for `|α|, |β| ≤ M`, `p ≥ 40`, `|a_p| ≤ 2`,
`c_p ∈ {1, 2, 4}`, `x_j ≥ 2`, there is a constant `C_M` (explicitly `200 * exp(6 M)`) such that
`indepExpSingle E r p (fun x => exp(α * pTerm + β * dTerm)) ≤ exp(C_M / p)`. -/
lemma indepExpSingle_exp_le_exp_div (E : ShortEllipticCurve) (r : Fin 2)
    {x_j M α β : ℝ} (hxj : 2 ≤ x_j) (hM : 0 ≤ M) (hα : |α| ≤ M) (hβ : |β| ≤ M)
    {p : ℕ} (hp : 40 ≤ p) (hap : |E.ap p| ≤ 2)
    (hcp : E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4) :
    indepExpSingle E r p (fun x => Real.exp (α * pTerm E x_j p x + β * dTerm E p x)) ≤
      Real.exp ((500 * Real.exp (6 * M)) / (p : ℝ)) := by
  have hpR : (40 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsqp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqp_ge6 : 6 ≤ Real.sqrt (p : ℝ) := by
    have : Real.sqrt 36 ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have h36 : Real.sqrt 36 = 6 := by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  obtain ⟨hp0, hpm_sum, hpm_diff⟩ := probR_asymptotics E r hp hap
  -- Expand indepExpSingle over {0, 1, -1}
  have hv0 : val3 0 = 0 := rfl
  have hv1 : val3 1 = 1 := rfl
  have hv2 : val3 2 = -1 := rfl
  unfold indepExpSingle
  rw [Fin.sum_univ_three, hv0, hv1, hv2]
  dsimp only
  rw [pTerm_zero, mul_zero, zero_add, dTerm_zero,
    dTerm_pm E p (Or.inl rfl), dTerm_pm E p (Or.inr rfl), mul_zero, add_zero, add_zero]
  -- Bound x = 0 term: probR 0 * exp(β log c_p) ≤ (2 / p) * exp(2 M)
  have hlogcp_le : Real.log (E.cp p : ℝ) ≤ 2 := by
    have hle4 : (E.cp p : ℝ) ≤ 4 := by rcases hcp with h | h | h <;> rw [h] <;> norm_num
    have hcp_pos : (0 : ℝ) < (E.cp p : ℝ) := by rcases hcp with h | h | h <;> rw [h] <;> norm_num
    have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h1; linarith
    have := Real.log_le_log hcp_pos (le_trans hle4 h4_le)
    simpa using this
  have hlogcp_nn : 0 ≤ Real.log (E.cp p : ℝ) := by
    apply Real.log_nonneg; rcases hcp with h | h | h <;> rw [h] <;> norm_num
  have hp0_le : probR E r p 0 ≤ 2 / (p : ℝ) := by
    have h1 := (abs_le.mp hp0).2
    have h2 : 40 / (p : ℝ) ^ 2 ≤ 1 / (p : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hp_pos) hp_pos]; nlinarith
    have hsum : 1 / (p : ℝ) + 1 / (p : ℝ) = 2 / (p : ℝ) := by ring
    linarith
  have hterm0 : probR E r p 0 * Real.exp (β * Real.log (E.cp p : ℝ)) ≤
      2 * Real.exp (2 * M) / (p : ℝ) := by
    have hexp_le : Real.exp (β * Real.log (E.cp p : ℝ)) ≤ Real.exp (2 * M) := by
      apply Real.exp_le_exp.mpr
      calc β * Real.log (E.cp p : ℝ) ≤ |β| * Real.log (E.cp p : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self β) hlogcp_nn
        _ ≤ M * 2 := mul_le_mul hβ hlogcp_le hlogcp_nn hM
        _ = 2 * M := by ring
    calc probR E r p 0 * Real.exp (β * Real.log (E.cp p : ℝ))
        ≤ (2 / (p : ℝ)) * Real.exp (2 * M) :=
          mul_le_mul hp0_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = 2 * Real.exp (2 * M) / (p : ℝ) := by ring
  -- Bound x = ±1 terms via exp(t) ≤ 1 + t + (t^2 / 2) * exp(|t|) (from abs_taylorPoly_sub_exp_le 1)
  have hexp_quad : ∀ t : ℝ, Real.exp t ≤ 1 + t + (t ^ 2 / 2) * Real.exp |t| := by
    intro t
    have h1 := (abs_le.mp (abs_taylorPoly_sub_exp_le 1 t)).1
    have ht1 : taylorPoly 1 t = 1 + t := by
      simp [taylorPoly, Finset.sum_range_succ, Nat.factorial]
    rw [ht1] at h1
    have h2f : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rw [h2f, sq_abs] at h1
    linarith
  have hp1_abs : |pTerm E x_j p 1| ≤ 3 / Real.sqrt (p : ℝ) :=
    abs_pTerm_le E hxj (by omega) hap (Or.inr (Or.inl rfl))
  have hpm1_abs : |pTerm E x_j p (-1)| ≤ 3 / Real.sqrt (p : ℝ) :=
    abs_pTerm_le E hxj (by omega) hap (Or.inr (Or.inr rfl))
  have ht1_abs : |α * pTerm E x_j p 1| ≤ 3 * M / Real.sqrt (p : ℝ) := by
    rw [abs_mul]
    calc |α| * |pTerm E x_j p 1| ≤ M * (3 / Real.sqrt (p : ℝ)) :=
          mul_le_mul hα hp1_abs (abs_nonneg _) hM
      _ = 3 * M / Real.sqrt (p : ℝ) := by ring
  have htm1_abs : |α * pTerm E x_j p (-1)| ≤ 3 * M / Real.sqrt (p : ℝ) := by
    rw [abs_mul]
    calc |α| * |pTerm E x_j p (-1)| ≤ M * (3 / Real.sqrt (p : ℝ)) :=
          mul_le_mul hα hpm1_abs (abs_nonneg _) hM
      _ = 3 * M / Real.sqrt (p : ℝ) := by ring
  have hM_le_exp : M ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
  have hM2_le_exp : M ^ 2 ≤ Real.exp (2 * M) := by
    have : Real.exp (2 * M) = (Real.exp M) ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [this]; exact pow_le_pow_left₀ hM hM_le_exp 2
  have hquad_bd : ∀ t : ℝ, |t| ≤ 3 * M / Real.sqrt (p : ℝ) →
      (t ^ 2 / 2) * Real.exp |t| ≤ 5 * Real.exp (5 * M) / (p : ℝ) := by
    intro t ht
    have ht_le_3M : |t| ≤ 3 * M := by
      calc |t| ≤ 3 * M / Real.sqrt (p : ℝ) := ht
        _ ≤ 3 * M / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        _ = 3 * M := div_one _
    have htsq : t ^ 2 ≤ 9 * M ^ 2 / (p : ℝ) := by
      have h1 : t ^ 2 ≤ (3 * M / Real.sqrt (p : ℝ)) ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
      rw [div_pow, mul_pow, Real.sq_sqrt hp_pos.le] at h1
      linarith
    calc (t ^ 2 / 2) * Real.exp |t|
        ≤ (9 * M ^ 2 / (p : ℝ) / 2) * Real.exp (3 * M) :=
          mul_le_mul (div_le_div_of_nonneg_right htsq (by norm_num))
            (Real.exp_le_exp.mpr ht_le_3M) (Real.exp_pos _).le (by positivity)
      _ ≤ (5 * Real.exp (2 * M) / (p : ℝ)) * Real.exp (3 * M) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have : 9 * M ^ 2 / 2 ≤ 5 * Real.exp (2 * M) := by linarith [hM2_le_exp, Real.exp_pos (2 * M)]
          calc 9 * M ^ 2 / (p : ℝ) / 2 = (9 * M ^ 2 / 2) / (p : ℝ) := by ring
            _ ≤ (5 * Real.exp (2 * M)) / (p : ℝ) := div_le_div_of_nonneg_right this hp_pos.le
      _ = 5 * Real.exp (5 * M) / (p : ℝ) := by
          have : Real.exp (2 * M) * Real.exp (3 * M) = Real.exp (5 * M) := by
            rw [← Real.exp_add]; congr 1; ring
          calc 5 * Real.exp (2 * M) / (p : ℝ) * Real.exp (3 * M)
              = 5 * (Real.exp (2 * M) * Real.exp (3 * M)) / (p : ℝ) := by ring
            _ = 5 * Real.exp (5 * M) / (p : ℝ) := by rw [this]
  have hp1_nn := probR_nonneg E r (by omega : 3 ≤ p) hap 1
  have hpm1_nn := probR_nonneg E r (by omega : 3 ≤ p) hap (-1)
  have hsum_le1 : probR E r p 1 + probR E r p (-1) ≤ 1 := by
    have h0nn := probR_nonneg E r (by omega : 3 ≤ p) hap 0
    have hsum1 := probR_sum_one E r (by omega : 3 ≤ p) hap
    rw [Fin.sum_univ_three, hv0, hv1, hv2] at hsum1
    linarith
  -- Bound the linear term prob1 * pTerm 1 + prob(-1) * pTerm (-1)
  have hlin_bd :
      probR E r p 1 * (α * pTerm E x_j p 1) + probR E r p (-1) * (α * pTerm E x_j p (-1)) ≤
        40 * Real.exp (2 * M) / (p : ℝ) := by
    have hsplit_p : pTerm E x_j p 1 =
        E.ap p / Real.sqrt (p : ℝ) * wSmooth x_j p +
          ((E.ap p) ^ 2 - 2) / (2 * (p : ℝ)) * wSmooth x_j (p ^ 2) := by
      simp [pTerm]
    have hsplit_m : pTerm E x_j p (-1) =
        -(E.ap p / Real.sqrt (p : ℝ) * wSmooth x_j p) +
          ((E.ap p) ^ 2 - 2) / (2 * (p : ℝ)) * wSmooth x_j (p ^ 2) := by
      simp [pTerm]; ring
    have heq :
        probR E r p 1 * (α * pTerm E x_j p 1) + probR E r p (-1) * (α * pTerm E x_j p (-1)) =
          α * ((probR E r p 1 - probR E r p (-1)) * (E.ap p / Real.sqrt (p : ℝ) * wSmooth x_j p) +
               (probR E r p 1 + probR E r p (-1)) *
                 (((E.ap p) ^ 2 - 2) / (2 * (p : ℝ)) * wSmooth x_j (p ^ 2))) := by
      rw [hsplit_p, hsplit_m]; ring
    rw [heq]
    have hr1 : |(r.1 : ℝ)| ≤ 1 := by fin_cases r <;> norm_num
    have hdiff_abs : |probR E r p 1 - probR E r p (-1)| ≤ 19 / Real.sqrt (p : ℝ) := by
      have h1 := hpm_diff
      have h2 : |(r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ)| ≤ 2 / Real.sqrt (p : ℝ) := by
        rw [abs_div, abs_mul, abs_of_pos hsqp_pos]
        apply div_le_div_of_nonneg_right _ hsqp_pos.le
        calc |(r.1 : ℝ)| * |E.ap p| ≤ 1 * 2 := mul_le_mul hr1 hap (abs_nonneg _) (by norm_num)
          _ = 2 := by norm_num
      have h3 : 100 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ 3 / Real.sqrt (p : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos hp_pos hsqp_pos) hsqp_pos]
        nlinarith
      have htri := abs_sub_abs_le_abs_sub (probR E r p 1 - probR E r p (-1))
        ((r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ))
      have hsum : 2 / Real.sqrt (p : ℝ) + 3 / Real.sqrt (p : ℝ) ≤ 19 / Real.sqrt (p : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hsqp_pos.le
      linarith
    have hA : |(probR E r p 1 - probR E r p (-1)) * (E.ap p / Real.sqrt (p : ℝ) * wSmooth x_j p)| ≤
        38 / (p : ℝ) := by
      have hw_nn := wSmooth_nonneg x_j p
      have hw_le := wSmooth_le_one (x := x_j) (by linarith) (by omega : 1 ≤ p)
      rw [abs_mul, abs_mul, abs_div, abs_of_pos hsqp_pos, abs_of_nonneg hw_nn]
      have h2 : |E.ap p| / Real.sqrt (p : ℝ) * wSmooth x_j p ≤ 2 / Real.sqrt (p : ℝ) := by
        calc |E.ap p| / Real.sqrt (p : ℝ) * wSmooth x_j p
            ≤ (2 / Real.sqrt (p : ℝ)) * 1 := mul_le_mul (div_le_div_of_nonneg_right hap hsqp_pos.le)
              hw_le hw_nn (by positivity)
          _ = 2 / Real.sqrt (p : ℝ) := mul_one _
      calc |probR E r p 1 - probR E r p (-1)| * (|E.ap p| / Real.sqrt (p : ℝ) * wSmooth x_j p)
          ≤ (19 / Real.sqrt (p : ℝ)) * (2 / Real.sqrt (p : ℝ)) :=
            mul_le_mul hdiff_abs h2 (by positivity) (by positivity)
        _ = 38 / (p : ℝ) := by
            rw [div_mul_div_comm, Real.mul_self_sqrt hp_pos.le]; ring
    have hB : |(probR E r p 1 + probR E r p (-1)) *
        (((E.ap p) ^ 2 - 2) / (2 * (p : ℝ)) * wSmooth x_j (p ^ 2))| ≤ 1 / (p : ℝ) := by
      have hw_nn := wSmooth_nonneg x_j (p ^ 2)
      have hw_le := wSmooth_le_one (x := x_j) (by linarith) (by nlinarith : 1 ≤ p ^ 2)
      have hapsq : |(E.ap p) ^ 2 - 2| ≤ 2 := by
        have h1 : (E.ap p) ^ 2 ≤ 4 := by
          have := sq_le_sq.mpr (show |E.ap p| ≤ |(2 : ℝ)| by simpa using hap); linarith
        rw [abs_le]; constructor <;> linarith [sq_nonneg (E.ap p)]
      rw [abs_mul, abs_of_nonneg (by linarith), abs_mul, abs_div,
        abs_of_pos (by positivity : 0 < 2 * (p : ℝ)), abs_of_nonneg hw_nn]
      have h2 : |(E.ap p) ^ 2 - 2| / (2 * (p : ℝ)) * wSmooth x_j (p ^ 2) ≤ 1 / (p : ℝ) := by
        calc |(E.ap p) ^ 2 - 2| / (2 * (p : ℝ)) * wSmooth x_j (p ^ 2)
            ≤ (2 / (2 * (p : ℝ))) * 1 := mul_le_mul (div_le_div_of_nonneg_right hapsq (by positivity))
              hw_le hw_nn (by positivity)
          _ = 1 / (p : ℝ) := by field_simp [hp_pos.ne']
      calc (probR E r p 1 + probR E r p (-1)) * _ ≤ 1 * (1 / (p : ℝ)) :=
            mul_le_mul hsum_le1 h2 (by positivity) (by norm_num)
        _ = 1 / (p : ℝ) := one_mul _
    calc α * _ ≤ |α * _| := le_abs_self _
      _ = |α| * |_| := abs_mul _ _
      _ ≤ M * (38 / (p : ℝ) + 1 / (p : ℝ)) := by
          apply mul_le_mul hα (le_trans (abs_add_le _ _) (by linarith)) (abs_nonneg _) hM
      _ = 39 * M / (p : ℝ) := by ring
      _ ≤ 40 * Real.exp (2 * M) / (p : ℝ) := by
          apply div_le_div_of_nonneg_right _ hp_pos.le
          have h1 : Real.exp M ≤ Real.exp (2 * M) := Real.exp_le_exp.mpr (by linarith)
          linarith
  -- Combine all three terms and apply 1 + y ≤ exp y!
  have h1_le := hexp_quad (α * pTerm E x_j p 1)
  have hm1_le := hexp_quad (α * pTerm E x_j p (-1))
  have hq1 := hquad_bd _ ht1_abs
  have hqm1 := hquad_bd _ htm1_abs
  have hexp_mono1 : Real.exp (2 * M) ≤ Real.exp (6 * M) := Real.exp_le_exp.mpr (by linarith)
  have hexp_mono2 : Real.exp (5 * M) ≤ Real.exp (6 * M) := Real.exp_le_exp.mpr (by linarith)
  have htotal :
      probR E r p 0 * Real.exp (β * Real.log (E.cp p : ℝ)) +
        probR E r p 1 * Real.exp (α * pTerm E x_j p 1) +
        probR E r p (-1) * Real.exp (α * pTerm E x_j p (-1)) ≤
      1 + (500 * Real.exp (6 * M)) / (p : ℝ) := by
    have hA : probR E r p 1 * Real.exp (α * pTerm E x_j p 1) ≤
        probR E r p 1 + probR E r p 1 * (α * pTerm E x_j p 1) +
        probR E r p 1 * (5 * Real.exp (5 * M) / (p : ℝ)) := by
      have h1' : Real.exp (α * pTerm E x_j p 1) ≤
          1 + α * pTerm E x_j p 1 + 5 * Real.exp (5 * M) / (p : ℝ) := by
        linarith only [h1_le, hq1]
      have := mul_le_mul_of_nonneg_left h1' hp1_nn
      linarith
    have hB : probR E r p (-1) * Real.exp (α * pTerm E x_j p (-1)) ≤
        probR E r p (-1) + probR E r p (-1) * (α * pTerm E x_j p (-1)) +
        probR E r p (-1) * (5 * Real.exp (5 * M) / (p : ℝ)) := by
      have hm1' : Real.exp (α * pTerm E x_j p (-1)) ≤
          1 + α * pTerm E x_j p (-1) + 5 * Real.exp (5 * M) / (p : ℝ) := by
        linarith only [hm1_le, hqm1]
      have := mul_le_mul_of_nonneg_left hm1' hpm1_nn
      linarith
    have hQ : (probR E r p 1 + probR E r p (-1)) * (5 * Real.exp (5 * M) / (p : ℝ)) ≤
        5 * Real.exp (5 * M) / (p : ℝ) := by
      calc (probR E r p 1 + probR E r p (-1)) * (5 * Real.exp (5 * M) / (p : ℝ))
          ≤ 1 * (5 * Real.exp (5 * M) / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hsum_le1 (by positivity)
        _ = 5 * Real.exp (5 * M) / (p : ℝ) := one_mul _
    have hcoeff : 2 * Real.exp (2 * M) / (p : ℝ) + 40 * Real.exp (2 * M) / (p : ℝ) +
        5 * Real.exp (5 * M) / (p : ℝ) ≤ (500 * Real.exp (6 * M)) / (p : ℝ) := by
      have hnum : 2 * Real.exp (2 * M) + 40 * Real.exp (2 * M) + 5 * Real.exp (5 * M) ≤
          500 * Real.exp (6 * M) := by linarith only [hexp_mono1, hexp_mono2, Real.exp_pos (6 * M)]
      have heq : 2 * Real.exp (2 * M) / (p : ℝ) + 40 * Real.exp (2 * M) / (p : ℝ) +
          5 * Real.exp (5 * M) / (p : ℝ) =
          (2 * Real.exp (2 * M) + 40 * Real.exp (2 * M) + 5 * Real.exp (5 * M)) / (p : ℝ) := by ring
      rw [heq]
      exact div_le_div_of_nonneg_right hnum hp_pos.le
    linarith
  exact le_trans htotal (by linarith [Real.add_one_le_exp ((500 * Real.exp (6 * M)) / (p : ℝ))])

/-- Small-prime (`3 ≤ p < 40`) trivial envelope for `indepExpSingle E r p`:
`indepExpSingle E r p (exp(α pTerm + β dTerm)) ≤ exp(5 M)`. -/
lemma indepExpSingle_exp_le_const (E : ShortEllipticCurve) (r : Fin 2)
    {x_j M α β : ℝ} (hxj : 2 ≤ x_j) (hM : 0 ≤ M) (hα : |α| ≤ M) (hβ : |β| ≤ M)
    {p : ℕ} (hp : 3 ≤ p) (hap : |E.ap p| ≤ 2)
    (hcp : E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4) :
    indepExpSingle E r p (fun x => Real.exp (α * pTerm E x_j p x + β * dTerm E p x)) ≤
      Real.exp (5 * M) := by
  have hlogcp_le : Real.log (E.cp p : ℝ) ≤ 2 := by
    have hle4 : (E.cp p : ℝ) ≤ 4 := by rcases hcp with h | h | h <;> rw [h] <;> norm_num
    have hcp_pos : (0 : ℝ) < (E.cp p : ℝ) := by rcases hcp with h | h | h <;> rw [h] <;> norm_num
    have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h1; linarith
    simpa using Real.log_le_log hcp_pos (le_trans hle4 h4_le)
  have hlogcp_nn : 0 ≤ Real.log (E.cp p : ℝ) := by
    apply Real.log_nonneg; rcases hcp with h | h | h <;> rw [h] <;> norm_num
  have hpt : ∀ i : Fin 3,
      Real.exp (α * pTerm E x_j p (val3 i) + β * dTerm E p (val3 i)) ≤ Real.exp (5 * M) := by
    intro i
    apply Real.exp_le_exp.mpr
    have hval : val3 i = 0 ∨ val3 i = 1 ∨ val3 i = -1 := by fin_cases i <;> simp [val3]
    have hp_abs := abs_pTerm_le E hxj hp hap hval
    have hsqp_ge1 : 1 ≤ Real.sqrt (p : ℝ) := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast (by omega : 1 ≤ p))
    have hp_le3 : |pTerm E x_j p (val3 i)| ≤ 3 :=
      le_trans hp_abs (by rw [div_le_iff₀ (by linarith)]; linarith)
    have hd_abs : |dTerm E p (val3 i)| ≤ 2 := by
      rcases hval with h | h | h <;> rw [h]
      · rw [dTerm_zero, abs_of_nonneg hlogcp_nn]; exact hlogcp_le
      · rw [dTerm_pm E p (Or.inl rfl), abs_zero]; norm_num
      · rw [dTerm_pm E p (Or.inr rfl), abs_zero]; norm_num
    calc α * pTerm E x_j p (val3 i) + β * dTerm E p (val3 i)
        ≤ |α * pTerm E x_j p (val3 i)| + |β * dTerm E p (val3 i)| := by
          linarith [le_abs_self (α * pTerm E x_j p (val3 i)), le_abs_self (β * dTerm E p (val3 i))]
      _ = |α| * |pTerm E x_j p (val3 i)| + |β| * |dTerm E p (val3 i)| := by rw [abs_mul, abs_mul]
      _ ≤ M * 3 + M * 2 := by
          linarith [mul_le_mul hα hp_le3 (abs_nonneg _) hM, mul_le_mul hβ hd_abs (abs_nonneg _) hM]
      _ = 5 * M := by ring
  unfold indepExpSingle
  calc ∑ i : Fin 3, probR E r p (val3 i) * Real.exp (α * pTerm E x_j p (val3 i) + β * dTerm E p (val3 i))
      ≤ ∑ i : Fin 3, probR E r p (val3 i) * Real.exp (5 * M) := by
        apply Finset.sum_le_sum; intro i _
        exact mul_le_mul_of_nonneg_left (hpt i) (probR_nonneg E r hp hap _)
    _ = (∑ i : Fin 3, probR E r p (val3 i)) * Real.exp (5 * M) := by rw [← Finset.sum_mul]
    _ = Real.exp (5 * M) := by rw [probR_sum_one E r hp hap, one_mul]

/-- Unweighted exponential moment bound for any block `primeBlock B X i`:
for `|α|, |β| ≤ M`, `E_r[exp(α P_i + β D_i)] ≤ exp(200 M + 500 exp(6 M) * ∑_{p ∈ B_i} 1 / p)`. -/
theorem block_unweighted_exp_moment (E : ShortEllipticCurve) (B : Finset ℕ) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    (r : Fin 2) {x_j M α β : ℝ} (hxj : 2 ≤ x_j) (hM : 0 ≤ M) (hα : |α| ≤ M) (hβ : |β| ≤ M)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ∉ B) :
    indepExp E r S (fun assign =>
        Real.exp (α * (∑ p ∈ S, pTerm E x_j p (extAssign S assign p)) +
                  β * (∑ p ∈ S, dTerm E p (extAssign S assign p)))) ≤
      Real.exp (200 * M + 500 * Real.exp (6 * M) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) := by
  have hS3 : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2 := by
    intro p hp
    obtain ⟨hpr, hpB⟩ := hS p hp
    have hne2 : p ≠ 2 := fun h => hpB (h ▸ h2B)
    have hp2 := hpr.two_le
    exact ⟨by omega, hhasse p hpr hpB⟩
  have hprod_eq :
      (fun assign : S → Fin 3 =>
        Real.exp (α * (∑ p ∈ S, pTerm E x_j p (extAssign S assign p)) +
                  β * (∑ p ∈ S, dTerm E p (extAssign S assign p)))) =
      (fun assign : S → Fin 3 =>
        ∏ p : S, Real.exp (α * pTerm E x_j p.1 (val3 (assign p)) +
                           β * dTerm E p.1 (val3 (assign p)))) := by
    funext assign
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum,
      ← Finset.prod_attach S]
    apply Finset.prod_congr rfl; intro ⟨p, hp⟩ _
    simp [extAssign, hp]
  rw [hprod_eq, indepExp_prod_coords E r S
    (fun p x => Real.exp (α * pTerm E x_j p x + β * dTerm E p x))]
  have hpt_le : ∀ p ∈ S,
      indepExpSingle E r p (fun x => Real.exp (α * pTerm E x_j p x + β * dTerm E p x)) ≤
        Real.exp ((if p < 40 then 5 * M else 0) + (500 * Real.exp (6 * M)) / (p : ℝ)) := by
    intro p hp
    obtain ⟨hpr, hpB⟩ := hS p hp
    obtain ⟨hp3, hap⟩ := hS3 p hp
    have hcpp := hcp p hpr hpB
    by_cases h40 : p < 40
    · rw [if_pos h40]
      exact le_trans (indepExpSingle_exp_le_const E r hxj hM hα hβ hp3 hap hcpp)
        (Real.exp_le_exp.mpr (by linarith [show 0 ≤ 500 * Real.exp (6 * M) / (p : ℝ) by positivity]))
    · push Not at h40
      rw [if_neg (by omega), zero_add]
      exact indepExpSingle_exp_le_exp_div E r hxj hM hα hβ h40 hap hcpp
  have hprod_le :
      ∏ p ∈ S, indepExpSingle E r p (fun x => Real.exp (α * pTerm E x_j p x + β * dTerm E p x)) ≤
        ∏ p ∈ S, Real.exp ((if p < 40 then 5 * M else 0) + (500 * Real.exp (6 * M)) / (p : ℝ)) := by
    have hnn : ∀ p ∈ S, 0 ≤ indepExpSingle E r p
        (fun x => Real.exp (α * pTerm E x_j p x + β * dTerm E p x)) := fun p hp =>
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (probR_nonneg E r (hS3 p hp).1 (hS3 p hp).2 _) (Real.exp_pos _).le
    clear hS hS3 hprod_eq
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hpt_le a (Finset.mem_insert_self a s))
          (ih (fun p hp => hpt_le p (Finset.mem_insert_of_mem hp))
              (fun p hp => hnn p (Finset.mem_insert_of_mem hp)))
          (Finset.prod_nonneg fun p hp => hnn p (Finset.mem_insert_of_mem hp))
          (Real.exp_pos _).le
  calc _ ≤ ∏ p ∈ S, Real.exp ((if p < 40 then 5 * M else 0) + (500 * Real.exp (6 * M)) / (p : ℝ)) :=
        hprod_le
    _ = Real.exp (∑ p ∈ S, ((if p < 40 then 5 * M else 0) + (500 * Real.exp (6 * M)) / (p : ℝ))) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp (200 * M + 500 * Real.exp (6 * M) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [Finset.sum_add_distrib]
        have hsmall : ∑ p ∈ S, (if p < 40 then 5 * M else 0) ≤ 200 * M := by
          rw [← Finset.sum_filter]
          have hsub : S.filter (· < 40) ⊆ Finset.range 40 := fun p hp =>
            Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
          calc ∑ _p ∈ S.filter (· < 40), (5 * M)
              = ((S.filter (· < 40)).card : ℝ) * (5 * M) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 40 * (5 * M) := by
                have hc : (S.filter (· < 40)).card ≤ 40 := by
                  simpa using Finset.card_le_card hsub
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
            _ = 200 * M := by ring
        have hbig : ∑ p ∈ S, (500 * Real.exp (6 * M)) / (p : ℝ) =
            500 * Real.exp (6 * M) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
        linarith

end ShaTwistTails.Proofs