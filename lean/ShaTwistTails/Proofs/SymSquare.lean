-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ShaTwistTails.Defs

/-!
# Section 2.2. From the incomplete symmetric-square product to the prime sum
-/

@[expose] public section

namespace ShaTwistTails

namespace Sym2EulerProductInput

/-- Apply `log z ≤ z - 1` at `x` and `x⁻¹` to bound the error by `(x - 1)² / x`. -/
private lemma log_error {x r : ℝ} (hx : 1 / 4 ≤ x) (hr : |x - 1| ≤ r) :
    |Real.log x - (x - 1)| ≤ 4 * r ^ 2 := by
  have hx0 : 0 < x := by linarith
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_sub_one_of_pos hx0))]
  calc
    _ ≤ x - 1 - (1 - x⁻¹) := sub_le_sub_left (Real.one_sub_inv_le_log_of_pos hx0) _
    _ = (x - 1) ^ 2 / x := by field_simp
    _ ≤ 4 * r ^ 2 := by
      rw [div_le_iff₀ hx0]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hr 2
      rw [sq_abs] at hsq
      linarith only [hsq, mul_le_mul_of_nonneg_right hx (sq_nonneg r)]

/-- The estimate includes the endpoint `t = 1/2` corresponding to the smallest prime. -/
private lemma factor_log {a t : ℝ} (ha : |a| ≤ 2) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    0 < sym2EulerFactorVal a t ∧
      |(a ^ 2 - 1) * t - Real.log (sym2EulerFactorVal a t)| ≤ 30 * t ^ 2 := by
  have ha2 : a ^ 2 ≤ 4 := by
    simpa only [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) ha 2
  let q := 1 - (a ^ 2 - 2) * t + t ^ 2
  have hq : 1 / 4 ≤ q := by
    calc
      _ ≤ (1 - t) ^ 2 := by nlinarith
      _ ≤ q := by dsimp [q]; linarith only [mul_le_mul_of_nonneg_right ha2 ht]
  have hq' : |q - 1| ≤ 5 / 2 * t := by
    dsimp [q]
    rw [abs_le]
    constructor
    · linarith only [mul_le_mul_of_nonneg_right ha2 ht, sq_nonneg t, ht]
    · linarith only [mul_nonneg (sq_nonneg a) ht, mul_le_mul_of_nonneg_right ht' ht]
  have h₁ : 0 < 1 - t := by linarith
  have h₂ : 0 < q := by linarith
  -- The two log errors cost 4t² and 25t². The quadratic term in q costs one more t².
  have e₁ := log_error (show 1 / 4 ≤ 1 - t by linarith)
    (show |1 - t - 1| ≤ t by rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg ht])
  have e₂ := log_error hq hq'
  change 0 < ((1 - t) * q)⁻¹ ∧
    |(a ^ 2 - 1) * t - Real.log ((1 - t) * q)⁻¹| ≤ 30 * t ^ 2
  refine ⟨inv_pos.mpr (mul_pos h₁ h₂), ?_⟩
  rw [Real.log_inv, Real.log_mul h₁.ne' h₂.ne', abs_le]
  have hqdef : q = 1 - (a ^ 2 - 2) * t + t ^ 2 := rfl
  constructor
  · linarith only [(abs_le.mp e₁).1, (abs_le.mp e₂).1, hqdef, sq_nonneg t]
  · linarith only [(abs_le.mp e₁).2, (abs_le.mp e₂).2, hqdef]

private lemma prime_log {a s : ℝ} {p : ℕ} (ha : |a| ≤ 2) (hs : 1 ≤ s) (hp : p.Prime) :
    0 < sym2EulerFactorVal a ((p : ℝ) ^ (-s)) ∧
      |(a ^ 2 - 1) / (p : ℝ) ^ s - Real.log (sym2EulerFactorVal a ((p : ℝ) ^ (-s)))| ≤
        30 * (1 / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have ht : (p : ℝ) ^ (-s) ≤ 1 / (p : ℝ) := by
    rw [Real.rpow_neg hp0.le, ← one_div]
    exact one_div_le_one_div_of_le hp0 (Real.self_le_rpow_of_one_le (by linarith) hs)
  have ht0 := Real.rpow_nonneg hp0.le (-s)
  have h := factor_log ha ht0 (ht.trans (one_div_le_one_div_of_le (by norm_num) hp2))
  refine ⟨h.1, ?_⟩
  rw [div_eq_mul_inv, ← Real.rpow_neg hp0.le]
  refine h.2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  simpa only [div_pow, one_pow] using pow_le_pow_left₀ ht0 ht 2

variable {E : ShortEllipticCurve} {B : Finset ℕ}

/-- Finite-cutoff estimate, uniform even at `s = 1`. This only uses the trace bound. -/
theorem sum_sub_log_prod_le (hasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    {s : ℝ} (hs : 1 ≤ s) (M : ℕ) :
    |(∑ p ∈ Nat.primesLE M \ B, ((E.ap p) ^ 2 - 1) / (p : ℝ) ^ s) -
      Real.log (∏ p ∈ Nat.primesLE M \ B, sym2EulerFactorVal (E.ap p) ((p : ℝ) ^ (-s)))| ≤
        30 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
  have hlocal (p : ℕ) (hp : p ∈ Nat.primesLE M \ B) :=
    let hprime := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
    prime_log (hasse p hprime (Finset.mem_sdiff.mp hp).2) hs hprime
  rw [Real.log_prod (fun p hp => (hlocal p hp).1.ne'), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ Nat.primesLE M \ B, 30 * (1 / (p : ℝ) ^ 2) :=
      Finset.sum_le_sum fun p hp => (hlocal p hp).2
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).sum_le_tsum _
          (fun _ _ => by positivity)) (by norm_num)

/-- Compactness bounds the log of the limiting product uniformly. Convergence for
each fixed exponent then gives a cutoff that may depend on that exponent. -/
theorem uniform_euler_log (hprod : Sym2EulerProductInput E B)
    (hasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 < s → s ≤ 2 → ∀ᶠ M : ℕ in Filter.atTop,
      |∑ p ∈ Nat.primesLE M \ B, ((E.ap p) ^ 2 - 1) / (p : ℝ) ^ s| ≤ C := by
  obtain ⟨L, hcont, hne, hlim⟩ := hprod
  obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) (hcont.log hne).abs
  refine ⟨30 * (∑' n : ℕ, 1 / (n : ℝ) ^ 2) + (|Real.log (L s₀)| + 1), by positivity, ?_⟩
  intro s hs hs₂
  have hmem : s ∈ Set.Icc (1 : ℝ) 2 := ⟨hs.le, hs₂⟩
  have hlt : |Real.log (L s)| < |Real.log (L s₀)| + 1 :=
    lt_add_of_le_of_pos (hmax hmem) zero_lt_one
  filter_upwards [((hlim s hs).log (hne s hmem)).abs.eventually (gt_mem_nhds hlt)] with M hM
  exact (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)).trans
    (add_le_add (sum_sub_log_prod_le hasse hs.le M) hM.le)

/-- Section 2.2, in the precise form of the prime-sum estimate. -/
theorem sym2_euler_log (hprod : Sym2EulerProductInput E B)
    (hasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2) :
    ∃ C_sym : ℝ, 0 < C_sym ∧
      ∀ y : ℝ, 3 ≤ y → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
        |∑ p ∈ Nat.primesLE M \ B,
          ((E.ap p) ^ 2 - 1) / (p : ℝ) ^ (1 + 1 / Real.log y)| ≤ C_sym := by
  obtain ⟨C, hC, hbound⟩ := hprod.uniform_euler_log hasse
  refine ⟨C, hC, fun y hy => ?_⟩
  have hlog : 1 ≤ Real.log y := by
    have h3 := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at h3
    exact h3.trans (Real.log_le_log (by norm_num) hy)
  have hpos : 0 < Real.log y := zero_lt_one.trans_le hlog
  apply Filter.eventually_atTop.mp
  apply hbound (1 + 1 / Real.log y)
  · exact lt_add_of_pos_right _ (by positivity)
  · linarith [one_div_le_one_div_of_le zero_lt_one hlog]

end Sym2EulerProductInput

end ShaTwistTails
