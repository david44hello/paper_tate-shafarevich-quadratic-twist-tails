/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.Arithmetic
public import ShaTwistTails.Proofs.LocalLower
public import ShaTwistTails.Proofs.LocalUpper
public import ShaTwistTails.Proofs.Prop31
public import ShaTwistTails.Proofs.PsiCalculus
public import ShaTwistTails.Proofs.TwistInvariance

/-!
# Section 6.3: Global assembly for Theorem 1.1 (Mixed moments) and Theorem 1.2 (Upper tails)

Combines the local moment and upper-tail estimates (`LocalLower`, `LocalUpper`), arithmetic
reduction (`Arithmetic`, `TwistInvariance`), and dyadic summation to prove:
- `thm_1_1_mixed_moments_proof`: Theorem 1.1 (`thm:mom`);
- `thm_1_2_upper_tails_proof`: Theorem 1.2 (`thm:tails`).
-/

@[expose] public section

open scoped BigOperators Classical

namespace ShaTwistTails.Proofs

/-! ## 1. Elementary helpers: `1 ∈ badDiscFactors`, `E.twistCurve 1 = E`, `Φ ≤ 1`, dyadic scales -/

lemma one_mem_badDiscFactors (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    (1 : ℤ) ∈ badDiscFactors B := by
  unfold badDiscFactors
  rw [Finset.mem_filter]
  have hprod_pos : (1 : ℤ) ≤ ∏ p ∈ B, (p : ℤ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Finset.prod_pos fun p hp => (hB p hp).pos)
  refine ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩, ?_, by simp⟩
  rw [Int.isFundamentalDiscr_def]
  refine ⟨Or.inr (by norm_num), fun x hx => by omega, fun p hp _ hp2 => ?_⟩
  have hle := Int.le_of_dvd (by norm_num) hp2
  have hp2_ge : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by
    have : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    nlinarith
  linarith

lemma twistCurve_one (E : ShortEllipticCurve) :
    E.twistCurve 1 one_ne_zero = E := by
  cases E; simp [ShortEllipticCurve.twistCurve]

lemma canonicalSmoothWeight_le_one (t : ℝ) : canonicalSmoothWeight.Φ t ≤ 1 := by
  let f : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  exact f.le_one

lemma canonicalSmoothWeight_supp_le {κ d : ℤ} {X : ℝ} (hκ : κ = 1 ∨ κ = -1) (hX : 0 < X)
    (hΦ : canonicalSmoothWeight.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0) :
    0 < |d| ∧ (|d| : ℝ) ≤ (5 / 2 : ℝ) * X := by
  have hmem : (κ : ℝ) * (d : ℝ) / X ∈ Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ) := by
    by_contra hnot; exact hΦ (canonicalSmoothWeight.supp_subset _ hnot)
  have hmul_lo : (1 / 2 : ℝ) * X ≤ (κ : ℝ) * (d : ℝ) := by
    have := (le_div_iff₀ hX).mp hmem.1; linarith
  have hmul_hi : (κ : ℝ) * (d : ℝ) ≤ (5 / 2 : ℝ) * X := by
    have := (div_le_iff₀ hX).mp hmem.2; linarith
  have habs_eq : (|d| : ℝ) = (κ : ℝ) * (d : ℝ) := by
    rcases hκ with rfl | rfl
    · simp only [Int.cast_one, one_mul] at hmul_lo ⊢
      have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
      rw [abs_of_pos hd_pos]
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hmul_lo ⊢
      have hd_neg : (d : ℝ) < 0 := by linarith
      rw [abs_of_neg hd_neg]
  have hd_pos_R : (0 : ℝ) < (|d| : ℝ) := by linarith
  exact ⟨by exact_mod_cast hd_pos_R, by linarith⟩

/-- Pointwise Lindelöf bound from Proposition 3.1 (`x = √(log X)`):
for any `k > 0`, for all sufficiently large `X ≥ X₀`, EVERY `d` with `Int.IsFundamentalDiscr d`,
`0 < |d| ≤ X`, and `0 < Lval d` satisfies `(Lval d) ^ k ≤ X ^ (1 / 4 : ℝ)`. -/
lemma pointwise_lindelof_of_rh (E : ShortEllipticCurve) (B : Finset ℕ) (N : ℕ) (hN : 0 < N)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (Lval : ℤ → ℝ) (rh : EllipticRHExplicitInput E B N (fun _ => True) Lval)
    {k : ℝ} (hk : 0 < k) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ d : ℤ, Int.IsFundamentalDiscr d → (|d| : ℝ) ≤ X → 0 < Lval d →
        (Lval d) ^ k ≤ X ^ (1 / 4 : ℝ) := by
  obtain ⟨C_E, hCE_pos, hmaj⟩ := prop_3_1_rh_majorant_proof E B N hN _ Lval rh
  let H_req : ℝ := max 16 (16 * k * C_E + 80 * k + 10)
  let X₀ : ℝ := max 16 (Real.exp (Real.exp H_req))
  refine ⟨X₀, le_max_left _ _, ?_⟩
  intro X hX d hd hd_le hLpos
  have hX16 : 16 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : 0 < X := by linarith
  have hH_ge : H_req ≤ logLog X := by
    have h1 : Real.exp (Real.exp H_req) ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp H_req ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos _) h1
    simpa [logLog] using Real.log_le_log (Real.exp_pos _) h2
  have hH16 : 16 ≤ logLog X := le_trans (le_max_left _ _) hH_ge
  have hH_big : 16 * k * C_E + 80 * k + 10 ≤ logLog X := le_trans (le_max_right _ _) hH_ge
  have hlogX_ge : 16 ≤ Real.log X := by
    have h1 : Real.exp 16 ≤ Real.log X := by
      rw [← Real.exp_log (Real.log_pos (by linarith))]; exact Real.exp_le_exp.mpr hH16
    linarith [Real.add_one_le_exp (16 : ℝ)]
  have hlogX_pos : 0 < Real.log X := by linarith
  let x : ℝ := Real.sqrt (Real.log X)
  have hx_ge4 : 4 ≤ x := by
    dsimp only [x]; rw [Real.le_sqrt (by norm_num) hlogX_pos.le]; linarith
  have hx_leX : x ≤ X := by
    have h1 : Real.log X ≤ X := le_trans (Real.log_le_sub_one_of_pos hX_pos) (by linarith)
    have h2 : x ≤ Real.log X := by
      have := Real.mul_self_sqrt hlogX_pos.le; nlinarith [hx_ge4]
    linarith
  have hm := hmaj X (by linarith) d hd trivial (by linarith) hLpos x (by linarith) hx_leX
  -- Crude bound |P_sum E B x d| ≤ 5 * x
  have hP_le : P_sum E B x d ≤ 5 * x := by
    unfold P_sum
    have hcard : ((Nat.primesLE ⌊x⌋₊ \ B).card : ℝ) ≤ x := by
      have hsub : Nat.primesLE ⌊x⌋₊ \ B ⊆ Finset.Icc 1 ⌊x⌋₊ := fun p hp => by
        have h1 := Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1
        exact Finset.mem_Icc.mpr ⟨h1.2.one_le, by omega⟩
      have hc : (Nat.primesLE ⌊x⌋₊ \ B).card ≤ ⌊x⌋₊ := by
        have := Finset.card_le_card hsub; simpa [Nat.card_Icc] using this
      exact le_trans (by exact_mod_cast hc) (Nat.floor_le (by linarith))
    calc _ ≤ ∑ _p ∈ Nat.primesLE ⌊x⌋₊ \ B, (5 : ℝ) := by
          apply Finset.sum_le_sum; intro p hp
          have hpr := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2
          have hpB := (Finset.mem_sdiff.mp hp).2
          have hap := hhasse p hpr hpB
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
          have hsq1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by simpa using Real.sqrt_le_sqrt hp1
          have hw1 : 0 ≤ wSmooth x p ∧ wSmooth x p ≤ 1 :=
            ⟨wSmooth_nonneg _ _, wSmooth_le_one (by linarith) hpr.one_le⟩
          have hw2 : 0 ≤ wSmooth x (p ^ 2) ∧ wSmooth x (p ^ 2) ≤ 1 :=
            ⟨wSmooth_nonneg _ _, wSmooth_le_one (by linarith) (Nat.one_le_pow 2 p hpr.one_le)⟩
          have hχ : |(chiQuad d p : ℝ)| ≤ 1 := by
            rcases chiQuad_values d p with h | h | h <;> simp [h]
          have h1 : E.ap p * (chiQuad d p : ℝ) / Real.sqrt (p : ℝ) * wSmooth x p ≤ 2 := by
            refine le_trans (le_abs_self _) ?_
            rw [abs_mul, abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by positivity)), abs_of_nonneg hw1.1]
            calc |E.ap p| * |(chiQuad d p : ℝ)| / Real.sqrt (p : ℝ) * wSmooth x p
                ≤ (2 * 1) / 1 * 1 :=
                  mul_le_mul (div_le_div₀ (by norm_num) (mul_le_mul hap hχ (abs_nonneg _) (by norm_num))
                    (by norm_num) hsq1) hw1.2 hw1.1 (by norm_num)
              _ = 2 := by norm_num
          have h2 : ((E.ap p) ^ 2 - 2) * (chiQuad d p : ℝ) ^ 2 / (2 * (p : ℝ)) * wSmooth x (p ^ 2) ≤ 3 := by
            refine le_trans (le_abs_self _) ?_
            rw [abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ)), abs_of_nonneg hw2.1]
            have hap2 : |(E.ap p) ^ 2 - 2| ≤ 6 := by
              have hsq : (E.ap p) ^ 2 ≤ 4 := by
                rw [← sq_abs (E.ap p)]
                exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hap 2) (by norm_num)
              rw [abs_le]; constructor <;> linarith [sq_nonneg (E.ap p)]
            have hχ2 : |(chiQuad d p : ℝ) ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hχ
            calc |(E.ap p) ^ 2 - 2| * |(chiQuad d p : ℝ) ^ 2| / (2 * (p : ℝ)) * wSmooth x (p ^ 2)
                ≤ (6 * 1) / 2 * 1 :=
                  mul_le_mul (div_le_div₀ (by norm_num) (mul_le_mul hap2 hχ2 (abs_nonneg _) (by norm_num))
                    (by norm_num) (by linarith : (2 : ℝ) ≤ 2 * (p : ℝ))) hw2.2 hw2.1 (by norm_num)
              _ = 3 := by norm_num
          linarith
      _ = ((Nat.primesLE ⌊x⌋₊ \ B).card : ℝ) * 5 := by simp
      _ ≤ 5 * x := by linarith
  have hlogx : Real.log x = logLog X / 2 := by
    dsimp only [x]; rw [Real.log_sqrt hlogX_pos.le]; rfl
  have hterm1 : 5 * x ≤ (1 / (8 * k)) * Real.log X := by
    have hx_big : 40 * k ≤ x := by
      have h1 : (40 * k) ^ 2 ≤ Real.log X := by
        have hexp : (logLog X) ^ 2 / 2 ≤ Real.log X := by
          have h2 := Real.pow_div_factorial_le_exp (logLog X) (by linarith) 2
          have h2f : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
          have hexpH : Real.exp (logLog X) = Real.log X := Real.exp_log hlogX_pos
          rw [h2f, hexpH] at h2; exact h2
        have hkc : 0 ≤ 16 * k * C_E := by positivity
        have h80 : 80 * k ≤ logLog X := by linarith
        nlinarith
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at this
    have hmul : 40 * k * x ≤ x * x := mul_le_mul_of_nonneg_right hx_big (by linarith)
    rw [Real.mul_self_sqrt hlogX_pos.le] at hmul
    rw [show (1 / (8 * k)) * Real.log X = Real.log X / (8 * k) by ring, le_div_iff₀ (by positivity)]
    linarith
  have hterm2 : C_E * (Real.log X / Real.log x) ≤ (1 / (8 * k)) * Real.log X := by
    rw [hlogx]
    have h1 : 16 * k * C_E ≤ logLog X := by linarith
    have h2 : 2 * C_E / logLog X ≤ 1 / (8 * k) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
    calc C_E * (Real.log X / (logLog X / 2)) = (2 * C_E / logLog X) * Real.log X := by ring
      _ ≤ (1 / (8 * k)) * Real.log X := mul_le_mul_of_nonneg_right h2 hlogX_pos.le
  rw [Real.rpow_def_of_pos hLpos, Real.rpow_def_of_pos hX_pos]
  apply Real.exp_le_exp.mpr
  have hlogL : Real.log (Lval d) ≤ (1 / (4 * k)) * Real.log X := by
    have hsum : (1 / (8 * k)) * Real.log X + (1 / (8 * k)) * Real.log X = (1 / (4 * k)) * Real.log X := by
      field_simp [hk.ne']; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_right hlogL hk.le
  have hsimp : (1 / (4 * k)) * Real.log X * k = Real.log X * (1 / 4 : ℝ) := by field_simp [hk.ne']
  linarith

/-- Dyadic scale covering: for `X ≥ 16`, `Real.sqrt X < t ≤ X` implies there exists
`k ∈ Finset.Icc ⌊Real.log (Real.sqrt X) / Real.log 2⌋₊ ⌊Real.log X / Real.log 2⌋₊`
such that `(2 : ℝ) ^ k ≤ t ≤ 2 * (2 : ℝ) ^ k`. -/
lemma dyadic_scale_cover {X t : ℝ} (hX : 16 ≤ X) (ht_lo : Real.sqrt X < t) (ht_hi : t ≤ X) :
    let K_lo := ⌊Real.log (Real.sqrt X) / Real.log 2⌋₊
    let K_hi := ⌊Real.log X / Real.log 2⌋₊
    ∃ k ∈ Finset.Icc K_lo K_hi, (2 : ℝ) ^ k ≤ t ∧ t ≤ 2 * (2 : ℝ) ^ k := by
  intro K_lo K_hi
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqX_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr (by linarith)
  have ht_pos : 0 < t := lt_trans hsqX_pos ht_lo
  let k : ℕ := ⌊Real.log t / Real.log 2⌋₊
  have hk_lo : K_lo ≤ k := Nat.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log hsqX_pos ht_lo.le) hlog2.le)
  have hk_hi : k ≤ K_hi := Nat.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log ht_pos ht_hi) hlog2.le)
  refine ⟨k, Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩, ?_, ?_⟩
  · have hlogt_nn : 0 ≤ Real.log t / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by
        have : (1 : ℝ) ≤ Real.sqrt X := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        linarith)) hlog2.le
    have hfl : (k : ℝ) ≤ Real.log t / Real.log 2 := Nat.floor_le hlogt_nn
    have hmul : (k : ℝ) * Real.log 2 ≤ Real.log t := (le_div_iff₀ hlog2).mp hfl
    have h2eq : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
    rw [h2eq, ← Real.exp_log ht_pos]
    exact Real.exp_le_exp.mpr hmul
  · have hfl : Real.log t / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul : Real.log t < ((k : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp hfl
    have h2eq : 2 * (2 : ℝ) ^ k = Real.exp (((k : ℝ) + 1) * Real.log 2) := by
      rw [← pow_succ', ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      push_cast; ring_nf
    rw [h2eq, ← Real.exp_log ht_pos]
    exact Real.exp_le_exp.mpr hmul.le

lemma sum_two_pow_dyadic_le {X : ℝ} (hX : 16 ≤ X) (K_lo : ℕ) :
    ∑ k ∈ Finset.Icc K_lo ⌊Real.log X / Real.log 2⌋₊, (2 : ℝ) ^ k ≤ 2 * X := by
  let K_hi := ⌊Real.log X / Real.log 2⌋₊
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2K : (2 : ℝ) ^ K_hi ≤ X := by
    have hfl : (K_hi : ℝ) ≤ Real.log X / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le)
    have hmul := (le_div_iff₀ hlog2).mp hfl
    have h2eq : (2 : ℝ) ^ K_hi = Real.exp ((K_hi : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
    rw [h2eq, ← Real.exp_log (show (0 : ℝ) < X by linarith)]
    exact Real.exp_le_exp.mpr hmul
  have hsub : Finset.Icc K_lo K_hi ⊆ Finset.range (K_hi + 1) := fun k hk =>
    Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
  calc ∑ k ∈ Finset.Icc K_lo K_hi, (2 : ℝ) ^ k
      ≤ ∑ k ∈ Finset.range (K_hi + 1), (2 : ℝ) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ((2 : ℝ) ^ (K_hi + 1) - 1) / (2 - 1) := geom_sum_eq (by norm_num) (K_hi + 1)
    _ = 2 * (2 : ℝ) ^ K_hi - 1 := by rw [pow_succ']; ring
    _ ≤ 2 * X := by linarith

lemma dyadic_logLog_diff {X : ℝ} (hX : 256 ≤ X) {k : ℕ}
    (hk_lo : ⌊Real.log (Real.sqrt X) / Real.log 2⌋₊ ≤ k)
    (hk_hi : k ≤ ⌊Real.log X / Real.log 2⌋₊) :
    Real.sqrt X / 2 ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ X ∧
    logLog X - Real.log 4 ≤ logLog ((2 : ℝ) ^ k) ∧ logLog ((2 : ℝ) ^ k) ≤ logLog X := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX_pos : 0 < X := by linarith
  have hsqX_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
  have h2k_le : (2 : ℝ) ^ k ≤ X := by
    have hfl : (k : ℝ) ≤ Real.log X / Real.log 2 :=
      le_trans (by exact_mod_cast hk_hi) (Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le))
    have hmul := (le_div_iff₀ hlog2).mp hfl
    have h2eq : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
    rw [h2eq, ← Real.exp_log hX_pos]; exact Real.exp_le_exp.mpr hmul
  have h2k_ge : Real.sqrt X / 2 ≤ (2 : ℝ) ^ k := by
    have hfl : Real.log (Real.sqrt X) / Real.log 2 - 1 ≤ (k : ℝ) := by
      have := Nat.lt_floor_add_one (Real.log (Real.sqrt X) / Real.log 2)
      have hk_r : (⌊Real.log (Real.sqrt X) / Real.log 2⌋₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
      linarith
    have hmul : Real.log (Real.sqrt X) - Real.log 2 ≤ (k : ℝ) * Real.log 2 := by
      have := mul_le_mul_of_nonneg_right hfl hlog2.le
      rw [sub_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at this; exact this
    have h2eq : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
    have hdiv : Real.sqrt X / 2 = Real.exp (Real.log (Real.sqrt X) - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log hsqX_pos, Real.exp_log (by norm_num)]
    rw [hdiv, h2eq]; exact Real.exp_le_exp.mpr hmul
  have hlogX_ge : 4 * Real.log 2 ≤ Real.log X := by
    have h1 : (2 : ℝ) ^ 4 ≤ X := by norm_num; linarith
    have h2 := Real.log_le_log (by norm_num) h1
    rw [Real.log_pow] at h2; push_cast at h2; exact h2
  have hlog_ge : Real.log X / 4 ≤ Real.log ((2 : ℝ) ^ k) := by
    have h1 := Real.log_le_log (by positivity) h2k_ge
    rw [Real.log_div hsqX_pos.ne' (by norm_num), Real.log_sqrt hX_pos.le] at h1
    linarith
  have hlog_le : Real.log ((2 : ℝ) ^ k) ≤ Real.log X :=
    Real.log_le_log (by positivity) h2k_le
  have hlogX_pos : 0 < Real.log X := by linarith
  have hlog2k_pos : 0 < Real.log ((2 : ℝ) ^ k) := by linarith
  refine ⟨h2k_ge, h2k_le, ?_, Real.log_le_log hlog2k_pos hlog_le⟩
  unfold logLog
  have h1 := Real.log_le_log (by positivity) hlog_ge
  rw [Real.log_div hlogX_pos.ne' (by norm_num)] at h1
  exact h1

lemma squarefree_of_isFundamentalDiscr_mod4 {d : ℤ} (hd : Int.IsFundamentalDiscr d)
    (hmod4 : d ≡ 1 [ZMOD 4]) : Squarefree d := by
  rw [Int.isFundamentalDiscr_def] at hd
  have hodd : ¬ (2 : ℤ) ∣ d := by
    have hrem : d % 4 = 1 := by simpa [Int.ModEq] using hmod4
    omega
  rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree]
  intro p hp hp2
  have hp2_z : (p : ℤ) ^ 2 ∣ d := by
    have : p ^ 2 ∣ d.natAbs := by simpa [sq] using hp2
    simpa using Int.natCast_dvd.mpr this
  by_cases hp2_eq : p = 2
  · subst hp2_eq
    exact hodd (dvd_trans (by norm_num : (2 : ℤ) ∣ (2 : ℕ) ^ 2) hp2_z)
  · exact hd.2.2 p hp (hp.odd_of_ne_two hp2_eq) hp2_z

/-! ## 2. Proof of Theorem 1.1 (`thm_1_1_mixed_moments_proof`) -/

private lemma single_le_triple_sum {α : Type*} {s : Finset α} {K_lo K_hi : ℕ}
    (P : α → ℕ → Finset ℤ) (G : α → ℕ → ℤ → ℝ)
    (hG : ∀ a ks x, 0 ≤ G a ks x)
    {a0 : α} (ha0 : a0 ∈ s) {ks0 : ℕ} (hks0 : ks0 ∈ Finset.Icc K_lo K_hi)
    {x0 : ℤ} (hx0 : x0 ∈ P a0 ks0) :
    G a0 ks0 x0 ≤ ∑ a ∈ s, ∑ ks ∈ Finset.Icc K_lo K_hi, ∑ x ∈ P a ks, G a ks x := by
  have h1 : G a0 ks0 x0 ≤ ∑ x ∈ P a0 ks0, G a0 ks0 x :=
    Finset.single_le_sum (fun x _ => hG a0 ks0 x) hx0
  have h2 : ∑ x ∈ P a0 ks0, G a0 ks0 x ≤ ∑ ks ∈ Finset.Icc K_lo K_hi, ∑ x ∈ P a0 ks, G a0 ks x :=
    Finset.single_le_sum (fun ks _ => Finset.sum_nonneg fun x _ => hG a0 ks x) hks0
  have h3 : (∑ ks ∈ Finset.Icc K_lo K_hi, ∑ x ∈ P a0 ks, G a0 ks x) ≤
      ∑ a ∈ s, ∑ ks ∈ Finset.Icc K_lo K_hi, ∑ x ∈ P a ks, G a ks x :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun ks _ => Finset.sum_nonneg fun x _ => hG a ks x) ha0
  exact le_trans h1 (le_trans h2 h3)

set_option maxHeartbeats 800000 in
/-- **Theorem 1.1 (Mixed moments).** -/
theorem thm_1_1_mixed_moments_proof (E : ShortEllipticCurve) (inp : Paper207CitedInputs E)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < a + b) :
    ∃ (c C X₀ : ℝ), 0 < c ∧ c ≤ C ∧ 3 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        c * X * (Real.log X) ^ (momentExponent E a b) ≤
          (∑ d ∈ rankZeroFinset E X,
            ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b) ∧
        (∑ d ∈ rankZeroFinset E X,
            ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b) ≤
          C * X * (Real.log X) ^ (momentExponent E a b) := by
  let k : ℝ := a + b
  let lam : ℝ := b / k
  have hk_pos : 0 < k := hk
  have hlam0 : 0 ≤ lam := div_nonneg hb hk_pos.le
  have hlam1 : lam ≤ 1 := by dsimp only [lam, k]; rw [div_le_one hk_pos]; linarith
  have hPsi_eq : Psi E lam k = momentExponent E a b := by
    unfold Psi momentExponent
    have hkl : -lam * k = -b := by dsimp only [lam]; field_simp [hk_pos.ne']
    rw [hkl]
  let K : ℝ := max 1 k
  have hK : 1 ≤ K := le_max_left 1 k
  have hkK : k ≤ K := le_max_right 1 k
  have h2B : 2 ∈ inp.loc.B :=
    inp.loc.B_contains_bad 2 Nat.prime_two
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) inp.loc.N) _)
  have hcpE : ∀ p : ℕ, p.Prime → p ∉ inp.loc.B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4 :=
    fun p hp hpB => cp_values_of_not_mem_B E inp.loc.hN inp.loc.B_contains_bad hp hpB
  obtain ⟨C_ar, hCar_nn, har⟩ := eq_ar_log_Sd E inp.bsd inp.loc
  -- Helper: on rank-zero d, S_d^b ≍ L_d^b * exp(-b D(d))
  have har_pow : ∀ d : ℤ, Int.IsFundamentalDiscr d →
      Module.rank ℤ (E.quadTwist d).toAffine.Point = 0 →
      let Lval := (inp.bsd.LCont d 1).re
      0 < Lval ∧
      Real.exp (-(b * C_ar)) * (Lval ^ k * Real.exp (-k * lam * D_sum E inp.loc.B d)) ≤
        Lval ^ a * (normShaOrder E d) ^ b ∧
      Lval ^ a * (normShaOrder E d) ^ b ≤
        Real.exp (b * C_ar) * (Lval ^ k * Real.exp (-k * lam * D_sum E inp.loc.B d)) := by
    intro d hd hrank Lval
    have hLne : Lval ≠ 0 := (inp.bsd.rank_zero_iff d hd).mp hrank
    have hLpos : 0 < Lval := lt_of_le_of_ne (inp.bsd.L_one_nonneg d hd) hLne.symm
    have hSpos : 0 < normShaOrder E d := by
      rw [inp.bsd.exact_bsd_rank_zero d hd hrank]
      have ht := (inp.loc.torsion_bound.choose_spec.2 d hd).1
      have hper := inp.bsd.realPeriod_pos d hd
      have htam := inp.bsd.tamagawaProd_pos d hd
      have hd_pos : (0 : ℝ) < (|d| : ℝ) := by exact_mod_cast abs_pos.mpr hd.ne_zero
      positivity
    have hlog := har d hd hrank
    have hkl : -k * lam = -b := by dsimp only [lam]; field_simp [hk_pos.ne']
    have hLk : Lval ^ a * Lval ^ b = Lval ^ k := (Real.rpow_add hLpos a b).symm
    have hS_lo : Real.exp (-C_ar) * (Lval * Real.exp (-D_sum E inp.loc.B d)) ≤ normShaOrder E d := by
      have h1 := (abs_le.mp hlog).1
      rw [← Real.exp_log hSpos, ← Real.exp_log hLpos, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hS_hi : normShaOrder E d ≤ Real.exp C_ar * (Lval * Real.exp (-D_sum E inp.loc.B d)) := by
      have h2 := (abs_le.mp hlog).2
      rw [← Real.exp_log hSpos, ← Real.exp_log hLpos, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hrpow_lo : Real.exp (-(b * C_ar)) * (Lval ^ b * Real.exp (-b * D_sum E inp.loc.B d)) ≤
        (normShaOrder E d) ^ b := by
      have h := Real.rpow_le_rpow (by positivity) hS_lo hb
      rw [Real.mul_rpow (Real.exp_pos _).le (by positivity),
        Real.mul_rpow hLpos.le (Real.exp_pos _).le,
        ← Real.exp_mul, ← Real.exp_mul] at h
      have h1 : -C_ar * b = -(b * C_ar) := by ring
      have h2 : -D_sum E inp.loc.B d * b = -b * D_sum E inp.loc.B d := by ring
      rwa [h1, h2] at h
    have hrpow_hi : (normShaOrder E d) ^ b ≤
        Real.exp (b * C_ar) * (Lval ^ b * Real.exp (-b * D_sum E inp.loc.B d)) := by
      have h := Real.rpow_le_rpow hSpos.le hS_hi hb
      rw [Real.mul_rpow (Real.exp_pos _).le (by positivity),
        Real.mul_rpow hLpos.le (Real.exp_pos _).le,
        ← Real.exp_mul, ← Real.exp_mul] at h
      have h1 : C_ar * b = b * C_ar := by ring
      have h2 : -D_sum E inp.loc.B d * b = -b * D_sum E inp.loc.B d := by ring
      rwa [h1, h2] at h
    refine ⟨hLpos, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left hrpow_lo (Real.rpow_nonneg hLpos.le a)
      rw [hkl]
      calc Real.exp (-(b * C_ar)) * (Lval ^ k * Real.exp (-b * D_sum E inp.loc.B d))
          = Lval ^ a * (Real.exp (-(b * C_ar)) * (Lval ^ b * Real.exp (-b * D_sum E inp.loc.B d))) := by
            rw [← hLk]; ring
        _ ≤ Lval ^ a * (normShaOrder E d) ^ b := this
    · have := mul_le_mul_of_nonneg_left hrpow_hi (Real.rpow_nonneg hLpos.le a)
      rw [hkl]
      calc Lval ^ a * (normShaOrder E d) ^ b
          ≤ Lval ^ a * (Real.exp (b * C_ar) * (Lval ^ b * Real.exp (-b * D_sum E inp.loc.B d))) := this
        _ = Real.exp (b * C_ar) * (Lval ^ k * Real.exp (-b * D_sum E inp.loc.B d)) := by
            rw [← hLk]; ring
  let Φ : SmoothWeight := canonicalSmoothWeight
  -- PART A: LOWER BOUND via canonical progression d₀ = 1, a = 1, κ = epsE at scale X' = X / 3
  have h1_mem : (1 : ℤ) ∈ badDiscFactors inp.loc.B := one_mem_badDiscFactors inp.loc.B inp.loc.B_prime
  obtain ⟨hepsE, hcop1, hmod1, hroot1⟩ := canonical_progression_admissible E inp.bsd inp.loc
  let N₀_1 : ℕ := Nat.lcm 8 inp.loc.N
  have hN01_eq : Nat.lcm 8 (inp.N_twist 1) = N₀_1 := by rw [inp.hN_twist_one]
  have h4_N01 : 4 ∣ N₀_1 := dvd_trans (by norm_num : 4 ∣ 8) (Nat.dvd_lcm_left 8 inp.loc.N)
  have hroot1' : ∀ d : ℤ, Int.IsFundamentalDiscr d → 0 < inp.loc.epsE * d →
      d ≡ 1 [ZMOD (Nat.lcm 8 (inp.N_twist 1) : ℤ)] → inp.rootNumber_twist 1 d = 1 := by
    intro d hd hpos hmod
    rw [inp.hroot_twist_one d hd]
    rw [hN01_eq] at hmod
    exact hroot1 d hd hpos hmod
  let rs1_raw := inp.rs15 1 h1_mem one_ne_zero inp.loc.epsE 1 hepsE (by rw [hN01_eq]; exact hcop1) hmod1 hroot1' Φ
  let rs1 : RS15ProgressionInput E inp.loc.B N₀_1 inp.loc.epsE 1 Φ (inp.Lval_twist 1) := by
    rw [twistCurve_one, hN01_eq] at rs1_raw
    exact rs1_raw
  let rh1_raw := inp.rh_twist 1 h1_mem one_ne_zero
  let rh1 : EllipticRHExplicitInput E inp.loc.B inp.loc.N (fun _ => True) (inp.Lval_twist 1) := by
    rw [twistCurve_one, inp.hN_twist_one] at rh1_raw
    exact rh1_raw
  obtain ⟨c_lo, X_lo, hclo_pos, hXlo_16, hlow⟩ :=
    local_moment_lower E inp.loc.B inp.loc.hasse_bound hcpE inp.primes N₀_1 inp.loc.epsE 1 Φ
      (fun _ => True) (inp.Lval_twist 1)
      (fun X _ d hd _ => inp.hLval_twist_nonneg 1 h1_mem d (isFundamentalDiscr_of_coprimeProg h4_N01 hmod1 hd))
      (fun X _ d hd _ => ⟨isFundamentalDiscr_of_coprimeProg h4_N01 hmod1 hd, trivial⟩)
      rs1 inp.loc.N inp.loc.hN rh1 hK
  let c_global : ℝ := Real.exp (-(b * C_ar)) * (rs1.c0 / 3) * c_lo * Real.exp (-|momentExponent E a b|)
  have hcg_pos : 0 < c_global := by have := rs1.hc0; positivity
  -- PART B: UPPER BOUND via finite family of admissible triples (d₀, κ, a) + dyadic scales + Lindelöf small part
  -- Define finite index type of admissible triples (d₀, κ, a)
  let B_max : ℝ := (8 * ∏ p ∈ inp.loc.B, (p : ℤ) : ℤ)
  have hBmax_ge1 : 1 ≤ B_max := by
    dsimp only [B_max]
    have h1 : (1 : ℤ) ≤ ∏ p ∈ inp.loc.B, (p : ℤ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast (Finset.prod_pos fun p hp => (inp.loc.B_prime p hp).pos)
    exact_mod_cast (by linarith : (1 : ℤ) ≤ 8 * ∏ p ∈ inp.loc.B, (p : ℤ))
  -- Build the finite Finset of admissible (d₀, κ, a) triples!
  let admForD0 (d₀ : ℤ) : Finset (ℤ × ℤ × ℤ) :=
    if hd₀ : d₀ ∈ badDiscFactors inp.loc.B then
      let N₀ := Nat.lcm 8 (inp.N_twist d₀)
      (({1, -1} : Finset ℤ) ×ˢ (Finset.Ico 0 (N₀ : ℤ))).filter (fun p =>
        Nat.Coprime p.2.natAbs N₀ ∧ p.2 ≡ 1 [ZMOD 4] ∧
        ∀ d' : ℤ, Int.IsFundamentalDiscr d' → 0 < p.1 * d' → d' ≡ p.2 [ZMOD (N₀ : ℤ)] →
          inp.rootNumber_twist d₀ d' = 1) |>.image (fun p => (d₀, p.1, p.2))
    else ∅
  let admSet : Finset (ℤ × ℤ × ℤ) := (badDiscFactors inp.loc.B).biUnion admForD0
  -- For EVERY triple t = (d₀, κ, a) ∈ admSet, local_moment_upper gives (C_t, X0_t)!
  have hadm_upper : ∀ t ∈ admSet,
      ∃ (C_t X0_t : ℝ), 0 < C_t ∧ 16 ≤ X0_t ∧
        ∀ X' : ℝ, X0_t ≤ X' →
          let d₀ := t.1
          let κ := t.2.1
          let a0 := t.2.2
          let N₀ := Nat.lcm 8 (inp.N_twist d₀)
          ∑ d' ∈ coprimeProgFinset N₀ κ a0 X',
            Φ.Φ ((κ : ℝ) * (d' : ℝ) / X') *
              (if 0 < inp.Lval_twist d₀ d' then
                (inp.Lval_twist d₀ d') ^ k *
                  Real.exp (-k * lam * (if hne : d₀ ≠ 0 then D_sum (E.twistCurve d₀ hne) inp.loc.B d' else 0))
              else 0) ≤
            C_t * X' * Real.exp (logLog X' * momentExponent E a b) := by
    intro t ht
    obtain ⟨d₀, hd₀_mem, ht_img⟩ := Finset.mem_biUnion.mp ht
    dsimp only [admForD0] at ht_img
    rw [dif_pos hd₀_mem] at ht_img
    obtain ⟨⟨κ, a0⟩, hka_filt, rfl⟩ := Finset.mem_image.mp ht_img
    obtain ⟨hka_prod, hcop_a, hmod_a, hroot_a⟩ := Finset.mem_filter.mp hka_filt
    have hκ : κ = 1 ∨ κ = -1 := by
      have := (Finset.mem_product.mp hka_prod).1
      simpa using this
    have hd₀_fund : Int.IsFundamentalDiscr d₀ := (Finset.mem_filter.mp hd₀_mem).2.1
    have hd₀_pf : ∀ p ∈ d₀.natAbs.primeFactors, p ∈ inp.loc.B := (Finset.mem_filter.mp hd₀_mem).2.2
    have hd₀_ne : d₀ ≠ 0 := hd₀_fund.ne_zero
    let E' := E.twistCurve d₀ hd₀_ne
    let N₀ := Nat.lcm 8 (inp.N_twist d₀)
    have h4_N0 : 4 ∣ N₀ := dvd_trans (by norm_num : 4 ∣ 8) (Nat.dvd_lcm_left 8 _)
    have hhasse' : ∀ p : ℕ, p.Prime → p ∉ inp.loc.B → |E'.ap p| ≤ 2 := by
      intro p hp hpB
      have hndvd : ¬ p ∣ d₀.natAbs := fun h =>
        hpB (hd₀_pf p (Nat.mem_primeFactors.mpr ⟨hp, h, Int.natAbs_ne_zero.mpr hd₀_ne⟩))
      rw [(twist_ap_sq_eq E inp.loc.B_contains_bad inp.loc.hN hd₀_ne hp hpB hndvd).2]
      exact inp.loc.hasse_bound p hp hpB
    have hcp' : ∀ p : ℕ, p.Prime → p ∉ inp.loc.B → E'.cp p = 1 ∨ E'.cp p = 2 ∨ E'.cp p = 4 := by
      intro p hp hpB
      have hndvd : ¬ p ∣ d₀.natAbs := fun h =>
        hpB (hd₀_pf p (Nat.mem_primeFactors.mpr ⟨hp, h, Int.natAbs_ne_zero.mpr hd₀_ne⟩))
      rw [twist_cp_eq E hd₀_ne hp hndvd]
      exact hcpE p hp hpB
    let primes' := twist_primes_input E inp.loc.hN inp.loc.B_contains_bad inp.primes hd₀_ne hd₀_pf
    let rs_t := inp.rs15 d₀ hd₀_mem hd₀_ne κ a0 hκ hcop_a hmod_a hroot_a Φ
    let rh_t := inp.rh_twist d₀ hd₀_mem hd₀_ne
    obtain ⟨C_u, X0_u, hCu_pos, hX0u_16, hup⟩ :=
      local_moment_upper E' inp.loc.B hhasse' hcp' primes' N₀ κ a0 Φ
        (fun _ => True) (inp.Lval_twist d₀)
        (fun X' _ d' hd' _ => inp.hLval_twist_nonneg d₀ hd₀_mem d' (isFundamentalDiscr_of_coprimeProg h4_N0 hmod_a hd'))
        (fun X' _ d' hd' _ => ⟨isFundamentalDiscr_of_coprimeProg h4_N0 hmod_a hd', trivial⟩)
        rs_t (inp.N_twist d₀) (inp.hN_twist_pos d₀ hd₀_mem) rh_t hK
    refine ⟨C_u * rs_t.c0, X0_u, mul_pos hCu_pos rs_t.hc0, hX0u_16, ?_⟩
    intro X' hX'
    have hX'_pos : 0 < X' := by linarith
    have h1 := hup X' hX' k lam hk_pos.le hkK hlam0 hlam1
    rw [twist_Psi_eq E hd₀_ne, hPsi_eq] at h1
    unfold progAvg at h1
    simp only [↓reduceIte, mul_one] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (mul_pos rs_t.hc0 hX'_pos).le
    rw [mul_inv_cancel_left₀ (mul_pos rs_t.hc0 hX'_pos).ne'] at hmul
    dsimp only
    simp_rw [dif_pos hd₀_ne]
    dsimp only [E', N₀] at hmul
    have hrew : rs_t.c0 * X' * (C_u * Real.exp (logLog X' * momentExponent E a b)) =
        C_u * rs_t.c0 * X' * Real.exp (logLog X' * momentExponent E a b) := by ring
    exact le_trans hmul (le_of_eq hrew)
  -- Choose uniform C_t and X0_t across the finite admSet!
  choose C_fn X0_fn hC_fn_pos hX0_fn_16 hfn_up using hadm_upper
  let C_sum_adm : ℝ := ∑ t ∈ admSet.attach, C_fn t.1 t.2
  have hCsum_nn : 0 ≤ C_sum_adm := Finset.sum_nonneg fun t _ => (hC_fn_pos t.1 t.2).le
  let X0_adm : ℝ := admSet.attach.sup' (by
    refine ⟨⟨(1, inp.loc.epsE, 1), ?_⟩, Finset.mem_attach _ _⟩
    refine Finset.mem_biUnion.mpr ⟨1, h1_mem, ?_⟩
    dsimp only [admForD0]; rw [dif_pos h1_mem]
    refine Finset.mem_image.mpr ⟨(inp.loc.epsE, 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by
      rcases hepsE with h | h <;> simp [h], Finset.mem_Ico.mpr ⟨by norm_num, by
        change (1 : ℤ) < (Nat.lcm 8 (inp.N_twist 1) : ℤ)
        have : 8 ≤ Nat.lcm 8 (inp.N_twist 1) :=
          Nat.le_of_dvd (Nat.lcm_pos (by norm_num) (inp.hN_twist_pos 1 h1_mem)) (Nat.dvd_lcm_left 8 _)
        exact_mod_cast (by omega : 1 < Nat.lcm 8 (inp.N_twist 1))⟩⟩,
      by rw [hN01_eq]; exact hcop1, hmod1, hroot1'⟩, rfl⟩) fun t => X0_fn t.1 t.2
  -- Pointwise Lindelöf for small |d| ≤ B_max * √X
  obtain ⟨X_lind, hXlind_16, hlind⟩ :=
    pointwise_lindelof_of_rh E inp.loc.B inp.loc.N inp.loc.hN inp.loc.hasse_bound
      (inp.Lval_twist 1) rh1 hk_pos
  -- Global upper constant and threshold X₀
  let C_shift : ℝ := Real.exp (Real.log 4 * |momentExponent E a b|)
  let C_big : ℝ := Real.exp (b * C_ar) * (2 * C_shift * C_sum_adm + 1)
  let C_global : ℝ := max c_global C_big
  -- Ensure √X / 2 ≥ max 256 X0_adm, X / 3 ≥ X_lo, X ≥ X_lind, and small part ≤ X * (log X)^momentExponent
  let X_small_req : ℝ := Real.exp (128 * (|momentExponent E a b| + 1) ^ 2 + 16 * Real.log (3 * B_max + 1) + 16)
  let X₀ : ℝ := max (max (max (3 * X_lo) X_lind) (max 256 (4 * (max 256 X0_adm) ^ 2))) X_small_req
  have hX0_ge3 : 3 ≤ X₀ := by
    have : 256 ≤ X₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    linarith
  refine ⟨c_global, C_global, X₀, hcg_pos, le_max_left _ _, hX0_ge3, ?_⟩
  intro X hX
  have hX256 : 256 ≤ X := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hX
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogX_rpow : Real.exp (logLog X * momentExponent E a b) = (Real.log X) ^ (momentExponent E a b) := by
    rw [Real.rpow_def_of_pos hlogX_pos]; rfl
  constructor
  · -- LOWER BOUND!
    have hX3 : X_lo ≤ X / 3 := by
      have : 3 * X_lo ≤ X := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hX
      linarith
    have hlow_X := hlow (X / 3) hX3 k lam hk_pos.le hkK hlam0 hlam1
    rw [hPsi_eq] at hlow_X
    -- Compare logLog (X / 3) with logLog X: log(X / 3) ≥ (log X) / 2 (for X ≥ 256), so logLog(X/3) ≥ logLog X - log 2 ≥ logLog X - 1
    have hH3_diff : |logLog (X / 3) - logLog X| ≤ 1 := by
      have hlog3 : Real.log 3 ≤ Real.log X / 2 := by
        have h9 : (9 : ℝ) ≤ X := by linarith
        have h := Real.log_le_log (by norm_num) h9
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow] at h; push_cast at h; linarith
      have hlogX3_ge : Real.log X / 2 ≤ Real.log (X / 3) := by
        rw [Real.log_div hX_pos.ne' (by norm_num)]; linarith
      have hlogX3_le : Real.log (X / 3) ≤ Real.log X := Real.log_le_log (by linarith) (by linarith)
      have h1 : logLog X - Real.log 2 ≤ logLog (X / 3) := by
        unfold logLog
        have := Real.log_le_log (by positivity) hlogX3_ge
        rwa [Real.log_div hlogX_pos.ne' (by norm_num)] at this
      have h2 : logLog (X / 3) ≤ logLog X := Real.log_le_log (by linarith) hlogX3_le
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        simpa using Real.log_le_log (by norm_num) this
      rw [abs_le]; constructor <;> linarith
    have hexp_H3 : Real.exp (-|momentExponent E a b|) * (Real.log X) ^ (momentExponent E a b) ≤
        Real.exp (logLog (X / 3) * momentExponent E a b) := by
      rw [← hlogX_rpow, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : |(logLog (X / 3) - logLog X) * momentExponent E a b| ≤ |momentExponent E a b| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hH3_diff
      linarith [(abs_le.mp h1).1]
    -- Relate sum over rankZeroFinset E X to sum over coprimeProgFinset N₀_1 epsE 1 (X / 3)
    have hsum_ge :
        Real.exp (-(b * C_ar)) * (rs1.c0 * (X / 3)) *
          progAvg N₀_1 inp.loc.epsE 1 Φ (rs1.c0 * (X / 3)) (X / 3) (inp.Lval_twist 1) 0
            (fun d => if 0 < inp.Lval_twist 1 d then
              (inp.Lval_twist 1 d) ^ k * Real.exp (-k * lam * D_sum E inp.loc.B d) else 0) ≤
        ∑ d ∈ rankZeroFinset E X, ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b := by
      unfold progAvg; simp only [↓reduceIte, mul_one]
      rw [mul_assoc, mul_inv_cancel_left₀ (mul_pos rs1.hc0 (by linarith : 0 < X / 3)).ne', Finset.mul_sum]
      let S_sub := (coprimeProgFinset N₀_1 inp.loc.epsE 1 (X / 3)).filter
        (fun d : ℤ => Φ.Φ ((inp.loc.epsE : ℝ) * (d : ℝ) / (X / 3)) ≠ 0 ∧ 0 < inp.Lval_twist 1 d)
      have hsub : S_sub ⊆ rankZeroFinset E X := by
        intro d hd
        obtain ⟨hd_prog, hΦ, hLpos⟩ := Finset.mem_filter.mp hd
        have hd_fund := isFundamentalDiscr_of_coprimeProg h4_N01 hmod1 hd_prog
        rw [inp.hLval_twist_one d hd_fund] at hLpos
        obtain ⟨hd_pos, hd_le⟩ := canonicalSmoothWeight_supp_le hepsE (by linarith : 0 < X / 3) hΦ
        have hd_leX : (|d| : ℝ) ≤ X := by linarith
        have hd_Icc : d ∈ Finset.Icc (-⌊X⌋) ⌊X⌋ := by
          rw [Finset.mem_Icc, ← abs_le]
          exact Int.le_floor.mpr (by exact_mod_cast hd_leX)
        have hrank : Module.rank ℤ (E.quadTwist d).toAffine.Point = 0 :=
          (inp.bsd.rank_zero_iff d hd_fund).mpr hLpos.ne'
        unfold rankZeroFinset; exact Finset.mem_filter.mpr ⟨hd_Icc, hd_fund, hd_pos, hd_leX, hrank⟩
      have hrew : ∑ d ∈ coprimeProgFinset N₀_1 inp.loc.epsE 1 (X / 3),
            Real.exp (-(b * C_ar)) * (Φ.Φ ((inp.loc.epsE : ℝ) * (d : ℝ) / (X / 3)) *
              (if 0 < inp.Lval_twist 1 d then
                (inp.Lval_twist 1 d) ^ k * Real.exp (-k * lam * D_sum E inp.loc.B d) else 0)) =
          ∑ d ∈ S_sub,
            Real.exp (-(b * C_ar)) * (Φ.Φ ((inp.loc.epsE : ℝ) * (d : ℝ) / (X / 3)) *
              (((inp.bsd.LCont d 1).re) ^ k * Real.exp (-k * lam * D_sum E inp.loc.B d))) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro d hd_prog
        have hd_fund := isFundamentalDiscr_of_coprimeProg h4_N01 hmod1 hd_prog
        have hLw := inp.hLval_twist_one d hd_fund
        by_cases h1 : Φ.Φ ((inp.loc.epsE : ℝ) * (d : ℝ) / (X / 3)) = 0 <;>
        by_cases h2 : 0 < inp.Lval_twist 1 d <;> simp [h1, h2, hLw]
      rw [hrew]
      calc ∑ d ∈ S_sub, _
          ≤ ∑ d ∈ S_sub, ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b := by
            apply Finset.sum_le_sum; intro d hd
            obtain ⟨hd_prog, hΦ, hLpos⟩ := Finset.mem_filter.mp hd
            have hd_fund := isFundamentalDiscr_of_coprimeProg h4_N01 hmod1 hd_prog
            rw [inp.hLval_twist_one d hd_fund] at hLpos
            have hrank := (inp.bsd.rank_zero_iff d hd_fund).mpr hLpos.ne'
            have hpow := (har_pow d hd_fund hrank).2.1
            have hΦ1 : Φ.Φ ((inp.loc.epsE : ℝ) * (d : ℝ) / (X / 3)) ≤ 1 := canonicalSmoothWeight_le_one _
            calc Real.exp (-(b * C_ar)) * (Φ.Φ ((inp.loc.epsE : ℝ) * (d : ℝ) / (X / 3)) *
                    (((inp.bsd.LCont d 1).re) ^ k * Real.exp (-k * lam * D_sum E inp.loc.B d)))
                ≤ Real.exp (-(b * C_ar)) * (1 * (((inp.bsd.LCont d 1).re) ^ k * Real.exp (-k * lam * D_sum E inp.loc.B d))) := by
                  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
                  exact mul_le_mul_of_nonneg_right hΦ1 (by positivity)
              _ = Real.exp (-(b * C_ar)) * (((inp.bsd.LCont d 1).re) ^ k * Real.exp (-k * lam * D_sum E inp.loc.B d)) := by ring
              _ ≤ ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b := hpow
        _ ≤ ∑ d ∈ rankZeroFinset E X, ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub; intro d hd _
            have hd_fund := (Finset.mem_filter.mp hd).2.1
            have hLnn := inp.bsd.L_one_nonneg d hd_fund
            have hSnn : 0 ≤ normShaOrder E d := by unfold normShaOrder; positivity
            exact mul_nonneg (Real.rpow_nonneg hLnn a) (Real.rpow_nonneg hSnn b)
    calc c_global * X * (Real.log X) ^ (momentExponent E a b)
        = Real.exp (-(b * C_ar)) * (rs1.c0 * (X / 3)) *
            (c_lo * (Real.exp (-|momentExponent E a b|) * (Real.log X) ^ (momentExponent E a b))) := by
          dsimp only [c_global]; ring
      _ ≤ Real.exp (-(b * C_ar)) * (rs1.c0 * (X / 3)) *
            (c_lo * Real.exp (logLog (X / 3) * momentExponent E a b)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_H3 hclo_pos.le) (by have := rs1.hc0; positivity)
      _ ≤ Real.exp (-(b * C_ar)) * (rs1.c0 * (X / 3)) *
            progAvg N₀_1 inp.loc.epsE 1 Φ (rs1.c0 * (X / 3)) (X / 3) (inp.Lval_twist 1) 0 _ :=
          mul_le_mul_of_nonneg_left hlow_X (by have := rs1.hc0; positivity)
      _ ≤ ∑ d ∈ rankZeroFinset E X, ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b := hsum_ge
  · -- UPPER BOUND!
    -- Split rankZeroFinset E X into small (|d| ≤ B_max * √X) and large (B_max * √X < |d| ≤ X)
    let R_sm := (rankZeroFinset E X).filter fun d : ℤ => (|d| : ℝ) ≤ B_max * Real.sqrt X
    let R_lg := (rankZeroFinset E X).filter fun d : ℤ => ¬ (|d| : ℝ) ≤ B_max * Real.sqrt X
    have hsplit_R : ∑ d ∈ rankZeroFinset E X, ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b =
        (∑ d ∈ R_sm, ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b) +
        (∑ d ∈ R_lg, ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit_R]
    -- Part 1: Small |d| ≤ B_max * √X via pointwise Lindelöf!
    have hsm_bd : ∑ d ∈ R_sm, ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b ≤
        Real.exp (b * C_ar) * X * (Real.log X) ^ (momentExponent E a b) := by
      have hXl : X_lind ≤ X := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hX
      have hterm : ∀ d ∈ R_sm,
          ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b ≤ Real.exp (b * C_ar) * X ^ (1 / 4 : ℝ) := by
        intro d hd
        have hd_R := (Finset.mem_filter.mp hd).1
        obtain ⟨_, hd_fund, _, hd_leX, hrank⟩ := Finset.mem_filter.mp hd_R
        obtain ⟨hLpos, _, hpow_hi⟩ := har_pow d hd_fund hrank
        have hDnn : 0 ≤ D_sum E inp.loc.B d := by
          unfold D_sum; apply Finset.sum_nonneg; intro p hp
          have hpr := (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).1
          have hpB := (Finset.mem_sdiff.mp hp).2
          rcases hcpE p hpr hpB with h | h | h <;> rw [h] <;> exact Real.log_nonneg (by norm_num)
        have hexp1 : Real.exp (-k * lam * D_sum E inp.loc.B d) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have : 0 ≤ k * lam * D_sum E inp.loc.B d := (by positivity); linarith)
        have hlind_d : ((inp.bsd.LCont d 1).re) ^ k ≤ X ^ (1 / 4 : ℝ) := by
          have h := hlind X hXl d hd_fund hd_leX (by rwa [inp.hLval_twist_one d hd_fund])
          rwa [inp.hLval_twist_one d hd_fund] at h
        calc ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b
            ≤ Real.exp (b * C_ar) * (((inp.bsd.LCont d 1).re) ^ k * Real.exp (-k * lam * D_sum E inp.loc.B d)) := hpow_hi
          _ ≤ Real.exp (b * C_ar) * (((inp.bsd.LCont d 1).re) ^ k * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp1 (by positivity)) (Real.exp_pos _).le
          _ ≤ Real.exp (b * C_ar) * X ^ (1 / 4 : ℝ) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hlind_d (Real.exp_pos _).le
      have hcard_sm : (R_sm.card : ℝ) ≤ 3 * B_max * Real.sqrt X := by
        let M_sm : ℤ := ⌊B_max * Real.sqrt X⌋
        have hsub : R_sm ⊆ Finset.Icc (-M_sm) M_sm := fun d hd => by
          rw [Finset.mem_Icc, ← abs_le]
          exact Int.le_floor.mpr (by exact_mod_cast (Finset.mem_filter.mp hd).2)
        have hM_nn : 0 ≤ M_sm := Int.floor_nonneg.mpr (by positivity)
        have hc : R_sm.card ≤ (2 * M_sm + 1).toNat := by
          have := Finset.card_le_card hsub
          rw [Int.card_Icc] at this; convert this using 2; omega
        have hcR : (R_sm.card : ℝ) ≤ 2 * (M_sm : ℝ) + 1 := by
          have h1 : ((R_sm.card : ℕ) : ℝ) ≤ (((2 * M_sm + 1).toNat : ℕ) : ℝ) := by exact_mod_cast hc
          have h2 : (((2 * M_sm + 1).toNat : ℕ) : ℝ) = ((2 * M_sm + 1 : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (by omega)
          rw [h2] at h1; push_cast at h1; exact h1
        have hMle : (M_sm : ℝ) ≤ B_max * Real.sqrt X := Int.floor_le _
        have hsqX1 : 1 ≤ Real.sqrt X := by rw [Real.le_sqrt (by norm_num) hX_pos.le]; linarith
        nlinarith
      have hsm_crush : 3 * B_max * Real.sqrt X * X ^ (1 / 4 : ℝ) ≤ X * (Real.log X) ^ (momentExponent E a b) := by
        have h1 : Real.sqrt X * X ^ (1 / 4 : ℝ) = X * X ^ (-(1 / 4 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX_pos, ← Real.rpow_one_add' hX_pos.le (by norm_num)]; norm_num
        rw [mul_assoc, h1, ← mul_assoc, mul_comm (3 * B_max) X, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hX_pos.le
        -- Show (3 * B_max) * X^(-1/4) ≤ (log X)^momentExponent
        have hlogX_big : 128 * (|momentExponent E a b| + 1) ^ 2 + 16 * Real.log (3 * B_max + 1) + 16 ≤ Real.log X := by
          have h := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hX)
          simpa using h
        have h3B : 3 * B_max ≤ Real.exp (Real.log (3 * B_max + 1)) := by
          rw [Real.exp_log (by positivity)]; linarith
        have h1_rhs : Real.exp (-|momentExponent E a b| * Real.log (Real.log X)) ≤
            (Real.log X) ^ (momentExponent E a b) := by
          rw [Real.rpow_def_of_pos hlogX_pos]
          apply Real.exp_le_exp.mpr
          have hll_nn : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by
            have h16 : (16 : ℝ) ≤ Real.log X := by
              have h1 : 0 ≤ Real.log (3 * B_max + 1) := Real.log_nonneg (by linarith)
              nlinarith only [hlogX_big, h1, sq_nonneg (|momentExponent E a b| + 1)]
            linarith [Real.exp_one_lt_d9])
          have := mul_le_mul_of_nonneg_right (neg_abs_le (momentExponent E a b)) hll_nn
          linarith
        have hneeded : Real.log (3 * B_max + 1) + |momentExponent E a b| * Real.log (Real.log X) ≤ Real.log X / 4 := by
          let M : ℝ := 8 * (|momentExponent E a b| + 1)
          have hM_pos : 0 < M := by positivity
          have hlog_M : Real.log (Real.log X) ≤ Real.log X / M + M := by
            have heq : Real.log (Real.log X) = Real.log (Real.log X / M) + Real.log M := by
              rw [← Real.log_mul (by positivity) hM_pos.ne', div_mul_cancel₀ _ hM_pos.ne']
            have h1 := Real.log_le_sub_one_of_pos (div_pos hlogX_pos hM_pos)
            have h2 := Real.log_le_sub_one_of_pos hM_pos
            linarith
          have hm_nn : 0 ≤ |momentExponent E a b| := abs_nonneg _
          have hmul := mul_le_mul_of_nonneg_left hlog_M hm_nn
          have hfrac : |momentExponent E a b| * (Real.log X / M) ≤ Real.log X / 8 := by
            have h1 : |momentExponent E a b| / M ≤ 1 / 8 := by
              dsimp only [M]; rw [div_le_div_iff₀ hM_pos (by norm_num)]; linarith
            calc |momentExponent E a b| * (Real.log X / M) = (|momentExponent E a b| / M) * Real.log X := by ring
              _ ≤ (1 / 8) * Real.log X := mul_le_mul_of_nonneg_right h1 hlogX_pos.le
              _ = Real.log X / 8 := by ring
          have hmM : |momentExponent E a b| * M ≤ 8 * (|momentExponent E a b| + 1) ^ 2 := by
            dsimp only [M]; nlinarith only [hm_nn]
          rw [mul_add] at hmul
          have hlogB_nn : 0 ≤ Real.log (3 * B_max + 1) := Real.log_nonneg (by linarith)
          linarith only [hmul, hfrac, hmM, hlogX_big, hlogB_nn, sq_nonneg (|momentExponent E a b| + 1)]
        rw [Real.rpow_def_of_pos hX_pos]
        calc 3 * B_max * Real.exp (Real.log X * -(1 / 4 : ℝ))
            ≤ Real.exp (Real.log (3 * B_max + 1)) * Real.exp (Real.log X * -(1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_right h3B (Real.exp_pos _).le
          _ = Real.exp (Real.log (3 * B_max + 1) - Real.log X / 4) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-|momentExponent E a b| * Real.log (Real.log X)) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ (Real.log X) ^ (momentExponent E a b) := h1_rhs
      calc ∑ d ∈ R_sm, ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b
          ≤ ∑ _d ∈ R_sm, (Real.exp (b * C_ar) * X ^ (1 / 4 : ℝ)) := Finset.sum_le_sum hterm
        _ = (R_sm.card : ℝ) * (Real.exp (b * C_ar) * X ^ (1 / 4 : ℝ)) := by simp
        _ ≤ (3 * B_max * Real.sqrt X) * (Real.exp (b * C_ar) * X ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_sm (by positivity)
        _ = Real.exp (b * C_ar) * (3 * B_max * Real.sqrt X * X ^ (1 / 4 : ℝ)) := by ring
        _ ≤ Real.exp (b * C_ar) * (X * (Real.log X) ^ (momentExponent E a b)) :=
            mul_le_mul_of_nonneg_left hsm_crush (Real.exp_pos _).le
        _ = Real.exp (b * C_ar) * X * (Real.log X) ^ (momentExponent E a b) := by ring
    -- Part 2: Large B_max * √X < |d| ≤ X covered by admSet × dyadic scales!
    have hlg_bd : ∑ d ∈ R_lg, ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b ≤
        Real.exp (b * C_ar) * (2 * C_shift * C_sum_adm) * X * (Real.log X) ^ (momentExponent E a b) := by
      let K_lo : ℕ := ⌊Real.log (Real.sqrt X) / Real.log 2⌋₊
      let K_hi : ℕ := ⌊Real.log X / Real.log 2⌋₊
      -- Helper inner summand for (t, ks, d')
      let F_in (t : { x // x ∈ admSet }) (ks : ℕ) (d' : ℤ) : ℝ :=
        Φ.Φ ((t.1.2.1 : ℝ) * (d' : ℝ) / (2 : ℝ) ^ ks) *
          (if 0 < inp.Lval_twist t.1.1 d' then
            (inp.Lval_twist t.1.1 d') ^ k *
              Real.exp (-k * lam * (if hne : t.1.1 ≠ 0 then D_sum (E.twistCurve t.1.1 hne) inp.loc.B d' else 0))
          else 0)
      have hFin_nn : ∀ t ks d', 0 ≤ F_in t ks d' := fun t ks d' => by
        dsimp only [F_in]
        apply mul_nonneg (Φ.nonneg _)
        split_ifs <;> positivity
      -- Pointwise covering: every d ∈ R_lg is bounded by exp(b C_ar) * ∑_t ∑_ks ∑_{d'} (if d = d₀ * d' then F_in else 0)
      have hpt_cover : ∀ d ∈ R_lg,
          ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b ≤
            Real.exp (b * C_ar) *
              ∑ t ∈ admSet.attach, ∑ ks ∈ Finset.Icc K_lo K_hi,
                ∑ d' ∈ coprimeProgFinset (Nat.lcm 8 (inp.N_twist t.1.1)) t.1.2.1 t.1.2.2 ((2 : ℝ) ^ ks),
                  if d = t.1.1 * d' then F_in t ks d' else 0 := by
        intro d hd
        obtain ⟨hd_R, hd_gt⟩ := Finset.mem_filter.mp hd
        push Not at hd_gt
        obtain ⟨_, hd_fund, hd_abs_pos, hd_leX, hrank⟩ := Finset.mem_filter.mp hd_R
        obtain ⟨hLpos, _, hpow_hi⟩ := har_pow d hd_fund hrank
        obtain ⟨d₀, d', hd₀_ne, hd_eq, hd₀_mem, hd'_fund, hd'_mod4, hd'_copB, hD_eq⟩ :=
          fundamentalDiscr_decompose E inp.loc.B_prime h2B hd_fund
        let N₀ : ℕ := Nat.lcm 8 (inp.N_twist d₀)
        have hN0_pos : 0 < N₀ := Nat.lcm_pos (by norm_num) (inp.hN_twist_pos d₀ hd₀_mem)
        have h4_N0 : 4 ∣ N₀ := dvd_trans (by norm_num : 4 ∣ 8) (Nat.dvd_lcm_left 8 _)
        let κ : ℤ := if 0 < d' then 1 else -1
        let a0 : ℤ := d' % (N₀ : ℤ)
        have hκ : κ = 1 ∨ κ = -1 := by dsimp only [κ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hd'_ne : d' ≠ 0 := hd'_fund.ne_zero
        have hκd'_pos : 0 < κ * d' := by dsimp only [κ]; split_ifs with h <;> omega
        have hκd'_eq : (|d'| : ℝ) = (κ : ℝ) * (d' : ℝ) := by
          dsimp only [κ]; split_ifs with h
          · have hR : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast h
            rw [abs_of_pos hR]; simp
          · have hlt : d' < 0 := by omega
            have hR : (d' : ℝ) < 0 := by exact_mod_cast hlt
            rw [abs_of_neg hR]; simp
        have hd'_mod_a0 : d' ≡ a0 [ZMOD (N₀ : ℤ)] := (Int.mod_modEq d' (N₀ : ℤ)).symm
        have ha0_Ico : a0 ∈ Finset.Ico 0 (N₀ : ℤ) :=
          Finset.mem_Ico.mpr ⟨Int.emod_nonneg d' (by exact_mod_cast hN0_pos.ne'),
            Int.emod_lt_of_pos d' (by exact_mod_cast hN0_pos)⟩
        have ha0_mod4 : a0 ≡ 1 [ZMOD 4] :=
          (Int.ModEq.of_dvd (by exact_mod_cast h4_N0 : (4 : ℤ) ∣ (N₀ : ℤ)) hd'_mod_a0.symm).trans hd'_mod4
        have ha0_cop : Nat.Coprime a0.natAbs N₀ := by
          apply Nat.coprime_of_dvd; intro p hp hpa hpN
          have hpB : p ∈ inp.loc.B := by
            have hmul_dvd : p ∣ 8 * inp.N_twist d₀ :=
              dvd_trans hpN (Nat.lcm_dvd (dvd_mul_right 8 _) (dvd_mul_left _ 8))
            rcases hp.dvd_mul.mp hmul_dvd with h8 | hNt
            · have hp2 : p = 2 := by
                have := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h8)
                exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
              exact hp2 ▸ h2B
            · exact inp.hN_twist_B d₀ hd₀_mem p hp hNt
          have hpz : (p : ℤ) ∣ (N₀ : ℤ) := by exact_mod_cast hpN
          have hsub : (p : ℤ) ∣ d' - a0 := hpz.trans (Int.modEq_iff_dvd.mp hd'_mod_a0.symm)
          have hpaz : (p : ℤ) ∣ a0 := Int.natCast_dvd.mpr hpa
          have hpd'z : (p : ℤ) ∣ d' := by have := dvd_add hsub hpaz; simpa using this
          exact hd'_copB p hpB (Int.natCast_dvd.mp hpd'z)
        have hd'_cop_2Nt : Nat.Coprime d'.natAbs (2 * inp.N_twist d₀) := by
          apply Nat.coprime_of_dvd; intro p hp hpd hp2N
          rcases hp.dvd_mul.mp hp2N with h2 | hNt
          · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
            exact hd'_copB 2 h2B (hp2 ▸ hpd)
          · exact hd'_copB p (inp.hN_twist_B d₀ hd₀_mem p hp hNt) hpd
        have hroot_a0 : ∀ x : ℤ, Int.IsFundamentalDiscr x → 0 < κ * x → x ≡ a0 [ZMOD (N₀ : ℤ)] →
            inp.rootNumber_twist d₀ x = 1 := by
          intro x hx hκx hxmod
          obtain ⟨eps_d0, _, heps_fn⟩ := inp.twist_rootNumber d₀ hd₀_mem
          have hroot_d : inp.rootNumber_twist d₀ d' = 1 := by
            rw [inp.hroot_twist_eq d₀ hd₀_mem d' hd'_fund hd'_copB, ← hd_eq]
            exact inp.bsd.pos_imp_rootNumber d hd_fund hLpos
          have hx_cop_N0 : Nat.Coprime x.natAbs N₀ := by
            apply Nat.coprime_of_dvd; intro p hp hpx hpN
            have hpz : (p : ℤ) ∣ (N₀ : ℤ) := by exact_mod_cast hpN
            have hsub : (p : ℤ) ∣ x - a0 := hpz.trans (Int.modEq_iff_dvd.mp hxmod.symm)
            have hpxz : (p : ℤ) ∣ x := Int.natCast_dvd.mpr hpx
            have hpaz : (p : ℤ) ∣ a0 := by have := dvd_sub hpxz hsub; simpa using this
            exact hp.not_dvd_one (Nat.dvd_gcd (Int.natCast_dvd.mp hpaz) hpN |>.trans (by rw [ha0_cop]))
          have hx_cop_2Nt : Nat.Coprime x.natAbs (2 * inp.N_twist d₀) := by
            have h2Nt_dvd : 2 * inp.N_twist d₀ ∣ 8 * inp.N_twist d₀ :=
              mul_dvd_mul_right (by norm_num) _
            apply Nat.coprime_of_dvd; intro p hp hpx hp2N
            rcases hp.dvd_mul.mp hp2N with h2 | hNt
            · exact hp.not_dvd_one (Nat.dvd_gcd hpx (dvd_trans (dvd_trans h2 (by norm_num : 2 ∣ 8)) (Nat.dvd_lcm_left 8 _)) |>.trans (by rw [hx_cop_N0]))
            · exact hp.not_dvd_one (Nat.dvd_gcd hpx (dvd_trans hNt (Nat.dvd_lcm_right 8 _)) |>.trans (by rw [hx_cop_N0]))
          have hsgn : (if x < 0 then (-1 : ℤ) else 1) = (if d' < 0 then -1 else 1) := by
            dsimp only [κ] at hκx; split_ifs at hκx ⊢ <;> omega
          have hxd'_mod : x ≡ d' [ZMOD (N₀ : ℤ)] := hxmod.trans hd'_mod_a0.symm
          have hkron : kroneckerNat x (inp.N_twist d₀) = kroneckerNat d' (inp.N_twist d₀) :=
            kroneckerNat_modEq hxd'_mod
          rw [heps_fn x hx hx_cop_2Nt, hsgn, hkron, ← heps_fn d' hd'_fund hd'_cop_2Nt, hroot_d]
        have ht_mem : (d₀, κ, a0) ∈ admSet := by
          refine Finset.mem_biUnion.mpr ⟨d₀, hd₀_mem, ?_⟩
          dsimp only [admForD0]; rw [dif_pos hd₀_mem]
          refine Finset.mem_image.mpr ⟨(κ, a0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by
            rcases hκ with h | h <;> simp [h], ha0_Ico⟩, ha0_cop, ha0_mod4, hroot_a0⟩, rfl⟩
        -- Bound √X < |d'| ≤ X
        have hd0_le_B : (|d₀| : ℝ) ≤ B_max := by
          have hmem_Icc := (Finset.mem_filter.mp hd₀_mem).1
          have habs : |d₀| ≤ 8 * ∏ p ∈ inp.loc.B, (p : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hmem_Icc)
          dsimp only [B_max]; exact_mod_cast habs
        have hd0_ge1 : (1 : ℝ) ≤ (|d₀| : ℝ) := by exact_mod_cast Int.one_le_abs hd₀_ne
        have habs_mul : (|d| : ℝ) = (|d₀| : ℝ) * (|d'| : ℝ) := by
          rw [hd_eq]; push_cast; exact abs_mul _ _
        have hd'_gt_sqX : Real.sqrt X < (|d'| : ℝ) := by
          by_contra hle; push Not at hle
          have : (|d| : ℝ) ≤ B_max * Real.sqrt X := by
            rw [habs_mul]; exact mul_le_mul hd0_le_B hle (by positivity) (by linarith)
          linarith
        have hd'_leX : (|d'| : ℝ) ≤ X := by
          have : (|d'| : ℝ) ≤ (|d₀| : ℝ) * (|d'| : ℝ) := le_mul_of_one_le_left (by positivity) hd0_ge1
          linarith
        obtain ⟨ks, hks_mem, h2k_lo, h2k_hi⟩ := dyadic_scale_cover (by linarith) hd'_gt_sqX hd'_leX
        have hX'_pos : (0 : ℝ) < (2 : ℝ) ^ ks := by positivity
        have hd'_prog : d' ∈ coprimeProgFinset N₀ κ a0 ((2 : ℝ) ^ ks) := by
          unfold coprimeProgFinset; rw [Finset.mem_filter]
          refine ⟨Finset.mem_Icc.mpr (abs_le.mp (Int.le_floor.mpr (by exact_mod_cast (by linarith : (|d'| : ℝ) ≤ 3 * (2 : ℝ) ^ ks)))),
            hκd'_pos, hd'_mod_a0, squarefree_of_isFundamentalDiscr_mod4 hd'_fund hd'_mod4⟩
        have hΦ1 : Φ.Φ ((κ : ℝ) * (d' : ℝ) / (2 : ℝ) ^ ks) = 1 := by
          apply Φ.eq_one_on
          rw [← hκd'_eq]
          exact ⟨(le_div_iff₀ hX'_pos).mpr (by linarith), (div_le_iff₀ hX'_pos).mpr (by linarith)⟩
        -- Single term ≤ triple sum by single_le_triple_sum!
        let t0 : { x // x ∈ admSet } := ⟨(d₀, κ, a0), ht_mem⟩
        have hsingle : F_in t0 ks d' ≤
            ∑ t ∈ admSet.attach, ∑ ks' ∈ Finset.Icc K_lo K_hi,
              ∑ x ∈ coprimeProgFinset (Nat.lcm 8 (inp.N_twist t.1.1)) t.1.2.1 t.1.2.2 ((2 : ℝ) ^ ks'),
                if d = t.1.1 * x then F_in t ks' x else 0 := by
          have htri := single_le_triple_sum (s := admSet.attach) (K_lo := K_lo) (K_hi := K_hi)
            (fun t ks' => coprimeProgFinset (Nat.lcm 8 (inp.N_twist t.1.1)) t.1.2.1 t.1.2.2 ((2 : ℝ) ^ ks'))
            (fun t ks' x => if d = t.1.1 * x then F_in t ks' x else 0)
            (fun t ks' x => by split_ifs <;> [exact hFin_nn t ks' x; rfl])
            (Finset.mem_attach admSet t0) hks_mem hd'_prog
          rwa [if_pos hd_eq] at htri
        have hval_eq : F_in t0 ks d' =
            ((inp.bsd.LCont d 1).re) ^ k * Real.exp (-k * lam * D_sum E inp.loc.B d) := by
          dsimp only [F_in, t0]
          rw [hΦ1, one_mul, inp.hLval_twist_eq d₀ hd₀_mem d' hd'_fund hd'_copB,
            ← hd_eq, if_pos hLpos, dif_pos hd₀_ne, ← hD_eq]
        rw [← hval_eq] at hpow_hi
        exact le_trans hpow_hi (mul_le_mul_of_nonneg_left hsingle (Real.exp_pos _).le)
      -- Sum over d ∈ R_lg and swap sums!
      have hswap :
          ∑ d ∈ R_lg, ∑ t ∈ admSet.attach, ∑ ks ∈ Finset.Icc K_lo K_hi,
            ∑ d' ∈ coprimeProgFinset (Nat.lcm 8 (inp.N_twist t.1.1)) t.1.2.1 t.1.2.2 ((2 : ℝ) ^ ks),
              (if d = t.1.1 * d' then F_in t ks d' else 0) ≤
          ∑ t ∈ admSet.attach, ∑ ks ∈ Finset.Icc K_lo K_hi,
            ∑ d' ∈ coprimeProgFinset (Nat.lcm 8 (inp.N_twist t.1.1)) t.1.2.1 t.1.2.2 ((2 : ℝ) ^ ks),
              F_in t ks d' := by
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum; intro t _
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum; intro ks _
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum; intro d' _
        rw [Finset.sum_ite_eq']
        split_ifs
        · exact le_rfl
        · exact hFin_nn t ks d'
      -- Apply hfn_up at each (t, ks)!
      have hX_sq2 : max 256 X0_adm ≤ Real.sqrt X / 2 := by
        have h1 : 4 * (max 256 X0_adm) ^ 2 ≤ X :=
          le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hX
        have h2 : (2 * max 256 X0_adm) ^ 2 ≤ X := by linarith
        have h3 := Real.sqrt_le_sqrt h2
        rw [Real.sqrt_sq (by positivity)] at h3; linarith
      have hbound_t : ∀ t ∈ admSet.attach,
          ∑ ks ∈ Finset.Icc K_lo K_hi,
            ∑ d' ∈ coprimeProgFinset (Nat.lcm 8 (inp.N_twist t.1.1)) t.1.2.1 t.1.2.2 ((2 : ℝ) ^ ks),
              F_in t ks d' ≤
          2 * C_shift * C_fn t.1 t.2 * X * (Real.log X) ^ (momentExponent E a b) := by
        intro t ht
        have hX0_t_le : X0_fn t.1 t.2 ≤ X0_adm := Finset.le_sup' (fun s : { x // x ∈ admSet } => X0_fn s.1 s.2) ht
        calc ∑ ks ∈ Finset.Icc K_lo K_hi, _
            ≤ ∑ ks ∈ Finset.Icc K_lo K_hi,
                C_fn t.1 t.2 * (2 : ℝ) ^ ks * (C_shift * (Real.log X) ^ (momentExponent E a b)) := by
              apply Finset.sum_le_sum; intro ks hks
              obtain ⟨hks_lo, hks_hi⟩ := Finset.mem_Icc.mp hks
              obtain ⟨h2k_ge, _, hH_lo, hH_hi⟩ := dyadic_logLog_diff hX256 hks_lo hks_hi
              have hX'_ge : X0_fn t.1 t.2 ≤ (2 : ℝ) ^ ks :=
                le_trans hX0_t_le (le_trans (le_max_right 256 X0_adm) (le_trans hX_sq2 h2k_ge))
              have hup := hfn_up t.1 t.2 ((2 : ℝ) ^ ks) hX'_ge
              have hexp_shift : Real.exp (logLog ((2 : ℝ) ^ ks) * momentExponent E a b) ≤
                  C_shift * (Real.log X) ^ (momentExponent E a b) := by
                rw [← hlogX_rpow]; dsimp only [C_shift]; rw [← Real.exp_add]
                apply Real.exp_le_exp.mpr
                have hdiff_abs : |logLog ((2 : ℝ) ^ ks) - logLog X| ≤ Real.log 4 := by
                  rw [abs_le]; constructor <;> linarith
                have hmul_abs : |(logLog ((2 : ℝ) ^ ks) - logLog X) * momentExponent E a b| ≤
                    Real.log 4 * |momentExponent E a b| := by
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_right hdiff_abs (abs_nonneg _)
                linarith [(abs_le.mp hmul_abs).2]
              exact le_trans hup (mul_le_mul_of_nonneg_left hexp_shift (by have := hC_fn_pos t.1 t.2; positivity))
          _ = C_shift * C_fn t.1 t.2 * (Real.log X) ^ (momentExponent E a b) *
                ∑ ks ∈ Finset.Icc K_lo K_hi, (2 : ℝ) ^ ks := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ks _; ring
          _ ≤ C_shift * C_fn t.1 t.2 * (Real.log X) ^ (momentExponent E a b) * (2 * X) :=
              mul_le_mul_of_nonneg_left (sum_two_pow_dyadic_le (by linarith) K_lo)
                (by have := hC_fn_pos t.1 t.2; positivity)
          _ = 2 * C_shift * C_fn t.1 t.2 * X * (Real.log X) ^ (momentExponent E a b) := by ring
      calc ∑ d ∈ R_lg, ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b
          ≤ ∑ d ∈ R_lg, (Real.exp (b * C_ar) *
              ∑ t ∈ admSet.attach, ∑ ks ∈ Finset.Icc K_lo K_hi,
                ∑ d' ∈ coprimeProgFinset (Nat.lcm 8 (inp.N_twist t.1.1)) t.1.2.1 t.1.2.2 ((2 : ℝ) ^ ks),
                  if d = t.1.1 * d' then F_in t ks d' else 0) := Finset.sum_le_sum hpt_cover
        _ = Real.exp (b * C_ar) * ∑ d ∈ R_lg, ∑ t ∈ admSet.attach, ∑ ks ∈ Finset.Icc K_lo K_hi,
              ∑ d' ∈ coprimeProgFinset (Nat.lcm 8 (inp.N_twist t.1.1)) t.1.2.1 t.1.2.2 ((2 : ℝ) ^ ks),
                if d = t.1.1 * d' then F_in t ks d' else 0 := (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp (b * C_ar) * ∑ t ∈ admSet.attach, ∑ ks ∈ Finset.Icc K_lo K_hi,
              ∑ d' ∈ coprimeProgFinset (Nat.lcm 8 (inp.N_twist t.1.1)) t.1.2.1 t.1.2.2 ((2 : ℝ) ^ ks),
                F_in t ks d' := mul_le_mul_of_nonneg_left hswap (Real.exp_pos _).le
        _ ≤ Real.exp (b * C_ar) * ∑ t ∈ admSet.attach,
              (2 * C_shift * C_fn t.1 t.2 * X * (Real.log X) ^ (momentExponent E a b)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound_t) (Real.exp_pos _).le
        _ = Real.exp (b * C_ar) * (2 * C_shift * C_sum_adm) * X * (Real.log X) ^ (momentExponent E a b) := by
            dsimp only [C_sum_adm]; simp only [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro t _; ring
    have hbig_le : C_big * X * (Real.log X) ^ (momentExponent E a b) ≤
        C_global * X * (Real.log X) ^ (momentExponent E a b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hX_pos.le)
        (Real.rpow_nonneg hlogX_pos.le _)
    have hsum_eq : Real.exp (b * C_ar) * X * (Real.log X) ^ (momentExponent E a b) +
        Real.exp (b * C_ar) * (2 * C_shift * C_sum_adm) * X * (Real.log X) ^ (momentExponent E a b) =
        C_big * X * (Real.log X) ^ (momentExponent E a b) := by dsimp only [C_big]; ring
    linarith

/-! ## 3. Proof of Theorem 1.2 (`thm_1_2_upper_tails_proof`) -/

set_option maxHeartbeats 800000 in
/-- **Theorem 1.2 (Upper tails).** -/
theorem thm_1_2_upper_tails_proof (E : ShortEllipticCurve) (inp : Paper207CitedInputs E)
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
  let K : ℝ := max 1 A
  have hK : 1 ≤ K := le_max_left 1 A
  have hAK : A ≤ K := le_max_right 1 A
  have h2B : 2 ∈ inp.loc.B :=
    inp.loc.B_contains_bad 2 Nat.prime_two
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) inp.loc.N) _)
  have hcpE : ∀ p : ℕ, p.Prime → p ∉ inp.loc.B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4 :=
    fun p hp hpB => cp_values_of_not_mem_B E inp.loc.hN inp.loc.B_contains_bad hp hpB
  obtain ⟨C_ar, hCar_nn, har⟩ := eq_ar_log_Sd E inp.bsd inp.loc
  -- σ_λ ≥ 1, so c₀ = 1 / (2 * σ_λ) > 0
  have hsigSq_ge1 : 1 ≤ sigmaSqLambda E lam := by
    have h := (psi_calculus_proof E hlam0 hlam1).2.2.2.2.1
    rw [← h]; exact (psi_calculus_proof E hlam0 hlam1).2.2.2.2.2.1 0
  have hsig_pos : 0 < sigmaLambda E lam := Real.sqrt_pos.mpr (by linarith)
  let c₀ : ℝ := 1 / (2 * sigmaLambda E lam)
  have hc0_pos : 0 < c₀ := by positivity
  let Q_bd : ℝ := C_ar + Real.log 4 * (K + 4) + 5
  have hQ_nn : 0 ≤ Q_bd := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num); positivity
  -- Helper: on rank-zero d, |YLambda L_d S_d lam - (log L_d - lam D(d))| ≤ C_ar
  have hY_diff : ∀ d : ℤ, Int.IsFundamentalDiscr d →
      Module.rank ℤ (E.quadTwist d).toAffine.Point = 0 →
      0 < (inp.bsd.LCont d 1).re ∧
      |YLambda (inp.bsd.LCont d 1).re (normShaOrder E d) lam -
        (Real.log (inp.bsd.LCont d 1).re - lam * D_sum E inp.loc.B d)| ≤ C_ar := by
    intro d hd hrank
    have hLne : (inp.bsd.LCont d 1).re ≠ 0 := (inp.bsd.rank_zero_iff d hd).mp hrank
    have hLpos : 0 < (inp.bsd.LCont d 1).re := lt_of_le_of_ne (inp.bsd.L_one_nonneg d hd) hLne.symm
    refine ⟨hLpos, ?_⟩
    have h1 := har d hd hrank
    have hrew : YLambda (inp.bsd.LCont d 1).re (normShaOrder E d) lam -
        (Real.log (inp.bsd.LCont d 1).re - lam * D_sum E inp.loc.B d) =
        lam * (Real.log (normShaOrder E d) - (Real.log (inp.bsd.LCont d 1).re - D_sum E inp.loc.B d)) := by
      unfold YLambda; ring
    rw [hrew, abs_mul, abs_of_nonneg hlam0]
    exact le_trans (mul_le_mul_of_nonneg_left h1 hlam0) (by nlinarith only [hlam1, hCar_nn])
  let Φ : SmoothWeight := canonicalSmoothWeight
  -- PART A: LOWER BOUND via canonical progression d₀ = 1, κ = epsE, a = 1 at scale X' = X / 3
  have h1_mem : (1 : ℤ) ∈ badDiscFactors inp.loc.B := one_mem_badDiscFactors inp.loc.B inp.loc.B_prime
  obtain ⟨hepsE, hcop1, hmod1, hroot1⟩ := canonical_progression_admissible E inp.bsd inp.loc
  let N₀_1 : ℕ := Nat.lcm 8 inp.loc.N
  have hN01_eq : Nat.lcm 8 (inp.N_twist 1) = N₀_1 := by rw [inp.hN_twist_one]
  have h4_N01 : 4 ∣ N₀_1 := dvd_trans (by norm_num : 4 ∣ 8) (Nat.dvd_lcm_left 8 inp.loc.N)
  have hroot1' : ∀ d : ℤ, Int.IsFundamentalDiscr d → 0 < inp.loc.epsE * d →
      d ≡ 1 [ZMOD (Nat.lcm 8 (inp.N_twist 1) : ℤ)] → inp.rootNumber_twist 1 d = 1 := by
    intro d hd hpos hmod
    rw [inp.hroot_twist_one d hd]
    rw [hN01_eq] at hmod
    exact hroot1 d hd hpos hmod
  let rs1_raw := inp.rs15 1 h1_mem one_ne_zero inp.loc.epsE 1 hepsE (by rw [hN01_eq]; exact hcop1) hmod1 hroot1' Φ
  let rs1 : RS15ProgressionInput E inp.loc.B N₀_1 inp.loc.epsE 1 Φ (inp.Lval_twist 1) := by
    rw [twistCurve_one, hN01_eq] at rs1_raw
    exact rs1_raw
  let rh1_raw := inp.rh_twist 1 h1_mem one_ne_zero
  let rh1 : EllipticRHExplicitInput E inp.loc.B inp.loc.N (fun _ => True) (inp.Lval_twist 1) := by
    rw [twistCurve_one, inp.hN_twist_one] at rh1_raw
    exact rh1_raw
  obtain ⟨c_lo, X_lo, hclo_pos, hXlo_16, hlow⟩ :=
    local_tail_lower E inp.loc.B inp.loc.hasse_bound hcpE inp.primes N₀_1 inp.loc.epsE 1 Φ
      (fun _ => True) (inp.Lval_twist 1)
      (fun X _ d hd _ => inp.hLval_twist_nonneg 1 h1_mem d (isFundamentalDiscr_of_coprimeProg h4_N01 hmod1 hd))
      (fun X _ d hd _ => ⟨isFundamentalDiscr_of_coprimeProg h4_N01 hmod1 hd, trivial⟩)
      rs1 inp.loc.N inp.loc.hN rh1 hK hc0_pos hQ_nn
  let c_global : ℝ := (rs1.c0 / 3) * c_lo * Real.exp (-((K ^ 2 + 1) + K * C_ar))
  have hcg_pos : 0 < c_global := by have := rs1.hc0; positivity
  -- PART B: UPPER BOUND via finite admSet × dyadic scales + small-part bound
  let B_max : ℝ := (8 * ∏ p ∈ inp.loc.B, (p : ℤ) : ℤ)
  have hBmax_ge1 : 1 ≤ B_max := by
    dsimp only [B_max]
    have h1 : (1 : ℤ) ≤ ∏ p ∈ inp.loc.B, (p : ℤ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast (Finset.prod_pos fun p hp => (inp.loc.B_prime p hp).pos)
    exact_mod_cast (by linarith : (1 : ℤ) ≤ 8 * ∏ p ∈ inp.loc.B, (p : ℤ))
  let admForD0 (d₀ : ℤ) : Finset (ℤ × ℤ × ℤ) :=
    if hd₀ : d₀ ∈ badDiscFactors inp.loc.B then
      let N₀ := Nat.lcm 8 (inp.N_twist d₀)
      (({1, -1} : Finset ℤ) ×ˢ (Finset.Ico 0 (N₀ : ℤ))).filter (fun p =>
        Nat.Coprime p.2.natAbs N₀ ∧ p.2 ≡ 1 [ZMOD 4] ∧
        ∀ d' : ℤ, Int.IsFundamentalDiscr d' → 0 < p.1 * d' → d' ≡ p.2 [ZMOD (N₀ : ℤ)] →
          inp.rootNumber_twist d₀ d' = 1) |>.image (fun p => (d₀, p.1, p.2))
    else ∅
  let admSet : Finset (ℤ × ℤ × ℤ) := (badDiscFactors inp.loc.B).biUnion admForD0
  have hadm_upper : ∀ t ∈ admSet,
      ∃ (C_t X0_t : ℝ), 0 < C_t ∧ 16 ≤ X0_t ∧
        ∀ X' : ℝ, X0_t ≤ X' →
          let H' := logLog X'
          ∀ u q : ℝ, c₀ / Real.sqrt H' ≤ u → u ≤ K → |q| ≤ Q_bd →
            let d₀ := t.1
            let κ := t.2.1
            let a0 := t.2.2
            let N₀ := Nat.lcm 8 (inp.N_twist d₀)
            let y := H' * PsiDeriv E lam u + q
            ∑ d' ∈ coprimeProgFinset N₀ κ a0 X',
              Φ.Φ ((κ : ℝ) * (d' : ℝ) / X') *
                (if 0 < inp.Lval_twist d₀ d' ∧
                    y ≤ Real.log (inp.Lval_twist d₀ d') -
                      lam * (if hne : d₀ ≠ 0 then D_sum (E.twistCurve d₀ hne) inp.loc.B d' else 0)
                  then (1 : ℝ) else 0) ≤
              C_t * X' * (Real.exp (H' * Psi E lam u - u * y) / (1 + u * Real.sqrt H')) := by
    intro t ht
    obtain ⟨d₀, hd₀_mem, ht_img⟩ := Finset.mem_biUnion.mp ht
    dsimp only [admForD0] at ht_img; rw [dif_pos hd₀_mem] at ht_img
    obtain ⟨⟨κ, a0⟩, hka_filt, rfl⟩ := Finset.mem_image.mp ht_img
    obtain ⟨hka_prod, hcop_a, hmod_a, hroot_a⟩ := Finset.mem_filter.mp hka_filt
    have hκ : κ = 1 ∨ κ = -1 := by simpa using (Finset.mem_product.mp hka_prod).1
    have hd₀_fund : Int.IsFundamentalDiscr d₀ := (Finset.mem_filter.mp hd₀_mem).2.1
    have hd₀_pf : ∀ p ∈ d₀.natAbs.primeFactors, p ∈ inp.loc.B := (Finset.mem_filter.mp hd₀_mem).2.2
    have hd₀_ne : d₀ ≠ 0 := hd₀_fund.ne_zero
    let E' := E.twistCurve d₀ hd₀_ne
    let N₀ := Nat.lcm 8 (inp.N_twist d₀)
    have h4_N0 : 4 ∣ N₀ := dvd_trans (by norm_num : 4 ∣ 8) (Nat.dvd_lcm_left 8 _)
    have hhasse' : ∀ p : ℕ, p.Prime → p ∉ inp.loc.B → |E'.ap p| ≤ 2 := by
      intro p hp hpB
      have hndvd : ¬ p ∣ d₀.natAbs := fun h =>
        hpB (hd₀_pf p (Nat.mem_primeFactors.mpr ⟨hp, h, Int.natAbs_ne_zero.mpr hd₀_ne⟩))
      rw [(twist_ap_sq_eq E inp.loc.B_contains_bad inp.loc.hN hd₀_ne hp hpB hndvd).2]
      exact inp.loc.hasse_bound p hp hpB
    have hcp' : ∀ p : ℕ, p.Prime → p ∉ inp.loc.B → E'.cp p = 1 ∨ E'.cp p = 2 ∨ E'.cp p = 4 := by
      intro p hp hpB
      have hndvd : ¬ p ∣ d₀.natAbs := fun h =>
        hpB (hd₀_pf p (Nat.mem_primeFactors.mpr ⟨hp, h, Int.natAbs_ne_zero.mpr hd₀_ne⟩))
      rw [twist_cp_eq E hd₀_ne hp hndvd]; exact hcpE p hp hpB
    let primes' := twist_primes_input E inp.loc.hN inp.loc.B_contains_bad inp.primes hd₀_ne hd₀_pf
    let rs_t := inp.rs15 d₀ hd₀_mem hd₀_ne κ a0 hκ hcop_a hmod_a hroot_a Φ
    let rh_t := inp.rh_twist d₀ hd₀_mem hd₀_ne
    obtain ⟨C_u, X0_u, hCu_pos, hX0u_16, hup⟩ :=
      local_tail_upper E' inp.loc.B hhasse' hcp' primes' N₀ κ a0 Φ
        (fun _ => True) (inp.Lval_twist d₀)
        (fun X' _ d' hd' _ => inp.hLval_twist_nonneg d₀ hd₀_mem d' (isFundamentalDiscr_of_coprimeProg h4_N0 hmod_a hd'))
        (fun X' _ d' hd' _ => ⟨isFundamentalDiscr_of_coprimeProg h4_N0 hmod_a hd', trivial⟩)
        rs_t (inp.N_twist d₀) (inp.hN_twist_pos d₀ hd₀_mem) rh_t hK hc0_pos hQ_nn
    refine ⟨C_u * rs_t.c0, X0_u, mul_pos hCu_pos rs_t.hc0, hX0u_16, ?_⟩
    intro X' hX' H' u q hu_lo huK hq
    have hX'_pos : 0 < X' := by linarith
    have h1 := hup X' hX' u lam q hu_lo huK hlam0 hlam1 hq
    rw [twist_Psi_eq E hd₀_ne, twist_PsiDeriv_eq E hd₀_ne] at h1
    unfold progAvg at h1; simp only [↓reduceIte, mul_one] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (mul_pos rs_t.hc0 hX'_pos).le
    rw [mul_inv_cancel_left₀ (mul_pos rs_t.hc0 hX'_pos).ne'] at hmul
    dsimp only
    simp_rw [dif_pos hd₀_ne]
    dsimp only [E', N₀, H'] at hmul ⊢
    have hrew : rs_t.c0 * X' * (C_u * (Real.exp (logLog X' * Psi E lam u - u * (logLog X' * PsiDeriv E lam u + q)) /
        (1 + u * Real.sqrt (logLog X')))) =
        C_u * rs_t.c0 * X' * (Real.exp (logLog X' * Psi E lam u - u * (logLog X' * PsiDeriv E lam u + q)) /
        (1 + u * Real.sqrt (logLog X'))) := by ring
    exact le_trans hmul (le_of_eq hrew)
  choose C_fn X0_fn hC_fn_pos hX0_fn_16 hfn_up using hadm_upper
  let C_sum_adm : ℝ := ∑ t ∈ admSet.attach, C_fn t.1 t.2
  have hCsum_nn : 0 ≤ C_sum_adm := Finset.sum_nonneg fun t _ => (hC_fn_pos t.1 t.2).le
  let X0_adm : ℝ := admSet.attach.sup' (by
    refine ⟨⟨(1, inp.loc.epsE, 1), ?_⟩, Finset.mem_attach _ _⟩
    refine Finset.mem_biUnion.mpr ⟨1, h1_mem, ?_⟩
    dsimp only [admForD0]; rw [dif_pos h1_mem]
    refine Finset.mem_image.mpr ⟨(inp.loc.epsE, 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by
      rcases hepsE with h | h <;> simp [h], Finset.mem_Ico.mpr ⟨by norm_num, by
        change (1 : ℤ) < (Nat.lcm 8 (inp.N_twist 1) : ℤ)
        have : 8 ≤ Nat.lcm 8 (inp.N_twist 1) :=
          Nat.le_of_dvd (Nat.lcm_pos (by norm_num) (inp.hN_twist_pos 1 h1_mem)) (Nat.dvd_lcm_left 8 _)
        exact_mod_cast (by omega : 1 < Nat.lcm 8 (inp.N_twist 1))⟩⟩,
      by rw [hN01_eq]; exact hcop1, hmod1, hroot1'⟩, rfl⟩) fun t => X0_fn t.1 t.2
  let C_shift : ℝ := 2 * Real.exp (Real.log 4 * (K ^ 2 + 1) + K * C_ar)
  let C_big : ℝ := 2 * C_shift * C_sum_adm + 1
  let C_global : ℝ := max c_global C_big
  let E_sm : ℝ := 2 * K ^ 2 + 4 * K + 2
  let X_small_req : ℝ := Real.exp (32 * (E_sm + 1) ^ 2 + 8 * Real.log (6 * K * B_max + 1) + 16)
  let X_H16 : ℝ := Real.exp (Real.exp 16)
  let X₀ : ℝ := max (max (max (3 * X_lo) X_H16) (max 256 (4 * (max 256 X0_adm) ^ 2))) X_small_req
  have hX0_16 : 16 ≤ X₀ := by
    have : 256 ≤ X₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    linarith
  refine ⟨c_global, C_global, X₀, hcg_pos, le_max_left _ _, hX0_16, ?_⟩
  intro X hX H V u hV_lo hV_hi hu_pos hu_eq cnt target
  have hX256 : 256 ≤ X := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hX
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hH16 : 16 ≤ H := by
    have h1 : Real.exp (Real.exp 16) ≤ X :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hX
    have h2 : Real.exp 16 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos _) h1
    simpa [H, logLog] using Real.log_le_log (Real.exp_pos _) h2
  have hH_pos : 0 < H := by linarith
  have hsqH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
  -- From tilt_u_bounds: V / (H * σ_λ²) ≤ u ≤ V / H ≤ A ≤ K
  obtain ⟨hu_lo_raw, hu_hi_raw, hu_leA⟩ :=
    tilt_u_bounds E hlam0 hlam1 hH_pos hV_hi hu_pos hu_eq
  have huK : u ≤ K := le_trans hu_leA hAK
  have hu_ge_invSig : 1 / (sigmaLambda E lam * Real.sqrt H) ≤ u := by
    have h1 : sigmaLambda E lam * Real.sqrt H / (H * sigmaSqLambda E lam) ≤ u :=
      le_trans (div_le_div_of_nonneg_right hV_lo (by positivity)) hu_lo_raw
    have hsig_sq : sigmaSqLambda E lam = (sigmaLambda E lam) ^ 2 := by
      unfold sigmaLambda; exact (Real.sq_sqrt (by linarith)).symm
    have hrew : sigmaLambda E lam * Real.sqrt H / (H * sigmaSqLambda E lam) =
        1 / (sigmaLambda E lam * Real.sqrt H) := by
      rw [hsig_sq]
      field_simp [hsig_pos.ne', hsqH_pos.ne', hH_pos.ne']
      rw [Real.sq_sqrt hH_pos.le]
    rwa [hrew] at h1
  have hy_eq : muLambda E lam * H + V = H * PsiDeriv E lam u := by
    rw [hu_eq]; field_simp [hH_pos.ne']
  have hPsi_abs := abs_Psi_le E hK hu_pos.le huK hlam0 hlam1
  have hPsiD_abs := abs_PsiDeriv_le E hK hu_pos.le huK hlam0 hlam1
  constructor
  · -- LOWER BOUND of Theorem 1.2!
    have hX3 : X_lo ≤ X / 3 := by
      have : 3 * X_lo ≤ X := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hX
      linarith
    let H3 : ℝ := logLog (X / 3)
    have hH3_diff : H - 1 ≤ H3 ∧ H3 ≤ H := by
      have hlog3 : Real.log 3 ≤ Real.log X / 2 := by
        have h := Real.log_le_log (by norm_num) (show (9 : ℝ) ≤ X by linarith)
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow] at h; push_cast at h; linarith
      have hlogX3_ge : Real.log X / 2 ≤ Real.log (X / 3) := by
        rw [Real.log_div hX_pos.ne' (by norm_num)]; linarith
      have hlogX3_le : Real.log (X / 3) ≤ Real.log X := Real.log_le_log (by linarith) (by linarith)
      have h1 : H - Real.log 2 ≤ H3 := by
        dsimp only [H, H3, logLog]
        have := Real.log_le_log (by positivity) hlogX3_ge
        rwa [Real.log_div hlogX_pos.ne' (by norm_num)] at this
      have h2 : H3 ≤ H := Real.log_le_log (by linarith) hlogX3_le
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        simpa using Real.log_le_log (by norm_num) this
      exact ⟨by linarith, h2⟩
    obtain ⟨hH3_lo, hH3_hi⟩ := hH3_diff
    have hH3_ge4 : 4 ≤ H3 := by linarith
    have hsqH3_ge : Real.sqrt H / 2 ≤ Real.sqrt H3 := by
      have h1 : H / 4 ≤ H3 := by linarith
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_div hH_pos.le, show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
      exact h2
    have hu_lo3 : c₀ / Real.sqrt H3 ≤ u := by
      dsimp only [c₀]
      have h1 : 1 / (2 * sigmaLambda E lam) / Real.sqrt H3 ≤ 1 / (sigmaLambda E lam * Real.sqrt H) := by
        rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left hsqH3_ge hsig_pos.le; linarith
      exact le_trans h1 hu_ge_invSig
    let q3 : ℝ := (H - H3) * PsiDeriv E lam u + C_ar
    have hq3_abs : |q3| ≤ Q_bd := by
      have h1 : |(H - H3) * PsiDeriv E lam u| ≤ K + 4 := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        exact le_trans (mul_le_mul (show H - H3 ≤ 1 by linarith) hPsiD_abs (abs_nonneg _) (by norm_num)) (by linarith)
      have hlog4_ge1 : 1 ≤ Real.log 4 := by
        have : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        simpa using Real.log_le_log (Real.exp_pos 1) this
      dsimp only [q3, Q_bd]
      have htri := abs_add_le ((H - H3) * PsiDeriv E lam u) C_ar
      rw [abs_of_nonneg hCar_nn] at htri
      nlinarith only [htri, h1, hlog4_ge1, hK]
    have hlow_X := hlow (X / 3) hX3 u lam q3 hu_lo3 huK hlam0 hlam1 hq3_abs
    have hy3_eq : H3 * PsiDeriv E lam u + q3 = H * PsiDeriv E lam u + C_ar := by dsimp only [q3]; ring
    rw [hy3_eq] at hlow_X
    -- Relate progAvg on coprimeProgFinset (X/3) to cnt
    have hcnt_ge :
        rs1.c0 * (X / 3) * progAvg N₀_1 inp.loc.epsE 1 Φ (rs1.c0 * (X / 3)) (X / 3)
          (inp.Lval_twist 1) 0 (fun d =>
            if 0 < inp.Lval_twist 1 d ∧
                H * PsiDeriv E lam u + C_ar ≤ Real.log (inp.Lval_twist 1 d) - lam * D_sum E inp.loc.B d
              then (1 : ℝ) else 0) ≤ cnt := by
      unfold progAvg; simp only [↓reduceIte, mul_one]
      rw [mul_inv_cancel_left₀ (mul_pos rs1.hc0 (by linarith : 0 < X / 3)).ne']
      let S_sub := (coprimeProgFinset N₀_1 inp.loc.epsE 1 (X / 3)).filter (fun d : ℤ =>
        Φ.Φ ((inp.loc.epsE : ℝ) * (d : ℝ) / (X / 3)) ≠ 0 ∧
        0 < inp.Lval_twist 1 d ∧
        H * PsiDeriv E lam u + C_ar ≤ Real.log (inp.Lval_twist 1 d) - lam * D_sum E inp.loc.B d)
      have hsub : S_sub ⊆ (rankZeroFinset E X).filter (fun d : ℤ =>
          muLambda E lam * H + V ≤ YLambda (inp.bsd.LCont d 1).re (normShaOrder E d) lam) := by
        intro d hd
        obtain ⟨hd_prog, hΦ, hLpos, hlog_ge⟩ := Finset.mem_filter.mp hd
        have hd_fund := isFundamentalDiscr_of_coprimeProg h4_N01 hmod1 hd_prog
        rw [inp.hLval_twist_one d hd_fund] at hLpos hlog_ge
        obtain ⟨hd_pos, hd_le⟩ := canonicalSmoothWeight_supp_le hepsE (by linarith : 0 < X / 3) hΦ
        have hd_leX : (|d| : ℝ) ≤ X := by linarith
        have hd_Icc : d ∈ Finset.Icc (-⌊X⌋) ⌊X⌋ :=
          Finset.mem_Icc.mpr (abs_le.mp (Int.le_floor.mpr (by exact_mod_cast hd_leX)))
        have hrank : Module.rank ℤ (E.quadTwist d).toAffine.Point = 0 :=
          (inp.bsd.rank_zero_iff d hd_fund).mpr hLpos.ne'
        have hYd := (abs_le.mp (hY_diff d hd_fund hrank).2).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hd_Icc, hd_fund, hd_pos, hd_leX, hrank⟩, ?_⟩
        rw [hy_eq]; linarith
      calc ∑ d ∈ coprimeProgFinset N₀_1 inp.loc.epsE 1 (X / 3), _
          = ∑ d ∈ S_sub, Φ.Φ ((inp.loc.epsE : ℝ) * (d : ℝ) / (X / 3)) := by
            rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro d _
            by_cases h1 : Φ.Φ ((inp.loc.epsE : ℝ) * (d : ℝ) / (X / 3)) = 0 <;>
            by_cases h2 : 0 < inp.Lval_twist 1 d ∧
              H * PsiDeriv E lam u + C_ar ≤ Real.log (inp.Lval_twist 1 d) - lam * D_sum E inp.loc.B d <;>
            simp [h1, h2]
        _ ≤ ∑ _d ∈ S_sub, (1 : ℝ) := Finset.sum_le_sum fun d _ => canonicalSmoothWeight_le_one _
        _ = (S_sub.card : ℝ) := by simp
        _ ≤ cnt := by dsimp only [cnt]; exact_mod_cast Finset.card_le_card hsub
    -- Compare target at H3 vs H
    have hden3 : 1 + u * Real.sqrt H3 ≤ 1 + u * Real.sqrt H := by
      have := Real.sqrt_le_sqrt hH3_hi; nlinarith only [this, hu_pos]
    have hexp3 : Real.exp (-((K ^ 2 + 1) + K * C_ar)) *
        Real.exp (H * (Psi E lam u - u * PsiDeriv E lam u)) ≤
        Real.exp (H3 * Psi E lam u - u * (H * PsiDeriv E lam u + C_ar)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hdiff : (H3 * Psi E lam u - u * (H * PsiDeriv E lam u + C_ar)) -
          H * (Psi E lam u - u * PsiDeriv E lam u) = (H3 - H) * Psi E lam u - u * C_ar := by ring
      have h1 : |(H3 - H) * Psi E lam u| ≤ K ^ 2 + 1 := by
        rw [abs_mul, abs_of_nonpos (by linarith)]
        exact le_trans (mul_le_mul (show -(H3 - H) ≤ 1 by linarith) hPsi_abs (abs_nonneg _) (by norm_num)) (by linarith)
      have h2 : u * C_ar ≤ K * C_ar := mul_le_mul_of_nonneg_right huK hCar_nn
      linarith [(abs_le.mp h1).1]
    have hdiv3 : Real.exp (-((K ^ 2 + 1) + K * C_ar)) *
        (Real.exp (H * (Psi E lam u - u * PsiDeriv E lam u)) / (1 + u * Real.sqrt H)) ≤
        Real.exp (H3 * Psi E lam u - u * (H * PsiDeriv E lam u + C_ar)) / (1 + u * Real.sqrt H3) := by
      rw [← mul_div_assoc]
      exact div_le_div₀ (Real.exp_pos _).le hexp3 (by positivity) hden3
    calc c_global * target
        = rs1.c0 * (X / 3) * (c_lo * (Real.exp (-((K ^ 2 + 1) + K * C_ar)) *
            (Real.exp (H * (Psi E lam u - u * PsiDeriv E lam u)) / (1 + u * Real.sqrt H)))) := by
          dsimp only [c_global, target]; ring
      _ ≤ rs1.c0 * (X / 3) * (c_lo * (Real.exp (H3 * Psi E lam u - u * (H * PsiDeriv E lam u + C_ar)) /
            (1 + u * Real.sqrt H3))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv3 hclo_pos.le) (by have := rs1.hc0; positivity)
      _ ≤ rs1.c0 * (X / 3) * progAvg N₀_1 inp.loc.epsE 1 Φ (rs1.c0 * (X / 3)) (X / 3) _ 0 _ :=
          mul_le_mul_of_nonneg_left hlow_X (by have := rs1.hc0; positivity)
      _ ≤ cnt := hcnt_ge
  · -- UPPER BOUND of Theorem 1.2!
    let R_tail := (rankZeroFinset E X).filter fun d : ℤ =>
      muLambda E lam * H + V ≤ YLambda (inp.bsd.LCont d 1).re (normShaOrder E d) lam
    let R_sm := R_tail.filter fun d : ℤ => (|d| : ℝ) ≤ B_max * Real.sqrt X
    let R_lg := R_tail.filter fun d : ℤ => ¬ (|d| : ℝ) ≤ B_max * Real.sqrt X
    have hcnt_split : cnt = (R_sm.card : ℝ) + (R_lg.card : ℝ) := by
      dsimp only [cnt]
      have h := Finset.sum_filter_add_sum_filter_not R_tail
        (fun d : ℤ => (|d| : ℝ) ≤ B_max * Real.sqrt X) (fun _ => (1 : ℝ))
      simpa [R_sm, R_lg] using h.symm
    rw [hcnt_split]
    -- Part 1: Small |d| ≤ B_max * √X crushed by target!
    have hsm_bd : (R_sm.card : ℝ) ≤ target := by
      have hcard_sm : (R_sm.card : ℝ) ≤ 3 * B_max * Real.sqrt X := by
        let M_sm : ℤ := ⌊B_max * Real.sqrt X⌋
        have hsub : R_sm ⊆ Finset.Icc (-M_sm) M_sm := fun d hd => by
          rw [Finset.mem_Icc, ← abs_le]
          exact Int.le_floor.mpr (by exact_mod_cast (Finset.mem_filter.mp hd).2)
        have hM_nn : 0 ≤ M_sm := Int.floor_nonneg.mpr (by positivity)
        have hc : R_sm.card ≤ (2 * M_sm + 1).toNat := by
          have := Finset.card_le_card hsub; rw [Int.card_Icc] at this; convert this using 2; omega
        have hcR : (R_sm.card : ℝ) ≤ 2 * (M_sm : ℝ) + 1 := by
          have h1 : ((R_sm.card : ℕ) : ℝ) ≤ (((2 * M_sm + 1).toNat : ℕ) : ℝ) := by exact_mod_cast hc
          have h2 : (((2 * M_sm + 1).toNat : ℕ) : ℝ) = ((2 * M_sm + 1 : ℤ) : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (by omega)
          rw [h2] at h1; push_cast at h1; exact h1
        have hMle : (M_sm : ℝ) ≤ B_max * Real.sqrt X := Int.floor_le _
        have hsqX1 : 1 ≤ Real.sqrt X := by rw [Real.le_sqrt (by norm_num) hX_pos.le]; linarith
        nlinarith only [hcR, hMle, hsqX1, hBmax_ge1]
      have hden_le : 1 + u * Real.sqrt H ≤ 2 * K * Real.log X := by
        have hsqH_le : Real.sqrt H ≤ Real.log X := by
          have h1 : H ≤ Real.log X := le_trans (Real.log_le_sub_one_of_pos hlogX_pos) (by linarith)
          have h2 : Real.sqrt H ≤ H := by
            have := Real.mul_self_sqrt hH_pos.le; nlinarith only [this, hH16, Real.sqrt_nonneg H]
          linarith
        have hlogX1 : 1 ≤ Real.log X := by
          have : Real.exp 1 ≤ X := by linarith [Real.exp_one_lt_d9]
          simpa using Real.log_le_log (Real.exp_pos 1) this
        nlinarith only [huK, hK, hsqH_le, hlogX1, hsqH_pos]
      have hexp_lo : Real.exp (-(E_sm * H)) ≤ Real.exp (H * (Psi E lam u - u * PsiDeriv E lam u)) := by
        apply Real.exp_le_exp.mpr
        have h1 : |Psi E lam u - u * PsiDeriv E lam u| ≤ E_sm := by
          have htri := abs_sub (Psi E lam u) (u * PsiDeriv E lam u)
          rw [abs_mul, abs_of_pos hu_pos] at htri
          have h2 : u * |PsiDeriv E lam u| ≤ K * (K + 4) :=
            mul_le_mul huK hPsiD_abs (abs_nonneg _) (by linarith)
          dsimp only [E_sm]; nlinarith only [htri, hPsi_abs, h2]
        have := (abs_le.mp h1).1
        nlinarith only [this, hH_pos]
      have hlogX_big : 32 * (E_sm + 1) ^ 2 + 8 * Real.log (6 * K * B_max + 1) + 16 ≤ Real.log X := by
        have h := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hX); simpa using h
      have hneeded : Real.log (6 * K * B_max + 1) + (E_sm + 1) * H ≤ Real.log X / 2 := by
        let M : ℝ := 8 * (E_sm + 1)
        have hM_pos : 0 < M := by positivity
        have hlog_M : H ≤ Real.log X / M + M := by
          dsimp only [H, logLog]
          have heq : Real.log (Real.log X) = Real.log (Real.log X / M) + Real.log M := by
            rw [← Real.log_mul (by positivity) hM_pos.ne', div_mul_cancel₀ _ hM_pos.ne']
          have h1 := Real.log_le_sub_one_of_pos (div_pos hlogX_pos hM_pos)
          have h2 := Real.log_le_sub_one_of_pos hM_pos
          linarith
        have hE1_pos : 0 < E_sm + 1 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hlog_M hE1_pos.le
        have hfrac : (E_sm + 1) * (Real.log X / M) = Real.log X / 8 := by
          dsimp only [M]; field_simp [hE1_pos.ne']
        have hmM : (E_sm + 1) * M = 8 * (E_sm + 1) ^ 2 := by dsimp only [M]; ring
        rw [mul_add, hfrac, hmM] at hmul
        have hlogB_nn : 0 ≤ Real.log (6 * K * B_max + 1) := Real.log_nonneg (by nlinarith only [hK, hBmax_ge1])
        linarith only [hmul, hlogX_big, hlogB_nn, sq_nonneg (E_sm + 1)]
      have hcrush : 3 * B_max * Real.sqrt X ≤ (X / (2 * K * Real.log X)) * Real.exp (-(E_sm * H)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have hsq_eq : Real.sqrt X = X * Real.exp (-(Real.log X / 2)) := by
          calc Real.sqrt X = Real.exp (Real.log X * (1 / 2 : ℝ)) := by
                rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX_pos]
            _ = Real.exp (Real.log X) * Real.exp (-(Real.log X / 2)) := by
                rw [← Real.exp_add]; congr 1; ring
            _ = X * Real.exp (-(Real.log X / 2)) := by rw [Real.exp_log hX_pos]
        have hprod : Real.sqrt X * Real.log X = X * Real.exp (H - Real.log X / 2) := by
          have hexpH : Real.exp H = Real.log X := Real.exp_log hlogX_pos
          rw [Real.exp_sub, hexpH, hsq_eq, Real.exp_neg]; ring
        have h6KB : 6 * K * B_max ≤ Real.exp (Real.log (6 * K * B_max + 1)) := by
          rw [Real.exp_log (by positivity)]; linarith
        calc 3 * B_max * Real.sqrt X * (2 * K * Real.log X)
            = (6 * K * B_max) * (Real.sqrt X * Real.log X) := by ring
          _ = X * ((6 * K * B_max) * Real.exp (H - Real.log X / 2)) := by rw [hprod]; ring
          _ ≤ X * (Real.exp (Real.log (6 * K * B_max + 1)) * Real.exp (H - Real.log X / 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6KB (Real.exp_pos _).le) hX_pos.le
          _ = X * Real.exp (Real.log (6 * K * B_max + 1) + H - Real.log X / 2) := by
              congr 1; rw [← Real.exp_add]; congr 1; ring
          _ ≤ X * Real.exp (-(E_sm * H)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hX_pos.le
      calc (R_sm.card : ℝ) ≤ 3 * B_max * Real.sqrt X := hcard_sm
        _ ≤ (X / (2 * K * Real.log X)) * Real.exp (-(E_sm * H)) := hcrush
        _ ≤ target := by
            dsimp only [target]
            exact mul_le_mul (div_le_div_of_nonneg_left hX_pos.le (by positivity) hden_le)
              hexp_lo (Real.exp_pos _).le (by positivity)
    -- Part 2: Large B_max * √X < |d| ≤ X covered by admSet × dyadic scales!
    have hlg_bd : (R_lg.card : ℝ) ≤ 2 * C_shift * C_sum_adm * target := by
      let K_lo : ℕ := ⌊Real.log (Real.sqrt X) / Real.log 2⌋₊
      let K_hi : ℕ := ⌊Real.log X / Real.log 2⌋₊
      let F_in (t : { x // x ∈ admSet }) (ks : ℕ) (d' : ℤ) : ℝ :=
        Φ.Φ ((t.1.2.1 : ℝ) * (d' : ℝ) / (2 : ℝ) ^ ks) *
          (if 0 < inp.Lval_twist t.1.1 d' ∧
              H * PsiDeriv E lam u - C_ar ≤
                Real.log (inp.Lval_twist t.1.1 d') -
                  lam * (if hne : t.1.1 ≠ 0 then D_sum (E.twistCurve t.1.1 hne) inp.loc.B d' else 0)
            then (1 : ℝ) else 0)
      have hFin_nn : ∀ t ks d', 0 ≤ F_in t ks d' := fun t ks d' => by
        dsimp only [F_in]; apply mul_nonneg (Φ.nonneg _); split_ifs <;> norm_num
      have hpt_cover : ∀ d ∈ R_lg,
          (1 : ℝ) ≤ ∑ t ∈ admSet.attach, ∑ ks ∈ Finset.Icc K_lo K_hi,
            ∑ d' ∈ coprimeProgFinset (Nat.lcm 8 (inp.N_twist t.1.1)) t.1.2.1 t.1.2.2 ((2 : ℝ) ^ ks),
              if d = t.1.1 * d' then F_in t ks d' else 0 := by
        intro d hd
        obtain ⟨hd_tail, hd_gt⟩ := Finset.mem_filter.mp hd
        push Not at hd_gt
        obtain ⟨hd_R, hY_ge⟩ := Finset.mem_filter.mp hd_tail
        obtain ⟨_, hd_fund, _, hd_leX, hrank⟩ := Finset.mem_filter.mp hd_R
        obtain ⟨hLpos, hYd_abs⟩ := hY_diff d hd_fund hrank
        have hlog_ge : H * PsiDeriv E lam u - C_ar ≤ Real.log (inp.bsd.LCont d 1).re - lam * D_sum E inp.loc.B d := by
          rw [hy_eq] at hY_ge; linarith [(abs_le.mp hYd_abs).2]
        obtain ⟨d₀, d', hd₀_ne, hd_eq, hd₀_mem, hd'_fund, hd'_mod4, hd'_copB, hD_eq⟩ :=
          fundamentalDiscr_decompose E inp.loc.B_prime h2B hd_fund
        let N₀ : ℕ := Nat.lcm 8 (inp.N_twist d₀)
        have hN0_pos : 0 < N₀ := Nat.lcm_pos (by norm_num) (inp.hN_twist_pos d₀ hd₀_mem)
        have h4_N0 : 4 ∣ N₀ := dvd_trans (by norm_num : 4 ∣ 8) (Nat.dvd_lcm_left 8 _)
        let κ : ℤ := if 0 < d' then 1 else -1
        let a0 : ℤ := d' % (N₀ : ℤ)
        have hκ : κ = 1 ∨ κ = -1 := by dsimp only [κ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hd'_ne : d' ≠ 0 := hd'_fund.ne_zero
        have hκd'_pos : 0 < κ * d' := by dsimp only [κ]; split_ifs with h <;> omega
        have hκd'_eq : (|d'| : ℝ) = (κ : ℝ) * (d' : ℝ) := by
          dsimp only [κ]; split_ifs with h
          · have hR : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast h
            rw [abs_of_pos hR]; simp
          · have hlt : d' < 0 := by omega
            have hR : (d' : ℝ) < 0 := by exact_mod_cast hlt
            rw [abs_of_neg hR]; simp
        have hd'_mod_a0 : d' ≡ a0 [ZMOD (N₀ : ℤ)] := (Int.mod_modEq d' (N₀ : ℤ)).symm
        have ha0_Ico : a0 ∈ Finset.Ico 0 (N₀ : ℤ) :=
          Finset.mem_Ico.mpr ⟨Int.emod_nonneg d' (by exact_mod_cast hN0_pos.ne'),
            Int.emod_lt_of_pos d' (by exact_mod_cast hN0_pos)⟩
        have ha0_mod4 : a0 ≡ 1 [ZMOD 4] :=
          (Int.ModEq.of_dvd (by exact_mod_cast h4_N0 : (4 : ℤ) ∣ (N₀ : ℤ)) hd'_mod_a0.symm).trans hd'_mod4
        have ha0_cop : Nat.Coprime a0.natAbs N₀ := by
          apply Nat.coprime_of_dvd; intro p hp hpa hpN
          have hpB : p ∈ inp.loc.B := by
            have hmul_dvd : p ∣ 8 * inp.N_twist d₀ :=
              dvd_trans hpN (Nat.lcm_dvd (dvd_mul_right 8 _) (dvd_mul_left _ 8))
            rcases hp.dvd_mul.mp hmul_dvd with h8 | hNt
            · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
                (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h8))
              exact hp2 ▸ h2B
            · exact inp.hN_twist_B d₀ hd₀_mem p hp hNt
          have hpz : (p : ℤ) ∣ (N₀ : ℤ) := by exact_mod_cast hpN
          have hsub : (p : ℤ) ∣ d' - a0 := hpz.trans (Int.modEq_iff_dvd.mp hd'_mod_a0.symm)
          have hpaz : (p : ℤ) ∣ a0 := Int.natCast_dvd.mpr hpa
          have hpd'z : (p : ℤ) ∣ d' := by have := dvd_add hsub hpaz; simpa using this
          exact hd'_copB p hpB (Int.natCast_dvd.mp hpd'z)
        have hd'_cop_2Nt : Nat.Coprime d'.natAbs (2 * inp.N_twist d₀) := by
          apply Nat.coprime_of_dvd; intro p hp hpd hp2N
          rcases hp.dvd_mul.mp hp2N with h2 | hNt
          · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
            exact hd'_copB 2 h2B (hp2 ▸ hpd)
          · exact hd'_copB p (inp.hN_twist_B d₀ hd₀_mem p hp hNt) hpd
        have hroot_a0 : ∀ x : ℤ, Int.IsFundamentalDiscr x → 0 < κ * x → x ≡ a0 [ZMOD (N₀ : ℤ)] →
            inp.rootNumber_twist d₀ x = 1 := by
          intro x hx hκx hxmod
          obtain ⟨eps_d0, _, heps_fn⟩ := inp.twist_rootNumber d₀ hd₀_mem
          have hroot_d : inp.rootNumber_twist d₀ d' = 1 := by
            rw [inp.hroot_twist_eq d₀ hd₀_mem d' hd'_fund hd'_copB, ← hd_eq]
            exact inp.bsd.pos_imp_rootNumber d hd_fund hLpos
          have hx_cop_N0 : Nat.Coprime x.natAbs N₀ := by
            apply Nat.coprime_of_dvd; intro p hp hpx hpN
            have hpz : (p : ℤ) ∣ (N₀ : ℤ) := by exact_mod_cast hpN
            have hsub : (p : ℤ) ∣ x - a0 := hpz.trans (Int.modEq_iff_dvd.mp hxmod.symm)
            have hpxz : (p : ℤ) ∣ x := Int.natCast_dvd.mpr hpx
            have hpaz : (p : ℤ) ∣ a0 := by have := dvd_sub hpxz hsub; simpa using this
            exact hp.not_dvd_one (Nat.dvd_gcd (Int.natCast_dvd.mp hpaz) hpN |>.trans (by rw [ha0_cop]))
          have hx_cop_2Nt : Nat.Coprime x.natAbs (2 * inp.N_twist d₀) := by
            apply Nat.coprime_of_dvd; intro p hp hpx hp2N
            rcases hp.dvd_mul.mp hp2N with h2 | hNt
            · exact hp.not_dvd_one (Nat.dvd_gcd hpx (dvd_trans (dvd_trans h2 (by norm_num : 2 ∣ 8)) (Nat.dvd_lcm_left 8 _)) |>.trans (by rw [hx_cop_N0]))
            · exact hp.not_dvd_one (Nat.dvd_gcd hpx (dvd_trans hNt (Nat.dvd_lcm_right 8 _)) |>.trans (by rw [hx_cop_N0]))
          have hsgn : (if x < 0 then (-1 : ℤ) else 1) = (if d' < 0 then -1 else 1) := by
            dsimp only [κ] at hκx; split_ifs at hκx ⊢ <;> omega
          have hxd'_mod : x ≡ d' [ZMOD (N₀ : ℤ)] := hxmod.trans hd'_mod_a0.symm
          have hkron : kroneckerNat x (inp.N_twist d₀) = kroneckerNat d' (inp.N_twist d₀) :=
            kroneckerNat_modEq hxd'_mod
          rw [heps_fn x hx hx_cop_2Nt, hsgn, hkron, ← heps_fn d' hd'_fund hd'_cop_2Nt, hroot_d]
        have ht_mem : (d₀, κ, a0) ∈ admSet := by
          refine Finset.mem_biUnion.mpr ⟨d₀, hd₀_mem, ?_⟩
          dsimp only [admForD0]; rw [dif_pos hd₀_mem]
          refine Finset.mem_image.mpr ⟨(κ, a0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by
            rcases hκ with h | h <;> simp [h], ha0_Ico⟩, ha0_cop, ha0_mod4, hroot_a0⟩, rfl⟩
        have hd0_le_B : (|d₀| : ℝ) ≤ B_max := by
          have hmem_Icc := (Finset.mem_filter.mp hd₀_mem).1
          dsimp only [B_max]; exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp hmem_Icc)
        have hd0_ge1 : (1 : ℝ) ≤ (|d₀| : ℝ) := by exact_mod_cast Int.one_le_abs hd₀_ne
        have habs_mul : (|d| : ℝ) = (|d₀| : ℝ) * (|d'| : ℝ) := by rw [hd_eq]; push_cast; exact abs_mul _ _
        have hd'_gt_sqX : Real.sqrt X < (|d'| : ℝ) := by
          by_contra hle; push Not at hle
          have : (|d| : ℝ) ≤ B_max * Real.sqrt X := by
            rw [habs_mul]; exact mul_le_mul hd0_le_B hle (by positivity) (by linarith)
          linarith
        have hd'_leX : (|d'| : ℝ) ≤ X := by
          have : (|d'| : ℝ) ≤ (|d₀| : ℝ) * (|d'| : ℝ) := le_mul_of_one_le_left (by positivity) hd0_ge1
          linarith
        obtain ⟨ks, hks_mem, h2k_lo, h2k_hi⟩ := dyadic_scale_cover (by linarith) hd'_gt_sqX hd'_leX
        have hX'_pos : (0 : ℝ) < (2 : ℝ) ^ ks := by positivity
        have hd'_prog : d' ∈ coprimeProgFinset N₀ κ a0 ((2 : ℝ) ^ ks) := by
          unfold coprimeProgFinset; rw [Finset.mem_filter]
          refine ⟨Finset.mem_Icc.mpr (abs_le.mp (Int.le_floor.mpr (by exact_mod_cast (by linarith : (|d'| : ℝ) ≤ 3 * (2 : ℝ) ^ ks)))),
            hκd'_pos, hd'_mod_a0, squarefree_of_isFundamentalDiscr_mod4 hd'_fund hd'_mod4⟩
        have hΦ1 : Φ.Φ ((κ : ℝ) * (d' : ℝ) / (2 : ℝ) ^ ks) = 1 := by
          apply Φ.eq_one_on; rw [← hκd'_eq]
          exact ⟨(le_div_iff₀ hX'_pos).mpr (by linarith), (div_le_iff₀ hX'_pos).mpr (by linarith)⟩
        let t0 : { x // x ∈ admSet } := ⟨(d₀, κ, a0), ht_mem⟩
        have hval1 : F_in t0 ks d' = 1 := by
          dsimp only [F_in, t0]
          rw [hΦ1, one_mul, inp.hLval_twist_eq d₀ hd₀_mem d' hd'_fund hd'_copB,
            ← hd_eq, dif_pos hd₀_ne, ← hD_eq, if_pos ⟨hLpos, hlog_ge⟩]
        have htri := single_le_triple_sum (s := admSet.attach) (K_lo := K_lo) (K_hi := K_hi)
          (fun t ks' => coprimeProgFinset (Nat.lcm 8 (inp.N_twist t.1.1)) t.1.2.1 t.1.2.2 ((2 : ℝ) ^ ks'))
          (fun t ks' x => if d = t.1.1 * x then F_in t ks' x else 0)
          (fun t ks' x => by split_ifs <;> [exact hFin_nn t ks' x; rfl])
          (Finset.mem_attach admSet t0) hks_mem hd'_prog
        rwa [if_pos hd_eq, hval1] at htri
      have hswap :
          ∑ d ∈ R_lg, ∑ t ∈ admSet.attach, ∑ ks ∈ Finset.Icc K_lo K_hi,
            ∑ d' ∈ coprimeProgFinset (Nat.lcm 8 (inp.N_twist t.1.1)) t.1.2.1 t.1.2.2 ((2 : ℝ) ^ ks),
              (if d = t.1.1 * d' then F_in t ks d' else 0) ≤
          ∑ t ∈ admSet.attach, ∑ ks ∈ Finset.Icc K_lo K_hi,
            ∑ d' ∈ coprimeProgFinset (Nat.lcm 8 (inp.N_twist t.1.1)) t.1.2.1 t.1.2.2 ((2 : ℝ) ^ ks),
              F_in t ks d' := by
        rw [Finset.sum_comm]; apply Finset.sum_le_sum; intro t _
        rw [Finset.sum_comm]; apply Finset.sum_le_sum; intro ks _
        rw [Finset.sum_comm]; apply Finset.sum_le_sum; intro d' _
        rw [Finset.sum_ite_eq']; split_ifs
        · exact le_rfl
        · exact hFin_nn t ks d'
      have hX_sq2 : max 256 X0_adm ≤ Real.sqrt X / 2 := by
        have h1 : 4 * (max 256 X0_adm) ^ 2 ≤ X :=
          le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hX
        have h2 : (2 * max 256 X0_adm) ^ 2 ≤ X := by linarith
        have h3 := Real.sqrt_le_sqrt h2; rw [Real.sqrt_sq (by positivity)] at h3; linarith
      have hbound_t : ∀ t ∈ admSet.attach,
          ∑ ks ∈ Finset.Icc K_lo K_hi,
            ∑ d' ∈ coprimeProgFinset (Nat.lcm 8 (inp.N_twist t.1.1)) t.1.2.1 t.1.2.2 ((2 : ℝ) ^ ks),
              F_in t ks d' ≤
          2 * C_shift * C_fn t.1 t.2 * target := by
        intro t ht
        have hX0_t_le : X0_fn t.1 t.2 ≤ X0_adm := Finset.le_sup' (fun s : { x // x ∈ admSet } => X0_fn s.1 s.2) ht
        calc ∑ ks ∈ Finset.Icc K_lo K_hi, _
            ≤ ∑ ks ∈ Finset.Icc K_lo K_hi,
                C_fn t.1 t.2 * (2 : ℝ) ^ ks *
                  (C_shift * (Real.exp (H * (Psi E lam u - u * PsiDeriv E lam u)) / (1 + u * Real.sqrt H))) := by
              apply Finset.sum_le_sum; intro ks hks
              obtain ⟨hks_lo, hks_hi⟩ := Finset.mem_Icc.mp hks
              obtain ⟨h2k_ge, _, hH_lo, hH_hi⟩ := dyadic_logLog_diff hX256 hks_lo hks_hi
              have hX'_ge : X0_fn t.1 t.2 ≤ (2 : ℝ) ^ ks :=
                le_trans hX0_t_le (le_trans (le_max_right 256 X0_adm) (le_trans hX_sq2 h2k_ge))
              let H' : ℝ := logLog ((2 : ℝ) ^ ks)
              have hlog4_le2 : Real.log 4 ≤ 2 := by
                have h4 : (4 : ℝ) ≤ Real.exp 2 := by
                  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
                  simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
                simpa using Real.log_le_log (by norm_num) h4
              have hH'_ge4 : 4 ≤ H' := by linarith
              have hsqH'_ge : Real.sqrt H / 2 ≤ Real.sqrt H' := by
                have h1 : H / 4 ≤ H' := by linarith
                have h2 := Real.sqrt_le_sqrt h1
                rw [Real.sqrt_div hH_pos.le, show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
                exact h2
              have hu_lo' : c₀ / Real.sqrt H' ≤ u := by
                dsimp only [c₀]
                have h1 : 1 / (2 * sigmaLambda E lam) / Real.sqrt H' ≤ 1 / (sigmaLambda E lam * Real.sqrt H) := by
                  rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
                  have := mul_le_mul_of_nonneg_left hsqH'_ge hsig_pos.le; linarith
                exact le_trans h1 hu_ge_invSig
              let q' : ℝ := (H - H') * PsiDeriv E lam u - C_ar
              have hq'_abs : |q'| ≤ Q_bd := by
                have h1 : |(H - H') * PsiDeriv E lam u| ≤ Real.log 4 * (K + 4) := by
                  rw [abs_mul, abs_of_nonneg (by linarith)]
                  exact mul_le_mul (by linarith) hPsiD_abs (abs_nonneg _) (Real.log_nonneg (by norm_num))
                have htri := abs_sub ((H - H') * PsiDeriv E lam u) C_ar
                rw [abs_of_nonneg hCar_nn] at htri
                dsimp only [q', Q_bd]; linarith
              have hup := hfn_up t.1 t.2 ((2 : ℝ) ^ ks) hX'_ge u q' hu_lo' huK hq'_abs
              have hy'_eq : H' * PsiDeriv E lam u + q' = H * PsiDeriv E lam u - C_ar := by dsimp only [q']; ring
              rw [hy'_eq] at hup
              have hden' : (1 / 2 : ℝ) * (1 + u * Real.sqrt H) ≤ 1 + u * Real.sqrt H' := by
                nlinarith only [hsqH'_ge, hu_pos]
              have hexp' : Real.exp (H' * Psi E lam u - u * (H * PsiDeriv E lam u - C_ar)) ≤
                  Real.exp (Real.log 4 * (K ^ 2 + 1) + K * C_ar) *
                    Real.exp (H * (Psi E lam u - u * PsiDeriv E lam u)) := by
                rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
                have hdiff : (H' * Psi E lam u - u * (H * PsiDeriv E lam u - C_ar)) -
                    H * (Psi E lam u - u * PsiDeriv E lam u) = (H' - H) * Psi E lam u + u * C_ar := by ring
                have h1 : |(H' - H) * Psi E lam u| ≤ Real.log 4 * (K ^ 2 + 1) := by
                  rw [abs_mul, abs_of_nonpos (by linarith)]
                  exact mul_le_mul (by linarith) hPsi_abs (abs_nonneg _) (Real.log_nonneg (by norm_num))
                have h2 : u * C_ar ≤ K * C_ar := mul_le_mul_of_nonneg_right huK hCar_nn
                linarith [(abs_le.mp h1).2]
              have hdiv' : Real.exp (H' * Psi E lam u - u * (H * PsiDeriv E lam u - C_ar)) / (1 + u * Real.sqrt H') ≤
                  C_shift * (Real.exp (H * (Psi E lam u - u * PsiDeriv E lam u)) / (1 + u * Real.sqrt H)) := by
                have h1 := div_le_div₀ (by positivity) hexp' (by positivity) hden'
                dsimp only [C_shift]
                calc _ ≤ _ := h1
                  _ = _ := by field_simp [(show (0 : ℝ) < 1 + u * Real.sqrt H by positivity).ne']
              exact le_trans hup (mul_le_mul_of_nonneg_left hdiv' (by have := hC_fn_pos t.1 t.2; positivity))
          _ = C_shift * C_fn t.1 t.2 *
                (Real.exp (H * (Psi E lam u - u * PsiDeriv E lam u)) / (1 + u * Real.sqrt H)) *
                ∑ ks ∈ Finset.Icc K_lo K_hi, (2 : ℝ) ^ ks := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ks _; ring
          _ ≤ C_shift * C_fn t.1 t.2 *
                (Real.exp (H * (Psi E lam u - u * PsiDeriv E lam u)) / (1 + u * Real.sqrt H)) * (2 * X) :=
              mul_le_mul_of_nonneg_left (sum_two_pow_dyadic_le (by linarith) K_lo)
                (by have := hC_fn_pos t.1 t.2; positivity)
          _ = 2 * C_shift * C_fn t.1 t.2 * target := by dsimp only [target]; ring
      calc (R_lg.card : ℝ) = ∑ _d ∈ R_lg, (1 : ℝ) := by simp
        _ ≤ ∑ d ∈ R_lg, ∑ t ∈ admSet.attach, ∑ ks ∈ Finset.Icc K_lo K_hi,
              ∑ d' ∈ coprimeProgFinset (Nat.lcm 8 (inp.N_twist t.1.1)) t.1.2.1 t.1.2.2 ((2 : ℝ) ^ ks),
                if d = t.1.1 * d' then F_in t ks d' else 0 := Finset.sum_le_sum hpt_cover
        _ ≤ ∑ t ∈ admSet.attach, ∑ ks ∈ Finset.Icc K_lo K_hi,
              ∑ d' ∈ coprimeProgFinset (Nat.lcm 8 (inp.N_twist t.1.1)) t.1.2.1 t.1.2.2 ((2 : ℝ) ^ ks),
                F_in t ks d' := hswap
        _ ≤ ∑ t ∈ admSet.attach, (2 * C_shift * C_fn t.1 t.2 * target) := Finset.sum_le_sum hbound_t
        _ = 2 * C_shift * C_sum_adm * target := by
            dsimp only [C_sum_adm]; rw [Finset.mul_sum, Finset.sum_mul]
    have htarget_nn : 0 ≤ target := by dsimp only [target]; positivity
    have hbig_le : C_big * target ≤ C_global * target :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) htarget_nn
    have hsum_eq : target + 2 * C_shift * C_sum_adm * target = C_big * target := by dsimp only [C_big]; ring
    linarith

end ShaTwistTails.Proofs
