-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Modified from the version 1 formalization. Earlier material retains its Apache-2.0 grant.
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.ExplicitFormula
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Proof of Proposition 3.1 (`maj:rh`)

Derives the smoothed RH upper bound
`log L_d ≤ P(x, d) + C_E (log X / log x)` for positive `N`, `2 ≤ x ≤ X` and fundamental
`d` in `dom` with `0 < |d| ≤ 3 X` and `Lval d > 0`, given `EllipticRHExplicitInput`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace ShaTwistTails.Proofs

lemma wSmooth_nonneg (x : ℝ) (n : ℕ) : 0 ≤ wSmooth x n := by
  unfold wSmooth
  apply mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (le_max_left _ _)

lemma wSmooth_le_one {x : ℝ} (hx : 1 < x) {n : ℕ} (hn : 1 ≤ n) :
    wSmooth x n ≤ 1 := by
  unfold wSmooth
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow : (n : ℝ) ^ (-(1 / Real.log x)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (by positivity |> fun h => neg_nonpos.mpr h)
  have hmax : max 0 (1 - Real.log (n : ℝ) / Real.log x) ≤ 1 := by
    apply max_le (by norm_num)
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have : 0 ≤ Real.log (n : ℝ) / Real.log x := div_nonneg hlogn hlogx.le
    linarith
  calc (n : ℝ) ^ (-(1 / Real.log x)) * max 0 (1 - Real.log (n : ℝ) / Real.log x)
      ≤ 1 * 1 := mul_le_mul hrpow hmax (le_max_left _ _) (by norm_num)
    _ = 1 := one_mul 1

lemma wSmooth_eq_zero_of_gt {x : ℝ} (hx : 1 < x) {n : ℕ} (hn : x < (n : ℝ)) :
    wSmooth x n = 0 := by
  unfold wSmooth
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hlt : Real.log x < Real.log (n : ℝ) := Real.log_lt_log (by linarith) hn
  have hle : 1 - Real.log (n : ℝ) / Real.log x ≤ 0 := by
    rw [sub_nonpos, one_le_div hlogx]
    exact hlt.le
  rw [max_eq_left hle, mul_zero]

lemma inv_rpow_three_halves_summable :
    Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
  simpa using Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 3 / 2 by norm_num)

lemma geom_prime_power_tail (p : ℕ) (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Finset.Icc 3 K, ((p : ℝ) ^ ((k : ℝ) / 2))⁻¹ ≤
      4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hsq : Real.sqrt (p : ℝ) ≥ Real.sqrt 2 := Real.sqrt_le_sqrt hp2
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr_pos : 0 < (Real.sqrt (p : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hp_pos)
  have hr_le : (Real.sqrt (p : ℝ))⁻¹ ≤ 3 / 4 := by
    have h43 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h43p : (4 / 3 : ℝ) ≤ Real.sqrt (p : ℝ) := le_trans h43 hsq
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 3) h43p
    linarith
  have hterm : ∀ k ∈ Finset.Icc 3 K,
      ((p : ℝ) ^ ((k : ℝ) / 2))⁻¹ =
        ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((Real.sqrt (p : ℝ))⁻¹) ^ (k - 3) := by
    intro k hk
    have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsplit : (k : ℝ) / 2 = (3 / 2 : ℝ) + ((k - 3 : ℕ) : ℝ) / 2 := by
      rw [Nat.cast_sub hk3]; ring
    rw [hsplit, Real.rpow_add hp_pos, mul_inv]
    congr 1
    rw [Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast ((p : ℝ) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul hp_pos.le]
    congr 2; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hgeom : ∑ k ∈ Finset.Icc 3 K, ((Real.sqrt (p : ℝ))⁻¹) ^ (k - 3) ≤ 4 := by
    have hreidx : ∑ k ∈ Finset.Icc 3 K, ((Real.sqrt (p : ℝ))⁻¹) ^ (k - 3) ≤
        ∑ m ∈ Finset.range (K + 1), ((3 / 4 : ℝ)) ^ m := by
      calc ∑ k ∈ Finset.Icc 3 K, ((Real.sqrt (p : ℝ))⁻¹) ^ (k - 3)
          ≤ ∑ k ∈ Finset.Icc 3 K, ((3 / 4 : ℝ)) ^ (k - 3) :=
            Finset.sum_le_sum fun k _ => pow_le_pow_left₀ hr_pos.le hr_le _
        _ ≤ ∑ m ∈ Finset.range (K + 1), ((3 / 4 : ℝ)) ^ m := by
            have hinj : ∀ k₁ ∈ Finset.Icc 3 K, ∀ k₂ ∈ Finset.Icc 3 K,
                k₁ - 3 = k₂ - 3 → k₁ = k₂ := by
              intro k₁ h1 k₂ h2 heq
              have := (Finset.mem_Icc.mp h1).1
              have := (Finset.mem_Icc.mp h2).1
              omega
            have hsub : (Finset.Icc 3 K).image (fun k => k - 3) ⊆ Finset.range (K + 1) := by
              intro m hm
              rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
              have := (Finset.mem_Icc.mp hk).2
              exact Finset.mem_range.mpr (by omega)
            rw [← Finset.sum_image hinj]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    calc ∑ k ∈ Finset.Icc 3 K, ((Real.sqrt (p : ℝ))⁻¹) ^ (k - 3)
        ≤ ∑ m ∈ Finset.range (K + 1), ((3 / 4 : ℝ)) ^ m := hreidx
      _ = ((3 / 4 : ℝ) ^ (K + 1) - 1) / (3 / 4 - 1) :=
          geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1) (K + 1)
      _ = (1 - (3 / 4 : ℝ) ^ (K + 1)) / (1 - 3 / 4) := by ring
      _ ≤ 1 / (1 - 3 / 4) := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          have : 0 ≤ (3 / 4 : ℝ) ^ (K + 1) := by positivity
          linarith
      _ = 4 := by norm_num
  have hpos : 0 ≤ ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by positivity
  nlinarith

/-- Sum of `|b_d n * w_x(n) / (√n log n)|` over all prime powers `n = p^k ≤ x` with `k ≥ 3`
or `p ∈ B` is uniformly bounded by a constant depending only on `B`. -/
lemma higher_and_bad_prime_power_bound (B : Finset ℕ) :
    ∃ C_tail : ℝ, 0 ≤ C_tail ∧
      ∀ (x : ℝ), 2 ≤ x →
      ∀ (b_d : ℕ → ℝ), (∀ n : ℕ, 1 ≤ n → |b_d n| ≤ 2 * ArithmeticFunction.vonMangoldt n) →
        ∑ n ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun n =>
            ¬ (n.Prime ∧ n ∉ B) ∧ ¬ (∃ p : ℕ, p.Prime ∧ p ∉ B ∧ n = p ^ 2)),
          |b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))| ≤ C_tail := by
  let S_inf : ℝ := ∑' m : ℕ, ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hS_nonneg : 0 ≤ S_inf := tsum_nonneg fun _ => by positivity
  refine ⟨8 * S_inf + 4 * (B.card : ℝ), by positivity, ?_⟩
  intro x hx b_d hb
  have hx1 : 1 < x := by linarith
  -- Every n in Icc 2 ⌊x⌋₊ with vonMangoldt n ≠ 0 is a prime power p^k with p prime, k ≥ 1.
  -- Split into (a) p ∈ B, k ∈ {1, 2} (at most 2 * B.card terms, each ≤ 2) and (b) k ≥ 3.
  let Fset := (Finset.Icc 2 ⌊x⌋₊).filter (fun n =>
      ¬ (n.Prime ∧ n ∉ B) ∧ ¬ (∃ p : ℕ, p.Prime ∧ p ∉ B ∧ n = p ^ 2))
  let bad12 := Fset.filter (fun n => ∃ p ∈ B, n = p ∨ n = p ^ 2)
  let high3 := Fset.filter (fun n => ¬ ∃ p ∈ B, n = p ∨ n = p ^ 2)
  have hsplit : ∑ n ∈ Fset, |b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))| =
      (∑ n ∈ bad12, |b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))|) +
      (∑ n ∈ high3, |b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))|) := by
    rw [← Finset.sum_filter_add_sum_filter_not Fset (fun n => ∃ p ∈ B, n = p ∨ n = p ^ 2)]
  rw [hsplit]
  have hterm_le : ∀ n ∈ Fset,
      |b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))| ≤
        2 * ArithmeticFunction.vonMangoldt n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hsqrt_pos hlog_pos),
      abs_of_nonneg (wSmooth_nonneg x n)]
    apply div_le_div_of_nonneg_right _ (mul_pos hsqrt_pos hlog_pos).le
    calc |b_d n| * wSmooth x n
        ≤ (2 * ArithmeticFunction.vonMangoldt n) * 1 :=
          mul_le_mul (hb n (by omega)) (wSmooth_le_one hx1 (by omega)) (wSmooth_nonneg x n)
            (mul_nonneg (by norm_num) ArithmeticFunction.vonMangoldt_nonneg)
      _ = 2 * ArithmeticFunction.vonMangoldt n := mul_one _
  -- Bound bad12: at most 2 * B.card terms, each ≤ 2
  have hbad12 : ∑ n ∈ bad12, |b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))| ≤
      4 * (B.card : ℝ) := by
    have hcard : bad12.card ≤ 2 * B.card := by
      have hsub : bad12 ⊆ B ∪ B.image (fun p => p ^ 2) := by
        intro n hn
        rcases (Finset.mem_filter.mp hn).2 with ⟨p, hpB, rfl | rfl⟩
        · exact Finset.mem_union_left _ hpB
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hpB)
      calc bad12.card ≤ (B ∪ B.image (fun p => p ^ 2)).card := Finset.card_le_card hsub
        _ ≤ B.card + (B.image (fun p => p ^ 2)).card := Finset.card_union_le _ _
        _ ≤ B.card + B.card := Nat.add_le_add_left Finset.card_image_le _
        _ = 2 * B.card := by omega
    have heach : ∀ n ∈ bad12,
        |b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))| ≤ 2 := by
      intro n hn
      have hnF : n ∈ Fset := (Finset.mem_filter.mp hn).1
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnF).1).1
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hsqrt_ge1 : 1 ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        exact_mod_cast (by omega : 1 ≤ n)
      have hvm : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      calc |b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))|
          ≤ 2 * ArithmeticFunction.vonMangoldt n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) :=
            hterm_le n hnF
        _ ≤ 2 * Real.log (n : ℝ) / (1 * Real.log (n : ℝ)) := by
            apply div_le_div₀ (by positivity) (by linarith) (by positivity)
            exact mul_le_mul_of_nonneg_right hsqrt_ge1 hlog_pos.le
        _ = 2 := by field_simp [hlog_pos.ne']
    calc ∑ n ∈ bad12, |b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))|
        ≤ ∑ _n ∈ bad12, (2 : ℝ) := Finset.sum_le_sum heach
      _ = (bad12.card : ℝ) * 2 := by simp
      _ ≤ ((2 * B.card : ℕ) : ℝ) * 2 := by
          gcongr
      _ = 4 * (B.card : ℝ) := by push_cast; ring
  -- Bound high3: any nonzero term has n = p^k with p prime, k ≥ 3,
  -- and term ≤ 2 / (p^(k/2))
  have hhigh3 : ∑ n ∈ high3, |b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))| ≤
      8 * S_inf := by
    let P := Nat.primesLE ⌊x⌋₊
    let K := ⌊x⌋₊
    -- Every n ∈ high3 with vonMangoldt n ≠ 0 is p^k for p ∈ P and k ∈ Icc 3 K
    have hmap_bound :
        ∑ n ∈ high3, |b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))| ≤
          ∑ p ∈ P, ∑ k ∈ Finset.Icc 3 K, 2 * ((p : ℝ) ^ ((k : ℝ) / 2))⁻¹ := by
      -- Map each n ∈ high3 that is a prime power p^k (k ≥ 3) to (p, k) ∈ P ×ˢ Icc 3 K
      let g : ℕ × ℕ → ℕ := fun pk => pk.1 ^ pk.2
      have hsub : high3.filter (fun n => IsPrimePow n) ⊆ (P ×ˢ Finset.Icc 3 K).image g := by
        intro n hn
        have hn_hi := (Finset.mem_filter.mp hn).1
        have hpp := (Finset.mem_filter.mp hn).2
        have hnF := (Finset.mem_filter.mp hn_hi).1
        have hnotbad := (Finset.mem_filter.mp hn_hi).2
        have hnI := (Finset.mem_filter.mp hnF).1
        have hnot1 := (Finset.mem_filter.mp hnF).2.1
        have hnot2 := (Finset.mem_filter.mp hnF).2.2
        have hn_le : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hnI).2
        rw [isPrimePow_nat_iff] at hpp
        obtain ⟨p, k, hp, hkpos, hpk⟩ := hpp
        have hk3 : 3 ≤ k := by
          by_contra hlt
          push_neg at hlt
          interval_cases k
          · -- k = 1: n = p
            have hnp : n = p := by simpa using hpk.symm
            by_cases hpB : p ∈ B
            · exact hnotbad ⟨p, hpB, Or.inl hnp⟩
            · exact hnot1 ⟨hnp ▸ hp, hnp ▸ hpB⟩
          · -- k = 2: n = p^2
            have hnp : n = p ^ 2 := hpk.symm
            by_cases hpB : p ∈ B
            · exact hnotbad ⟨p, hpB, Or.inr hnp⟩
            · exact hnot2 ⟨p, hp, hpB, hnp⟩
        have hp_le : p ≤ ⌊x⌋₊ := by
          have : p ≤ p ^ k := Nat.le_self_pow (by omega) p
          omega
        have hk_le : k ≤ ⌊x⌋₊ := by
          have : k < 2 ^ k := Nat.lt_two_pow_self
          have : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
          omega
        refine Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr ⟨?_, ?_⟩, hpk⟩
        · exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hp_le, hp⟩
        · exact Finset.mem_Icc.mpr ⟨hk3, hk_le⟩
      have hzero : ∀ n ∈ high3, ¬ IsPrimePow n →
          |b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))| = 0 := by
        intro n hn hnot
        have hnF := (Finset.mem_filter.mp hn).1
        have hle := hterm_le n hnF
        have hvm0 : ArithmeticFunction.vonMangoldt n = 0 :=
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot
        rw [hvm0, mul_zero, zero_div] at hle
        exact le_antisymm hle (abs_nonneg _)
      have hfilt : ∑ n ∈ high3, |b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))| =
          ∑ n ∈ high3.filter IsPrimePow, |b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))| := by
        symm
        exact Finset.sum_filter_of_ne (fun n hn hne => by
          by_contra hnot; exact hne (hzero n hn hnot))
      rw [hfilt]
      -- Bound each filtered n by 2 * (n^(1/2))⁻¹ and use image over P ×ˢ Icc 3 K
      have hbound_n : ∀ n ∈ high3.filter IsPrimePow,
          |b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))| ≤
            2 * (Real.sqrt (n : ℝ))⁻¹ := by
        intro n hn
        have hnF := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnF).1).1
        have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hvm : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log
        calc |b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))|
            ≤ 2 * ArithmeticFunction.vonMangoldt n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) :=
              hterm_le n hnF
          _ ≤ 2 * Real.log (n : ℝ) / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
              apply div_le_div_of_nonneg_right (by linarith) (mul_pos hsqrt_pos hlog_pos).le
          _ = 2 * (Real.sqrt (n : ℝ))⁻¹ := by
              field_simp [hsqrt_pos.ne', hlog_pos.ne']
      calc ∑ n ∈ high3.filter IsPrimePow,
              |b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))|
          ≤ ∑ n ∈ high3.filter IsPrimePow, 2 * (Real.sqrt (n : ℝ))⁻¹ :=
            Finset.sum_le_sum hbound_n
        _ ≤ ∑ n ∈ (P ×ˢ Finset.Icc 3 K).image g, 2 * (Real.sqrt (n : ℝ))⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ ∑ pk ∈ P ×ˢ Finset.Icc 3 K, 2 * (Real.sqrt ((g pk : ℕ) : ℝ))⁻¹ :=
            Finset.sum_image_le_of_nonneg fun _ _ => by positivity
        _ = ∑ p ∈ P, ∑ k ∈ Finset.Icc 3 K, 2 * ((p : ℝ) ^ ((k : ℝ) / 2))⁻¹ := by
            rw [Finset.sum_product]
            apply Finset.sum_congr rfl
            intro p hp
            apply Finset.sum_congr rfl
            intro k _
            have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
            dsimp only [g]
            rw [Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp0]
            ring_nf
    calc ∑ n ∈ high3, |b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))|
        ≤ ∑ p ∈ P, ∑ k ∈ Finset.Icc 3 K, 2 * ((p : ℝ) ^ ((k : ℝ) / 2))⁻¹ := hmap_bound
      _ = ∑ p ∈ P, 2 * ∑ k ∈ Finset.Icc 3 K, ((p : ℝ) ^ ((k : ℝ) / 2))⁻¹ := by
          apply Finset.sum_congr rfl; intro p _; rw [← Finset.mul_sum]
      _ ≤ ∑ p ∈ P, 2 * (4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp2 : 2 ≤ p := (Nat.mem_primesBelow.mp hp).2.two_le
          exact mul_le_mul_of_nonneg_left (geom_prime_power_tail p hp2 K) (by norm_num)
      _ = 8 * ∑ p ∈ P, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ 8 * S_inf := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact inv_rpow_three_halves_summable.sum_le_tsum P (fun _ _ => by positivity)
  linarith

private lemma prime_pow_minFac {q m : ℕ} (hq : q.Prime) (hm : 0 < m) :
    (q ^ m).minFac = q := by
  have hne1 : q ^ m ≠ 1 := by
    have h2 : 2 ≤ q := hq.two_le
    have : 2 ≤ q ^ m := le_trans h2 (Nat.le_self_pow hm.ne' q)
    omega
  have hmp : (q ^ m).minFac.Prime := Nat.minFac_prime hne1
  have hdvd : (q ^ m).minFac ∣ q := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (q ^ m))
  exact (Nat.prime_dvd_prime_iff_eq hmp hq).mp hdvd

private lemma satakeCoeff_prime (E : ShortEllipticCurve) {α β : ℕ → ℂ} {d : ℤ} {p : ℕ}
    (hp : p.Prime) (hsum : α p + β p = ((E.ap p * (chiQuad d p : ℝ) : ℝ) : ℂ)) :
    satakeCoeff α β p = E.ap p * (chiQuad d p : ℝ) * Real.log (p : ℝ) := by
  unfold satakeCoeff
  rw [if_pos hp.isPrimePow]
  dsimp only
  rw [hp.minFac_eq, hp.factorization_self, pow_one, pow_one, hsum, Complex.ofReal_re]

private lemma satakeCoeff_prime_sq (E : ShortEllipticCurve) {α β : ℕ → ℂ} {d : ℤ} {p : ℕ}
    (hp : p.Prime)
    (hsum : α p + β p = ((E.ap p * (chiQuad d p : ℝ) : ℝ) : ℂ))
    (hprod : α p * β p = (((chiQuad d p : ℝ) ^ 2 : ℝ) : ℂ)) :
    satakeCoeff α β (p ^ 2) =
      ((E.ap p) ^ 2 - 2) * ((chiQuad d p : ℝ) ^ 2) * Real.log (p : ℝ) := by
  unfold satakeCoeff
  have hpp : IsPrimePow (p ^ 2) := hp.isPrimePow.pow (by norm_num)
  have hmin : (p ^ 2).minFac = p := prime_pow_minFac hp (by norm_num)
  have hfac : (p ^ 2).factorization p = 2 := by
    rw [hp.factorization_pow, Finsupp.single_eq_same]
  rw [if_pos hpp]
  dsimp only
  rw [hmin, hfac]
  have hsq_id : (α p) ^ 2 + (β p) ^ 2 = (α p + β p) ^ 2 - 2 * (α p * β p) := by ring
  rw [hsq_id, hsum, hprod]
  have hcast : (((E.ap p * (chiQuad d p : ℝ) : ℝ) : ℂ) ^ 2 -
      2 * (((chiQuad d p : ℝ) ^ 2 : ℝ) : ℂ)) =
      ((((E.ap p) ^ 2 - 2) * (chiQuad d p : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.ofReal_re]

private lemma satakeCoeff_abs_le {α β : ℕ → ℂ}
    (hnorm : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ 1 ∧ ‖β p‖ ≤ 1) :
    ∀ n : ℕ, 1 ≤ n → |satakeCoeff α β n| ≤ 2 * ArithmeticFunction.vonMangoldt n := by
  intro n _
  unfold satakeCoeff
  split_ifs with hpp
  · rcases hpp with ⟨q, m, hq_p, hm, hqm⟩
    have hq : q.Prime := Nat.prime_iff.mpr hq_p
    subst hqm
    dsimp only
    have hmin : (q ^ m).minFac = q := prime_pow_minFac hq hm
    have hfac : (q ^ m).factorization q = m := by
      rw [hq.factorization_pow, Finsupp.single_eq_same]
    have hvm : ArithmeticFunction.vonMangoldt (q ^ m) = Real.log (q : ℝ) := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow hm.ne',
        ArithmeticFunction.vonMangoldt_apply_prime hq]
    have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq.one_le)
    obtain ⟨hα, hβ⟩ := hnorm q hq
    have hre_le : |((α q) ^ m + (β q) ^ m).re| ≤ 2 := by
      calc |((α q) ^ m + (β q) ^ m).re|
          ≤ ‖(α q) ^ m + (β q) ^ m‖ := Complex.abs_re_le_norm _
        _ ≤ ‖(α q) ^ m‖ + ‖(β q) ^ m‖ := norm_add_le _ _
        _ = ‖α q‖ ^ m + ‖β q‖ ^ m := by rw [norm_pow, norm_pow]
        _ ≤ 1 ^ m + 1 ^ m :=
            add_le_add (pow_le_pow_left₀ (norm_nonneg _) hα m)
              (pow_le_pow_left₀ (norm_nonneg _) hβ m)
        _ = 2 := by norm_num
    rw [hmin, hfac, hvm, abs_mul, abs_of_nonneg hlog_nn]
    exact mul_le_mul_of_nonneg_right hre_le hlog_nn
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) ArithmeticFunction.vonMangoldt_nonneg

private lemma integral_rpow_neg {a u v : ℝ} (ha : 1 < a) :
    ∫ s in u..v, a ^ (-s) = (a ^ (-u) - a ^ (-v)) / Real.log a := by
  have ha_pos : 0 < a := by linarith
  have hlog_pos : 0 < Real.log a := Real.log_pos ha
  have hfun : (fun s : ℝ => a ^ (-s)) = fun s : ℝ => Real.exp (-Real.log a * s) := by
    ext s; rw [Real.rpow_def_of_pos ha_pos]; congr 1; ring
  rw [hfun]
  have hderiv : ∀ s ∈ Set.uIcc u v,
      HasDerivAt (fun t : ℝ => -Real.exp (-Real.log a * t) / Real.log a)
        (Real.exp (-Real.log a * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => -Real.log a * t) (-Real.log a) s := by
      simpa using (hasDerivAt_id s).const_mul (-Real.log a)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-Real.log a * t))
        (Real.exp (-Real.log a * s) * (-Real.log a)) s := h1.exp
    have h3 := (h2.neg).div_const (Real.log a)
    convert h3 using 1
    field_simp [hlog_pos.ne']
  have hcont : Continuous (fun s : ℝ => Real.exp (-Real.log a * s)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v)]
  rw [Real.rpow_def_of_pos ha_pos, Real.rpow_def_of_pos ha_pos]
  have h1 : Real.log a * -u = -Real.log a * u := by ring
  have h2 : Real.log a * -v = -Real.log a * v := by ring
  rw [h1, h2]; ring

private lemma tendsto_rpow_neg_atTop {a : ℝ} (ha : 1 < a) :
    Filter.Tendsto (fun M : ℝ => a ^ (-M)) Filter.atTop (nhds 0) := by
  have ha_pos : 0 < a := by linarith
  have hlog_pos : 0 < Real.log a := Real.log_pos ha
  have hfun : (fun M : ℝ => a ^ (-M)) = fun M : ℝ => Real.exp (-Real.log a * M) := by
    ext M; rw [Real.rpow_def_of_pos ha_pos]; congr 1; ring
  rw [hfun]
  exact Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlog_pos) Filter.tendsto_id)

/-- Proof of **Proposition 3.1 (`maj:rh`)**. -/
theorem prop_3_1_rh_majorant_proof (E : ShortEllipticCurve) (B : Finset ℕ) (N : ℕ) (hN : 0 < N)
    (dom : ℤ → Prop) (Lval : ℤ → ℝ) (rh : EllipticRHExplicitInput E B N dom Lval) :
    ∃ C_E : ℝ, 0 < C_E ∧ ∀ X : ℝ, 2 ≤ X →
      ∀ d : ℤ, Int.IsFundamentalDiscr d → dom d → (|d| : ℝ) ≤ 3 * X → 0 < Lval d →
      ∀ x : ℝ, 2 ≤ x → x ≤ X →
        Real.log (Lval d) ≤ P_sum E B x d + C_E * (Real.log X / Real.log x) := by
  obtain ⟨C_Γ, C_M, hCΓ, hCM, hdata⟩ := rh.analytic_data hN
  obtain ⟨C_tail, hC_tail_nonneg, htail⟩ := higher_and_bad_prime_power_bound B
  let C_const : ℝ := 2 * |Real.log (Real.sqrt (N : ℝ) * 3 / (2 * Real.pi))| +
      2 + 2 * C_Γ + C_M + C_tail + 1
  have hC_pos : 0 < C_const := by
    have h1 := hCΓ; have h2 := hCM
    have h4 : 0 ≤ |Real.log (Real.sqrt (N : ℝ) * 3 / (2 * Real.pi))| := abs_nonneg _
    linarith
  refine ⟨C_const / Real.log 2 + C_const, by positivity, ?_⟩
  intro X hX d hd hdom hd_le hL x hx hxX
  have hx1 : 1 < x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlog2 hlogx
  have hlogX_ge : Real.log x ≤ Real.log X := Real.log_le_log (by linarith) hxX
  have hratio_ge1 : 1 ≤ Real.log X / Real.log x := (one_le_div hlogx_pos).mpr hlogX_ge
  obtain ⟨α, β, logL, D_L, D_L', γ, hnorm, hsat, hlogL_half, hlogL_cont, hlogL_deriv,
    hDL_deriv, hDL'_cont, hlogL_lim, hDL_lim, hγ_sum, hHad_id, hMellin⟩ :=
    hdata d hd hdom hL
  let Q : ℝ := Real.sqrt (N : ℝ) * (|d| : ℝ) / (2 * Real.pi)
  let s₀ : ℝ := 1 / 2 + 1 / Real.log x
  have hs0_gt : (1 / 2 : ℝ) < s₀ := by dsimp only [s₀]; linarith [div_pos one_pos hlogx_pos]
  have hs0_le : s₀ ≤ 1 / 2 + 1 / Real.log 2 := by
    dsimp only [s₀]
    linarith [one_div_le_one_div_of_le hlog2 hlogx]
  let b_d : ℕ → ℝ := satakeCoeff α β
  have hbp : ∀ p : ℕ, p.Prime → p ∉ B →
      b_d p = E.ap p * (chiQuad d p : ℝ) * Real.log (p : ℝ) :=
    fun p hp hpB => satakeCoeff_prime E hp (hsat p hp hpB).1
  have hbp2 : ∀ p : ℕ, p.Prime → p ∉ B →
      b_d (p ^ 2) = ((E.ap p) ^ 2 - 2) * ((chiQuad d p : ℝ) ^ 2) * Real.log (p : ℝ) :=
    fun p hp hpB => satakeCoeff_prime_sq E hp (hsat p hp hpB).1 (hsat p hp hpB).2
  have hbn : ∀ n : ℕ, 1 ≤ n → |b_d n| ≤ 2 * ArithmeticFunction.vonMangoldt n :=
    satakeCoeff_abs_le hnorm
  -- Step 1: Hadamard integration bound via Mean Value Theorem on [1/2, s₀]
  have hHad_int : Real.log (Lval d) ≤ logL s₀ + (Real.log Q + C_Γ) / Real.log x := by
    have hcont_Icc : ContinuousOn logL (Set.Icc (1 / 2 : ℝ) s₀) :=
      hlogL_cont.mono fun s hs => hs.1
    have hderiv_Ioo : ∀ s ∈ Set.Ioo (1 / 2 : ℝ) s₀, HasDerivAt logL (-D_L s) s :=
      fun s hs => hlogL_deriv s hs.1
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope logL (fun s => -D_L s)
      hs0_gt hcont_Icc hderiv_Ioo
    have hc_le : c ≤ 1 / 2 + 1 / Real.log 2 := le_trans hc_mem.2.le hs0_le
    have hDc_le : D_L c ≤ Real.log Q + C_Γ := by
      have h1 := hHad_id c hc_mem.1 hc_le
      have hZ_nn : 0 ≤ ∑' k : ℕ, (c - 1 / 2) / ((c - 1 / 2) ^ 2 + (γ k) ^ 2) :=
        tsum_nonneg fun k => div_nonneg (by linarith [hc_mem.1]) (by positivity)
      linarith
    have hsub : s₀ - 1 / 2 = 1 / Real.log x := by dsimp only [s₀]; ring
    rw [hlogL_half, hsub] at hc_eq
    have hinv_pos : (0 : ℝ) < 1 / Real.log x := by positivity
    have hmul : logL s₀ - Real.log (Lval d) = -D_L c * (1 / Real.log x) := by
      have h1 := (div_eq_iff hinv_pos.ne').mp hc_eq.symm
      linarith
    have hbound : -(Real.log Q + C_Γ) * (1 / Real.log x) ≤ -D_L c * (1 / Real.log x) :=
      mul_le_mul_of_nonneg_right (by linarith) hinv_pos.le
    have hdiv_eq : (Real.log Q + C_Γ) * (1 / Real.log x) = (Real.log Q + C_Γ) / Real.log x := by
      ring
    linarith
  -- Step 2: Integrate the unintegrated Mellin explicit formula on [s₀, M] and send M → ∞
  let Z_pos : ℝ := ∑' k : ℕ, (s₀ - 1 / 2) / ((s₀ - 1 / 2) ^ 2 + (γ k) ^ 2)
  have hZ_nn : 0 ≤ Z_pos :=
    tsum_nonneg fun k => div_nonneg (by linarith [hs0_gt]) (by positivity)
  have hZ_rel : ∑' k : ℕ, 1 / ((s₀ - 1 / 2) ^ 2 + (γ k) ^ 2) = Z_pos * Real.log x := by
    have hsub : s₀ - 1 / 2 = (Real.log x)⁻¹ := by dsimp only [s₀]; ring
    have hfact : (fun k : ℕ => (s₀ - 1 / 2) / ((s₀ - 1 / 2) ^ 2 + (γ k) ^ 2)) =
        fun k : ℕ => (Real.log x)⁻¹ * (1 / ((s₀ - 1 / 2) ^ 2 + (γ k) ^ 2)) := by
      ext k; rw [hsub]; ring
    dsimp only [Z_pos]
    rw [hfact, tsum_mul_left]
    field_simp [hlogx_pos.ne']
  have hMellin_int :
      logL s₀ ≤ (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))) +
        D_L s₀ / Real.log x + (Z_pos + C_M) * Real.exp (-1) / Real.log x := by
    -- LHS(M) → target as M → ∞, and LHS(M) ≤ (Z_pos + C_M) * exp(-1) / log x for all M ≥ s₀
    let lhs (M : ℝ) : ℝ :=
      (logL s₀ - logL M) - (D_L s₀ - D_L M) / Real.log x -
        ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          b_d n * ((n : ℝ) ^ (-s₀) - (n : ℝ) ^ (-M)) * Real.log (x / (n : ℝ)) /
            (Real.log (n : ℝ) * Real.log x)
    have hlim_term : ∀ n ∈ Finset.Icc 2 ⌊x⌋₊,
        Filter.Tendsto (fun M : ℝ =>
            b_d n * ((n : ℝ) ^ (-s₀) - (n : ℝ) ^ (-M)) * Real.log (x / (n : ℝ)) /
              (Real.log (n : ℝ) * Real.log x))
          Filter.atTop
          (nhds (b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)))) := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_le : n ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hn).2
      have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hn_le_x : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn_le) (Nat.floor_le hx_pos.le)
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
      have htarget_eq :
          b_d n * ((n : ℝ) ^ (-s₀) - 0) * Real.log (x / (n : ℝ)) /
            (Real.log (n : ℝ) * Real.log x) =
          b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
        unfold wSmooth
        have h1m_nn : 0 ≤ 1 - Real.log (n : ℝ) / Real.log x := by
          have : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log hn_pos hn_le_x
          rw [sub_nonneg, div_le_one hlogx_pos]; exact this
        rw [max_eq_right h1m_nn, Real.log_div hx_pos.ne' hn_pos.ne']
        have hrpow : (n : ℝ) ^ (-s₀) = (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) ^ (-(1 / Real.log x)) := by
          dsimp only [s₀]
          rw [show -(1 / 2 + 1 / Real.log x) = -(1 / 2 : ℝ) + -(1 / Real.log x) by ring,
            Real.rpow_add hn_pos, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
        rw [hrpow, sub_zero]
        have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        field_simp [hlogn_pos.ne', hlogx_pos.ne', hsq_ne]
      rw [← htarget_eq]
      have h1 : Filter.Tendsto (fun M : ℝ => b_d n * ((n : ℝ) ^ (-s₀) - (n : ℝ) ^ (-M)))
          Filter.atTop (nhds (b_d n * ((n : ℝ) ^ (-s₀) - 0))) :=
        ((tendsto_const_nhds (x := (n : ℝ) ^ (-s₀))).sub (tendsto_rpow_neg_atTop hn_gt1)).const_mul (b_d n)
      have h2 := (h1.mul_const (Real.log (x / (n : ℝ)))).div_const (Real.log (n : ℝ) * Real.log x)
      exact h2
    have hlim_lhs :
        Filter.Tendsto lhs Filter.atTop
          (nhds (logL s₀ - D_L s₀ / Real.log x -
            ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
              b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)))) := by
      have h1 : Filter.Tendsto (fun M : ℝ => logL s₀ - logL M) Filter.atTop (nhds (logL s₀ - 0)) :=
        tendsto_const_nhds.sub hlogL_lim
      have h2 : Filter.Tendsto (fun M : ℝ => (D_L s₀ - D_L M) / Real.log x) Filter.atTop
          (nhds ((D_L s₀ - 0) / Real.log x)) :=
        (tendsto_const_nhds.sub hDL_lim).div_const (Real.log x)
      have h3 := tendsto_finset_sum (Finset.Icc 2 ⌊x⌋₊) hlim_term
      have hsub := (h1.sub h2).sub h3
      simpa only [sub_zero] using hsub
    have hbound_M : ∀ᶠ M : ℝ in Filter.atTop,
        lhs M ≤ (Z_pos + C_M) * Real.exp (-1) / Real.log x := by
      filter_upwards [Filter.eventually_ge_atTop s₀] with M hMs0
      let F (s : ℝ) : ℝ :=
        (∑ n ∈ Finset.Icc 2 ⌊x⌋₊, b_d n * (n : ℝ) ^ (-s) * Real.log (x / (n : ℝ))) -
          (D_L s * Real.log x + D_L' s)
      have hDL_cont : ContinuousOn D_L (Set.uIcc s₀ M) := by
        rw [Set.uIcc_of_le hMs0]
        intro s hs
        exact (hDL_deriv s (lt_of_lt_of_le hs0_gt hs.1)).continuousAt.continuousWithinAt
      have hDL'_cont_u : ContinuousOn D_L' (Set.uIcc s₀ M) := by
        rw [Set.uIcc_of_le hMs0]
        exact hDL'_cont.mono fun s hs => lt_of_lt_of_le hs0_gt hs.1
      have hsum_cont : ContinuousOn
          (fun s : ℝ => ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, b_d n * (n : ℝ) ^ (-s) * Real.log (x / (n : ℝ)))
          (Set.uIcc s₀ M) := by
        apply continuousOn_finset_sum
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : 0 < n)
        have hcont : Continuous (fun s : ℝ => b_d n * (n : ℝ) ^ (-s) * Real.log (x / (n : ℝ))) := by
          have hfun : (fun s : ℝ => b_d n * (n : ℝ) ^ (-s) * Real.log (x / (n : ℝ))) =
              fun s : ℝ => (b_d n * Real.log (x / (n : ℝ))) * Real.exp (-Real.log (n : ℝ) * s) := by
            ext s; rw [Real.rpow_def_of_pos hn_pos]; ring_nf
          rw [hfun]; fun_prop
        exact hcont.continuousOn
      have hsum_int : ∀ n ∈ Finset.Icc 2 ⌊x⌋₊,
          IntervalIntegrable (fun s : ℝ => b_d n * (n : ℝ) ^ (-s) * Real.log (x / (n : ℝ)))
            MeasureTheory.volume s₀ M := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : 0 < n)
        have hcont : Continuous (fun s : ℝ => b_d n * (n : ℝ) ^ (-s) * Real.log (x / (n : ℝ))) := by
          have hfun : (fun s : ℝ => b_d n * (n : ℝ) ^ (-s) * Real.log (x / (n : ℝ))) =
              fun s : ℝ => (b_d n * Real.log (x / (n : ℝ))) * Real.exp (-Real.log (n : ℝ) * s) := by
            ext s; rw [Real.rpow_def_of_pos hn_pos]; ring_nf
          rw [hfun]; fun_prop
        exact hcont.intervalIntegrable s₀ M
      have hF_cont : ContinuousOn F (Set.uIcc s₀ M) :=
        hsum_cont.sub ((hDL_cont.mul continuousOn_const).add hDL'_cont_u)
      have hF_eval : ∫ s in s₀..M, F s =
          (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
            b_d n * ((n : ℝ) ^ (-s₀) - (n : ℝ) ^ (-M)) * Real.log (x / (n : ℝ)) / Real.log (n : ℝ)) -
          ((logL s₀ - logL M) * Real.log x - (D_L s₀ - D_L M)) := by
        dsimp only [F]
        have hDL_sum_cont : ContinuousOn (fun s : ℝ => D_L s * Real.log x + D_L' s) (Set.uIcc s₀ M) :=
          (hDL_cont.mul continuousOn_const).add hDL'_cont_u
        rw [intervalIntegral.integral_sub hsum_cont.intervalIntegrable hDL_sum_cont.intervalIntegrable]
        congr 1
        · rw [intervalIntegral.integral_finsetSum hsum_int]
          apply Finset.sum_congr rfl; intro n hn
          have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
          have hrew : (fun s : ℝ => b_d n * (n : ℝ) ^ (-s) * Real.log (x / (n : ℝ))) =
              fun s : ℝ => (b_d n * Real.log (x / (n : ℝ))) * (n : ℝ) ^ (-s) := by ext s; ring
          rw [hrew, intervalIntegral.integral_const_mul, integral_rpow_neg hn_gt1]; ring
        · have hderiv_rhs : ∀ s ∈ Set.uIcc s₀ M,
              HasDerivAt (fun t : ℝ => -logL t * Real.log x + D_L t)
                (D_L s * Real.log x + D_L' s) s := by
            intro s hs
            rw [Set.uIcc_of_le hMs0] at hs
            have hs_gt : (1 / 2 : ℝ) < s := lt_of_lt_of_le hs0_gt hs.1
            have h1 := ((hlogL_deriv s hs_gt).neg.mul_const (Real.log x)).add (hDL_deriv s hs_gt)
            convert h1 using 1; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_rhs hDL_sum_cont.intervalIntegrable]
          ring
      -- Bound |∫_{s₀}^M F s| ≤ (Z_pos + C_M) * exp(-1)
      have hG_int : IntervalIntegrable
          (fun s : ℝ => (Z_pos + C_M) * Real.log x * x ^ ((1 / 2 : ℝ) - s))
          MeasureTheory.volume s₀ M := by
        have hcont : Continuous (fun s : ℝ => (Z_pos + C_M) * Real.log x * x ^ ((1 / 2 : ℝ) - s)) := by
          have hfun : (fun s : ℝ => (Z_pos + C_M) * Real.log x * x ^ ((1 / 2 : ℝ) - s)) =
              fun s : ℝ => (Z_pos + C_M) * Real.log x * Real.exp (((1 / 2 : ℝ) - s) * Real.log x) := by
            ext s; rw [Real.rpow_def_of_pos hx_pos]; ring_nf
          rw [hfun]; fun_prop
        exact hcont.intervalIntegrable s₀ M
      have hF_abs_le : |∫ s in s₀..M, F s| ≤ (Z_pos + C_M) * Real.exp (-1) := by
        calc |∫ s in s₀..M, F s|
            = ‖∫ s in s₀..M, F s‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ s in s₀..M, ‖F s‖ := intervalIntegral.norm_integral_le_integral_norm hMs0
          _ ≤ ∫ s in s₀..M, (Z_pos + C_M) * Real.log x * x ^ ((1 / 2 : ℝ) - s) := by
              apply intervalIntegral.integral_mono_ae_restrict hMs0 hF_cont.norm.intervalIntegrable hG_int
              filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc,
                MeasureTheory.Measure.ae_ne _ (1 : ℝ)] with s hs hs1
              have hs_gt : (1 / 2 : ℝ) < s := lt_of_lt_of_le hs0_gt hs.1
              rw [Real.norm_eq_abs]
              have hmel := hMellin x hx s hs_gt hs1
              have htsum_le : ∑' k : ℕ, 1 / ((s - 1 / 2) ^ 2 + (γ k) ^ 2) ≤ Z_pos * Real.log x := by
                rw [← hZ_rel]
                exact (hγ_sum s hs_gt).tsum_le_tsum (fun k => by
                  apply one_div_le_one_div_of_le (by positivity)
                  have : (s₀ - 1 / 2) ^ 2 ≤ (s - 1 / 2) ^ 2 :=
                    sq_le_sq' (by linarith [hs.1, hs0_gt]) (by linarith [hs.1])
                  linarith) (hγ_sum s₀ hs0_gt)
              have hxr_nn : 0 ≤ x ^ ((1 / 2 : ℝ) - s) := Real.rpow_nonneg hx_pos.le _
              have hmul_le := mul_le_mul_of_nonneg_left htsum_le hxr_nn
              linarith
          _ = (Z_pos + C_M) * Real.log x * (x ^ (1 / 2 : ℝ) * ∫ s in s₀..M, x ^ (-s)) := by
              rw [intervalIntegral.integral_const_mul]
              congr 1
              have hrew : (fun s : ℝ => x ^ ((1 / 2 : ℝ) - s)) =
                  fun s : ℝ => x ^ (1 / 2 : ℝ) * x ^ (-s) := by
                ext s; rw [sub_eq_add_neg, Real.rpow_add hx_pos]
              rw [hrew, intervalIntegral.integral_const_mul]
          _ = (Z_pos + C_M) * (x ^ ((1 / 2 : ℝ) - s₀) - x ^ ((1 / 2 : ℝ) - M)) := by
              rw [integral_rpow_neg hx1]
              have h1 : x ^ (1 / 2 : ℝ) * x ^ (-s₀) = x ^ ((1 / 2 : ℝ) - s₀) := by
                rw [← Real.rpow_add hx_pos, sub_eq_add_neg]
              have h2 : x ^ (1 / 2 : ℝ) * x ^ (-M) = x ^ ((1 / 2 : ℝ) - M) := by
                rw [← Real.rpow_add hx_pos, sub_eq_add_neg]
              calc (Z_pos + C_M) * Real.log x * (x ^ (1 / 2 : ℝ) * ((x ^ (-s₀) - x ^ (-M)) / Real.log x))
                  = (Z_pos + C_M) * (x ^ (1 / 2 : ℝ) * x ^ (-s₀) - x ^ (1 / 2 : ℝ) * x ^ (-M)) := by
                    field_simp [hlogx_pos.ne']
                _ = (Z_pos + C_M) * (x ^ ((1 / 2 : ℝ) - s₀) - x ^ ((1 / 2 : ℝ) - M)) := by
                    rw [h1, h2]
          _ ≤ (Z_pos + C_M) * Real.exp (-1) := by
              have hxs0 : x ^ ((1 / 2 : ℝ) - s₀) = Real.exp (-1) := by
                dsimp only [s₀]
                rw [Real.rpow_def_of_pos hx_pos]
                congr 1; field_simp [hlogx_pos.ne']; ring
              have hxM_nn : 0 ≤ x ^ ((1 / 2 : ℝ) - M) := Real.rpow_nonneg hx_pos.le _
              rw [hxs0]
              exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [hCM])
      have hneg_le : -(∫ s in s₀..M, F s) ≤ (Z_pos + C_M) * Real.exp (-1) := by
        linarith [(abs_le.mp hF_abs_le).1]
      have hdiv_le : -(∫ s in s₀..M, F s) / Real.log x ≤
          (Z_pos + C_M) * Real.exp (-1) / Real.log x :=
        div_le_div_of_nonneg_right hneg_le hlogx_pos.le
      have hlhs_eq : lhs M = -(∫ s in s₀..M, F s) / Real.log x := by
        rw [hF_eval]; dsimp only [lhs]
        conv_rhs => rw [neg_sub, sub_div]
        congr 1
        · conv_rhs => rw [sub_div, mul_div_cancel_right₀ _ hlogx_pos.ne']
        · conv_rhs => rw [Finset.sum_div]
          apply Finset.sum_congr rfl; intro n _
          ring
      rw [hlhs_eq]; exact hdiv_le
    have hlim_le := le_of_tendsto hlim_lhs hbound_M
    linarith
  -- Step 3: Zero absorption + prime-power split (identical to original Prop31 proof)
  have hDs0_le : D_L s₀ ≤ Real.log Q + C_Γ - Z_pos := by
    have := hHad_id s₀ hs0_gt hs0_le
    dsimp only [Q, Z_pos] at this ⊢; linarith
  have hZ_cancel : (-Z_pos + Real.exp (-1) * Z_pos) / Real.log x ≤ 0 := by
    have he1 : Real.exp (-1) ≤ 1 := by
      rw [Real.exp_le_one_iff]; norm_num
    have hnum : -Z_pos + Real.exp (-1) * Z_pos ≤ 0 := by nlinarith
    exact div_nonpos_of_nonpos_of_nonneg hnum hlogx_pos.le
  have hQ_bound :
      Real.log Q ≤ Real.log (Real.sqrt (N : ℝ) * 3 / (2 * Real.pi)) + Real.log X := by
    have hd_pos : (0 : ℝ) < (|d| : ℝ) := by
      have : d ≠ 0 := hd.ne_zero
      exact abs_pos.mpr (Int.cast_ne_zero.mpr this)
    have hN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have hle : Q ≤ (Real.sqrt (N : ℝ) * 3 / (2 * Real.pi)) * X := by
      dsimp only [Q]
      have : Real.sqrt (N : ℝ) * (|d| : ℝ) ≤ Real.sqrt (N : ℝ) * (3 * X) :=
        mul_le_mul_of_nonneg_left hd_le hN_pos.le
      calc Real.sqrt (N : ℝ) * (|d| : ℝ) / (2 * Real.pi)
          ≤ Real.sqrt (N : ℝ) * (3 * X) / (2 * Real.pi) :=
            div_le_div_of_nonneg_right this hpi_pos.le
        _ = (Real.sqrt (N : ℝ) * 3 / (2 * Real.pi)) * X := by ring
    calc Real.log Q
        ≤ Real.log ((Real.sqrt (N : ℝ) * 3 / (2 * Real.pi)) * X) :=
          Real.log_le_log (by dsimp only [Q]; positivity) hle
      _ = Real.log (Real.sqrt (N : ℝ) * 3 / (2 * Real.pi)) + Real.log X :=
          Real.log_mul (by positivity) (by linarith)
  -- Split the Dirichlet sum into primes p ∉ B, prime squares p² (p ∉ B), and the rest
  have hsum_bound :
      ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ≤
        P_sum E B x d + C_tail := by
    let I := Finset.Icc 2 ⌊x⌋₊
    let S1 := I.filter (fun n => n.Prime ∧ n ∉ B)
    let S2 := I.filter (fun n => ∃ p : ℕ, p.Prime ∧ p ∉ B ∧ n = p ^ 2)
    let Srest := I.filter (fun n => ¬ (n.Prime ∧ n ∉ B) ∧ ¬ (∃ p : ℕ, p.Prime ∧ p ∉ B ∧ n = p ^ 2))
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_filter]
      rintro n _ ⟨hn_prime, _⟩ ⟨p, hp, _, rfl⟩
      have hdvd : p ∣ p ^ 2 := dvd_pow_self p (by norm_num)
      rcases hn_prime.eq_one_or_self_of_dvd p hdvd with h1 | h2
      · exact hp.ne_one h1
      · nlinarith [hp.two_le]
    have hdisj12r : Disjoint (S1 ∪ S2) Srest := by
      rw [Finset.disjoint_left]
      intro n h12 hr
      simp only [S1, S2, Srest, Finset.mem_union, Finset.mem_filter] at h12 hr
      rcases h12 with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact hr.2.1 h1
      · exact hr.2.2 h2
    have hunion : S1 ∪ S2 ∪ Srest = I := by
      ext n
      simp only [S1, S2, Srest, Finset.mem_union, Finset.mem_filter]
      by_cases hI : n ∈ I
      · simp only [hI, true_and, iff_true]
        by_cases h1 : n.Prime ∧ n ∉ B
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : ∃ p : ℕ, p.Prime ∧ p ∉ B ∧ n = p ^ 2
          · exact Or.inl (Or.inr h2)
          · exact Or.inr ⟨h1, h2⟩
      · simp [hI]
    change ∑ n ∈ I, b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ≤
        P_sum E B x d + C_tail
    rw [← hunion, Finset.sum_union hdisj12r, Finset.sum_union hdisj12]
    have hS1_eq :
        ∑ n ∈ S1, b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) =
          ∑ p ∈ Nat.primesLE ⌊x⌋₊ \ B,
            E.ap p * (chiQuad d p : ℝ) / Real.sqrt (p : ℝ) * wSmooth x p := by
      have hset : S1 = Nat.primesLE ⌊x⌋₊ \ B := by
        ext p
        simp only [S1, I, Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff,
          Nat.primesLE, Nat.mem_primesBelow]
        constructor
        · rintro ⟨⟨_, hle⟩, hp, hpB⟩
          exact ⟨⟨Nat.lt_succ_of_le hle, hp⟩, hpB⟩
        · rintro ⟨⟨hlt, hp⟩, hpB⟩
          exact ⟨⟨hp.two_le, Nat.lt_succ_iff.mp hlt⟩, hp, hpB⟩
      rw [hset]
      apply Finset.sum_congr rfl
      intro p hp
      have hp_prime : p.Prime := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2
      have hpB : p ∉ B := (Finset.mem_sdiff.mp hp).2
      have hlogp : Real.log (p : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hp_prime.one_lt)).ne'
      rw [hbp p hp_prime hpB]
      field_simp [hlogp]
    have hS2_eq :
        ∑ n ∈ S2, b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) =
          ∑ p ∈ Nat.primesLE ⌊x⌋₊ \ B,
            ((E.ap p) ^ 2 - 2) * ((chiQuad d p : ℝ) ^ 2) / (2 * (p : ℝ)) * wSmooth x (p ^ 2) := by
      let Psq := (Nat.primesLE ⌊x⌋₊ \ B).filter (fun p => p ^ 2 ≤ ⌊x⌋₊)
      have hS2_img : S2 = Psq.image (fun p => p ^ 2) := by
        ext n
        simp only [S2, I, Psq, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image,
          Finset.mem_sdiff, Nat.primesLE, Nat.mem_primesBelow]
        constructor
        · rintro ⟨⟨_, hnle⟩, p, hp, hpB, rfl⟩
          have hp_le : p ≤ ⌊x⌋₊ := le_trans (Nat.le_self_pow (by norm_num) p) hnle
          exact ⟨p, ⟨⟨⟨Nat.lt_succ_of_le hp_le, hp⟩, hpB⟩, hnle⟩, rfl⟩
        · rintro ⟨p, ⟨⟨⟨_, hp⟩, hpB⟩, hp2le⟩, rfl⟩
          have h2le : 2 ≤ p ^ 2 := by nlinarith [hp.two_le]
          exact ⟨⟨h2le, hp2le⟩, p, hp, hpB, rfl⟩
      rw [hS2_img, Finset.sum_image (fun p₁ _ p₂ _ h =>
        (Nat.pow_left_injective (by norm_num : 2 ≠ 0)) h)]
      have hsum_Psq :
          ∑ p ∈ Psq, b_d (p ^ 2) * wSmooth x (p ^ 2) /
              (Real.sqrt ((p ^ 2 : ℕ) : ℝ) * Real.log ((p ^ 2 : ℕ) : ℝ)) =
          ∑ p ∈ Psq, ((E.ap p) ^ 2 - 2) * ((chiQuad d p : ℝ) ^ 2) /
              (2 * (p : ℝ)) * wSmooth x (p ^ 2) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp' := (Finset.mem_filter.mp hp).1
        have hp_prime : p.Prime := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp').1).2
        have hpB : p ∉ B := (Finset.mem_sdiff.mp hp').2
        have hlogp : Real.log (p : ℝ) ≠ 0 :=
          (Real.log_pos (by exact_mod_cast hp_prime.one_lt)).ne'
        have hp_pos : (0 : ℝ) ≤ (p : ℝ) := by positivity
        rw [hbp2 p hp_prime hpB, Nat.cast_pow, Real.sqrt_sq hp_pos, Real.log_pow]
        push_cast
        field_simp [hlogp]
      rw [hsum_Psq]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊x⌋₊ \ B) (fun p => p ^ 2 ≤ ⌊x⌋₊)]
      have hzero_rest :
          ∑ p ∈ (Nat.primesLE ⌊x⌋₊ \ B).filter (fun p => ¬ p ^ 2 ≤ ⌊x⌋₊),
            ((E.ap p) ^ 2 - 2) * ((chiQuad d p : ℝ) ^ 2) / (2 * (p : ℝ)) * wSmooth x (p ^ 2) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have hgt_nat : ⌊x⌋₊ < p ^ 2 := by
          have := (Finset.mem_filter.mp hp).2; omega
        have hgt : x < ((p ^ 2 : ℕ) : ℝ) := (Nat.floor_lt (by linarith)).mp hgt_nat
        rw [wSmooth_eq_zero_of_gt hx1 hgt, mul_zero]
      rw [hzero_rest, add_zero]
    rw [hS1_eq, hS2_eq]
    have hPsum : P_sum E B x d =
        (∑ p ∈ Nat.primesLE ⌊x⌋₊ \ B,
          E.ap p * (chiQuad d p : ℝ) / Real.sqrt (p : ℝ) * wSmooth x p) +
        (∑ p ∈ Nat.primesLE ⌊x⌋₊ \ B,
          ((E.ap p) ^ 2 - 2) * ((chiQuad d p : ℝ) ^ 2) / (2 * (p : ℝ)) * wSmooth x (p ^ 2)) := by
      unfold P_sum; exact Finset.sum_add_distrib
    rw [hPsum]
    have hrest_le :
        ∑ n ∈ Srest, b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) ≤ C_tail := by
      calc ∑ n ∈ Srest, b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))
          ≤ ∑ n ∈ Srest, |b_d n * wSmooth x n / (Real.sqrt (n : ℝ) * Real.log (n : ℝ))| :=
            Finset.sum_le_sum fun n _ => le_abs_self _
        _ ≤ C_tail := htail x hx b_d hbn
    linarith
  -- Combine all bounds
  have he1_le : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
  have hCM_le : C_M * Real.exp (-1) / Real.log x ≤ C_M / Real.log x :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right hCM he1_le) hlogx_pos.le
  have hDs0_div : D_L s₀ / Real.log x ≤ (Real.log Q + C_Γ - Z_pos) / Real.log x :=
    div_le_div_of_nonneg_right hDs0_le hlogx_pos.le
  have hcomb :
      Real.log (Lval d) ≤ P_sum E B x d +
        2 * Real.log Q / Real.log x +
        (2 * C_Γ + C_M) / Real.log x + C_tail := by
    have h1 : (Real.log Q + C_Γ) / Real.log x + (Real.log Q + C_Γ - Z_pos) / Real.log x +
          (Z_pos + C_M) * Real.exp (-1) / Real.log x =
        2 * Real.log Q / Real.log x + 2 * C_Γ / Real.log x +
          C_M * Real.exp (-1) / Real.log x +
          (-Z_pos + Real.exp (-1) * Z_pos) / Real.log x := by ring
    have h2 : (2 * C_Γ + C_M) / Real.log x =
        2 * C_Γ / Real.log x + C_M / Real.log x := add_div _ _ _
    linarith
  have hQ2 :
      2 * Real.log Q / Real.log x ≤
        2 * |Real.log (Real.sqrt (N : ℝ) * 3 / (2 * Real.pi))| / Real.log x +
          2 * (Real.log X / Real.log x) := by
    have hstep := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hQ_bound (by norm_num : (0 : ℝ) ≤ 2)) hlogx_pos.le
    have habs : Real.log (Real.sqrt (N : ℝ) * 3 / (2 * Real.pi)) ≤
        |Real.log (Real.sqrt (N : ℝ) * 3 / (2 * Real.pi))| := le_abs_self _
    have hstep2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left habs (by norm_num : (0 : ℝ) ≤ 2)) hlogx_pos.le
    have : 2 * (Real.log (Real.sqrt (N : ℝ) * 3 / (2 * Real.pi)) + Real.log X) / Real.log x =
        2 * Real.log (Real.sqrt (N : ℝ) * 3 / (2 * Real.pi)) / Real.log x +
          2 * (Real.log X / Real.log x) := by ring
    linarith
  have hdiv_logx :
      (2 * |Real.log (Real.sqrt (N : ℝ) * 3 / (2 * Real.pi))| + (2 * C_Γ + C_M)) /
          Real.log x ≤
        C_const / Real.log 2 * (Real.log X / Real.log x) := by
    have hnum_le : 2 * |Real.log (Real.sqrt (N : ℝ) * 3 / (2 * Real.pi))| +
        (2 * C_Γ + C_M) ≤ C_const := by
      dsimp only [C_const]; linarith [hCΓ, hCM, hC_tail_nonneg]
    have hnonneg : 0 ≤ 2 * |Real.log (Real.sqrt (N : ℝ) * 3 / (2 * Real.pi))| +
        (2 * C_Γ + C_M) := by
      linarith [abs_nonneg (Real.log (Real.sqrt (N : ℝ) * 3 / (2 * Real.pi))), hCΓ, hCM]
    calc (2 * |Real.log (Real.sqrt (N : ℝ) * 3 / (2 * Real.pi))| + (2 * C_Γ + C_M)) /
            Real.log x
        ≤ C_const / Real.log 2 := div_le_div₀ hC_pos.le hnum_le hlog2 hlogx
      _ ≤ C_const / Real.log 2 * (Real.log X / Real.log x) :=
          le_mul_of_one_le_right (div_pos hC_pos hlog2).le hratio_ge1
  have hrem_le :
      2 * (Real.log X / Real.log x) + C_tail ≤ C_const * (Real.log X / Real.log x) := by
    have hadd : C_tail ≤ C_tail * (Real.log X / Real.log x) :=
      le_mul_of_one_le_right hC_tail_nonneg hratio_ge1
    have hcoef : 2 + C_tail ≤ C_const := by
      dsimp only [C_const]
      linarith [abs_nonneg (Real.log (Real.sqrt (N : ℝ) * 3 / (2 * Real.pi))), hCΓ, hCM]
    have hratio_pos : 0 ≤ Real.log X / Real.log x := by linarith
    nlinarith
  have hfinal_eq :
      (C_const / Real.log 2 + C_const) * (Real.log X / Real.log x) =
        C_const / Real.log 2 * (Real.log X / Real.log x) + C_const * (Real.log X / Real.log x) := by
    ring
  have hsplit_div :
      (2 * |Real.log (Real.sqrt (N : ℝ) * 3 / (2 * Real.pi))| + (2 * C_Γ + C_M)) /
          Real.log x =
        2 * |Real.log (Real.sqrt (N : ℝ) * 3 / (2 * Real.pi))| / Real.log x +
          (2 * C_Γ + C_M) / Real.log x := add_div _ _ _
  linarith

end ShaTwistTails.Proofs
