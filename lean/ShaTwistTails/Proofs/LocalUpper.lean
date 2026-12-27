/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.BlockPolys
public import ShaTwistTails.Proofs.BlockWeights
public import ShaTwistTails.Proofs.Blocks
public import ShaTwistTails.Proofs.Lem32
public import ShaTwistTails.Proofs.LocalCut
public import ShaTwistTails.Proofs.LocalLower
public import ShaTwistTails.Proofs.LocalizedTransfer
public import ShaTwistTails.Proofs.Prop21
public import ShaTwistTails.Proofs.Prop31
public import ShaTwistTails.Proofs.TaylorBlock

/-!
# Section 6.1: Upper local moment and upper-tail estimates (Harper multiscale stopping)

Proves:
1. `block1_exceptional_prob`: Block-1 exceptional event probability `≤ exp(-2 H²)` via
   cosh–Chernoff high even moment (`h = ⌊2 H²⌋₊`) + `Prop21` transfer;
2. Harper stopping polynomial permissibility: Harper stopping polynomial `Q_{i,l} / ρ_i` (`i = j + 1 ≥ 2`,
   `s_i = ⌊10⁻⁵ / θ_i⌋₊`, `ρ_i = exp(-(1/4) s_i log(1/θ_i))`) is permitted after block `j`;
3. `local_moment_upper`: upper bound in `\eqref{eq:localmom}` for `0 < u ≤ K`, `0 ≤ λ ≤ 1`;
4. `local_tail_upper`: upper bound in `\eqref{eq:localtail}` uniformly for `c₀ / √H ≤ u ≤ K`
   and `|q| ≤ Q_bd`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace ShaTwistTails.Proofs

/-! ## 1. Block-1 exceptional event bound (`block1_exceptional_prob`) -/

/-- Prime-only part of `blockP E B X l i` as a `CharPoly B`. -/
noncomputable def polyBlockPPrime (E : ShortEllipticCurve) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) (X : ℝ) (l i : ℕ) : CharPoly B :=
  let S := primeBlock B X i
  let hS : ∀ p ∈ S, p.Prime ∧ p ∉ B := fun p hp => primeBlock_mem_props hp
  charPolyPrimeLin hB S hS fun p => E.ap p / Real.sqrt (p : ℝ) * wSmooth (blockX X l) p

lemma polyBlockPPrime_eval (E : ShortEllipticCurve) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) (X : ℝ) (l i : ℕ) (χ : ℕ → ℤ) :
    (polyBlockPPrime E B hB X l i).eval χ =
      ∑ p ∈ primeBlock B X i, E.ap p / Real.sqrt (p : ℝ) * wSmooth (blockX X l) p * (χ p : ℝ) := by
  unfold polyBlockPPrime
  rw [charPolyPrimeLin_eval']

lemma polyBlockPPrime_supportedIn (E : ShortEllipticCurve) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) (X : ℝ) (l i : ℕ) :
    (polyBlockPPrime E B hB X l i).supportedIn (primeBlock B X i) :=
  charPolyPrimeLin_supportedIn hB (primeBlock B X i) (fun _ hp => primeBlock_mem_props hp) _

/-- Square-term remainder `|blockP - polyBlockPPrime| ≤ 3 ∑_{p ∈ B_i} 1 / p`. -/
lemma abs_blockP_sub_prime_le (E : ShortEllipticCurve) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    {X : ℝ} (hX : 16 ≤ X) (hH : 240 ≤ logLog X) {l i : ℕ} (hl : 1 ≤ l)
    (χ : ℕ → ℤ) (hχ : ∀ p : ℕ, χ p = 0 ∨ χ p = 1 ∨ χ p = -1) :
    |blockP E B X l i χ - (polyBlockPPrime E B hB X l i).eval χ| ≤
      3 * ∑ p ∈ primeBlock B X i, (1 : ℝ) / (p : ℝ) := by
  have hxl3 : 3 ≤ blockX X l := blockX_ge_three hX hH hl
  rw [polyBlockPPrime_eval]
  unfold blockP
  rw [← Finset.sum_sub_distrib]
  calc |∑ p ∈ primeBlock B X i, _|
      ≤ ∑ p ∈ primeBlock B X i,
          |(E.ap p * (χ p : ℝ) / Real.sqrt (p : ℝ) * wSmooth (blockX X l) p +
            ((E.ap p) ^ 2 - 2) * (χ p : ℝ) ^ 2 / (2 * (p : ℝ)) * wSmooth (blockX X l) (p ^ 2)) -
           E.ap p / Real.sqrt (p : ℝ) * wSmooth (blockX X l) p * (χ p : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ primeBlock B X i, 3 * ((1 : ℝ) / (p : ℝ)) := by
        apply Finset.sum_le_sum; intro p hp
        obtain ⟨hp3, hap⟩ := primeBlock_good h2B hhasse hp
        have hsimpl :
            (E.ap p * (χ p : ℝ) / Real.sqrt (p : ℝ) * wSmooth (blockX X l) p +
              ((E.ap p) ^ 2 - 2) * (χ p : ℝ) ^ 2 / (2 * (p : ℝ)) * wSmooth (blockX X l) (p ^ 2)) -
            E.ap p / Real.sqrt (p : ℝ) * wSmooth (blockX X l) p * (χ p : ℝ) =
            ((E.ap p) ^ 2 - 2) * (χ p : ℝ) ^ 2 / (2 * (p : ℝ)) * wSmooth (blockX X l) (p ^ 2) := by ring
        rw [hsimpl, abs_mul, abs_div, abs_mul]
        have hap2 : |(E.ap p) ^ 2 - 2| ≤ 6 := by
          have hsq : (E.ap p) ^ 2 ≤ 4 := by
            rw [← sq_abs (E.ap p)]
            exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hap 2) (by norm_num)
          rw [abs_le]; constructor <;> linarith [sq_nonneg (E.ap p)]
        have hχ2 : |(χ p : ℝ) ^ 2| ≤ 1 := by
          rcases hχ p with h | h | h <;> simp [h]
        have hw_le : |wSmooth (blockX X l) (p ^ 2)| ≤ 1 := by
          have hw1 : 0 ≤ wSmooth (blockX X l) (p ^ 2) := wSmooth_nonneg _ _
          have hw2 : wSmooth (blockX X l) (p ^ 2) ≤ 1 :=
            wSmooth_le_one (by linarith : 1 < blockX X l) (by nlinarith)
          rw [abs_of_nonneg hw1]; exact hw2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
        rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ))]
        calc |(E.ap p) ^ 2 - 2| * |(χ p : ℝ) ^ 2| / (2 * (p : ℝ)) * |wSmooth (blockX X l) (p ^ 2)|
            ≤ 6 * 1 / (2 * (p : ℝ)) * 1 := by
              apply mul_le_mul _ hw_le (abs_nonneg _) (by positivity)
              apply div_le_div_of_nonneg_right _ (by positivity)
              exact mul_le_mul hap2 hχ2 (abs_nonneg _) (by norm_num)
          _ = 3 * (1 / (p : ℝ)) := by ring
    _ = 3 * ∑ p ∈ primeBlock B X i, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm

set_option maxHeartbeats 800000 in
/-- Block-1 exceptional event probability bound:
for fixed `C₀ > 0` and `δ ∈ (0, 1/4]`, for all sufficiently large `X ≥ X₀`,
`ν₀(∃ l ∈ Icc 1 J, |P_1^{(l)}| > m_1 / C₀) ≤ exp(-2 H²)`. -/
theorem block1_exceptional_prob (E : ShortEllipticCurve) (B : Finset ℕ)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (primes : PrimeSumCitedInput E B)
    (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) (Lval : ℤ → ℝ)
    (hL_nonneg : ∀ X : ℝ, 2 ≤ X → ∀ d ∈ coprimeProgFinset N₀ κ a X,
      Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 → 0 ≤ Lval d)
    (rs : RS15ProgressionInput E B N₀ κ a Φ Lval)
    {C₀ δ : ℝ} (hC0 : 0 < C₀) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      let H := logLog X
      let J := blockJ H δ
      progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
        if ∃ l ∈ Finset.Icc 1 J, (blockM H 1 : ℝ) / C₀ < |blockP E B X l 1 (chiQuad d)| then
          (1 : ℝ)
        else 0) ≤ Real.exp (-(2 * H ^ 2)) := by
  obtain ⟨C_m2, hCm2_pos, hm2⟩ := primes.mertens_second
  obtain ⟨C_tr, hCtr_pos, htr⟩ := charPoly_transfer E B rs.h2B hhasse N₀ κ a Φ Lval rs 0
  -- Choose H_req large enough for all asymptotic comparisons
  let C_mom : ℝ := 8 * Real.exp 1 * C₀ ^ 2 * (4 * (1 + C_m2)) * 2
  let H_req : ℝ := max 400 (max (6 * C₀ * (1 + C_m2) + 10)
    (max (C_mom * Real.exp 2 + 10) (Real.log (1 + 24 * (1 + C_tr)) + 10)))
  let X₀ : ℝ := max 16 (Real.exp (Real.exp H_req))
  refine ⟨X₀, le_max_left _ _, ?_⟩
  intro X hX H J
  have hX16 : 16 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hH_ge : H_req ≤ H := by
    have h1 : Real.exp (Real.exp H_req) ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp H_req ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos _) h1
    simpa [H, logLog] using Real.log_le_log (Real.exp_pos _) h2
  have hH400 : 400 ≤ H := le_trans (le_max_left _ _) hH_ge
  have hH240 : 240 ≤ H := by linarith
  have hH_pos : 0 < H := by linarith
  have hL_nn := hL_nonneg X (by linarith)
  have hM0_pos : 0 < rs.c0 * X := mul_pos rs.hc0 hX_pos
  -- Bound J ≤ 1 + 6 * log H ≤ 7 * H
  have hJ_le : (J : ℝ) ≤ 1 + 6 * Real.log H := blockJ_le_log hH240 hδ0 hδ1
  have hlogH_le : Real.log H ≤ H := le_trans (Real.log_le_sub_one_of_pos hH_pos) (by linarith)
  -- Take even moment order 2 * h with h = ⌊2 * H^2⌋₊
  let h : ℕ := ⌊2 * H ^ 2⌋₊
  have hh_ge : (3 / 2 : ℝ) * H ^ 2 ≤ (h : ℝ) := by
    have h1 : 2 * H ^ 2 - 1 ≤ (h : ℝ) := by have := Nat.lt_floor_add_one (2 * H ^ 2); linarith
    nlinarith
  have hh_le : (h : ℝ) ≤ 2 * H ^ 2 := Nat.floor_le (by positivity)
  have hh1 : 1 ≤ h := by
    have : (1 : ℝ) ≤ (h : ℝ) := by nlinarith
    exact_mod_cast this
  have hm1_ge : H ^ 3 ≤ (blockM H 1 : ℝ) := blockM_one_ge hH_pos
  have hm1_pos : (0 : ℝ) < (blockM H 1 : ℝ) := by
    have : (0 : ℝ) < H ^ 3 := by positivity
    linarith
  -- Square-term bound on Block 1: ≤ 3 (H + C_m2) ≤ m_1 / (2 C₀)
  have hth1_le1 : blockTheta H 1 ≤ 1 := by
    unfold blockTheta; simp only [Nat.sub_self, pow_zero, one_mul, zpow_neg, zpow_natCast]
    rw [inv_le_one₀ (by positivity)]
    have : (1 : ℝ) ≤ H := by linarith
    exact one_le_pow₀ this
  have hinv1 : ∑ p ∈ primeBlock B X 1, (1 : ℝ) / (p : ℝ) ≤ H + C_m2 := by
    have := sum_inv_primeBlock_le E B hCm2_pos hm2 hX16 hH240 le_rfl hth1_le1
    simpa only [↓reduceIte] using this
  have hsq_small : 3 * (H + C_m2) ≤ (blockM H 1 : ℝ) / (2 * C₀) := by
    have hH_c0 : 6 * C₀ * (1 + C_m2) + 10 ≤ H :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hH_ge)
    rw [le_div_iff₀ (by positivity)]
    have h1 : H + C_m2 ≤ (1 + C_m2) * H := by nlinarith
    have h2 : 6 * C₀ * (H + C_m2) ≤ 6 * C₀ * (1 + C_m2) * H := by nlinarith
    have h3 : 6 * C₀ * (1 + C_m2) * H ≤ H ^ 2 := by nlinarith
    have h4 : H ^ 2 ≤ H ^ 3 := by nlinarith
    linarith
  -- Bound each witness l ∈ Icc 1 J by Markov with power 2 * h
  have hsingle_l : ∀ l ∈ Finset.Icc 1 J,
      progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
        if (blockM H 1 : ℝ) / C₀ < |blockP E B X l 1 (chiQuad d)| then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(3 * H ^ 2)) + C_tr * X ^ (-(1 / 24 : ℝ)) := by
    intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    let P1 := polyBlockPPrime E B rs.hB_prime X l 1
    let Q1 := charPolyPow rs.hB_prime P1 (2 * h)
    -- Pointwise Markov: 1_{|blockP| > m_1 / C₀} ≤ (2 C₀ / m_1)^(2 h) * Q1.eval (chiQuad d)
    have hpt : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
        (if (blockM H 1 : ℝ) / C₀ < |blockP E B X l 1 (chiQuad d)| then (1 : ℝ) else 0) ≤
        (2 * C₀ / (blockM H 1 : ℝ)) ^ (2 * h) * Q1.eval (chiQuad d) := by
      intro d _ _
      have hQ_eq : Q1.eval (chiQuad d) = (P1.eval (chiQuad d)) ^ (2 * h) :=
        charPolyPow_eval rs.hB_prime P1 (2 * h) (chiQuad d)
      have hQ_nn : 0 ≤ Q1.eval (chiQuad d) := by rw [hQ_eq, pow_mul]; positivity
      split_ifs with hbad
      · have hdiff := abs_blockP_sub_prime_le E B rs.hB_prime rs.h2B hhasse hX16 hH240 (i := 1) hl1
          (chiQuad d) (chiQuad_values d)
        have hP1_gt : (blockM H 1 : ℝ) / (2 * C₀) ≤ |P1.eval (chiQuad d)| := by
          have htri := abs_sub_abs_le_abs_sub (blockP E B X l 1 (chiQuad d)) (P1.eval (chiQuad d))
          have hhalf : (blockM H 1 : ℝ) / C₀ = 2 * ((blockM H 1 : ℝ) / (2 * C₀)) := by ring
          dsimp only [P1] at htri
          linarith
        have h1_le : 1 ≤ (2 * C₀ / (blockM H 1 : ℝ)) * |P1.eval (chiQuad d)| := by
          have hmul := mul_le_mul_of_nonneg_left hP1_gt (by positivity : 0 ≤ 2 * C₀ / (blockM H 1 : ℝ))
          have hsimp : (2 * C₀ / (blockM H 1 : ℝ)) * ((blockM H 1 : ℝ) / (2 * C₀)) = 1 := by
            field_simp [hC0.ne', hm1_pos.ne']
          linarith
        have hpow := one_le_pow₀ h1_le (n := 2 * h)
        rw [mul_pow, pow_mul, pow_mul, sq_abs, ← pow_mul, ← pow_mul] at hpow
        rwa [hQ_eq]
      · exact mul_nonneg (by positivity) hQ_nn
    -- Length and coeffNorm of P1 and Q1
    let x1 : ℝ := blockX X 1
    have hx1_ge3 : 3 ≤ x1 := blockX_ge_three hX16 hH240 le_rfl
    have hx1_pos : 0 < x1 := by linarith
    have hS1_le : ∀ p ∈ primeBlock B X 1, p ≤ ⌊x1⌋₊ := fun p hp => by
      unfold primeBlock at hp
      have hlt := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1).1
      change p < ⌊x1⌋₊ + 1 at hlt
      omega
    have hP1_len : (P1.length : ℝ) ≤ x1 := by
      have h1 : P1.length ≤ ⌊x1⌋₊ := by
        dsimp only [P1]; unfold polyBlockPPrime
        exact charPolyPrimeLin_length _ _ _ _ hS1_le
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
    have hP1_cn : P1.coeffNorm ≤ 2 * x1 := by
      unfold P1 polyBlockPPrime
      rw [charPolyPrimeLin_coeffNorm]
      have hcard : ((primeBlock B X 1).card : ℝ) ≤ x1 := by
        have hsub : primeBlock B X 1 ⊆ Finset.Icc 1 ⌊x1⌋₊ := fun p hp =>
          Finset.mem_Icc.mpr ⟨(primeBlock_mem_props hp).1.one_le, hS1_le p hp⟩
        have hc : (primeBlock B X 1).card ≤ ⌊x1⌋₊ := by
          have := Finset.card_le_card hsub; simpa [Nat.card_Icc] using this
        exact le_trans (by exact_mod_cast hc) (Nat.floor_le (by linarith))
      calc ∑ p ∈ primeBlock B X 1, |E.ap p / Real.sqrt (p : ℝ) * wSmooth (blockX X l) p|
          ≤ ∑ _p ∈ primeBlock B X 1, (2 : ℝ) := by
            apply Finset.sum_le_sum; intro p hp
            obtain ⟨hp3, hap⟩ := primeBlock_good rs.h2B hhasse hp
            have hw : 0 ≤ wSmooth (blockX X l) p ∧ wSmooth (blockX X l) p ≤ 1 :=
              ⟨wSmooth_nonneg _ _, wSmooth_le_one (by linarith [blockX_ge_three hX16 hH240 hl1]) (by omega)⟩
            rw [abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)), abs_of_nonneg hw.1]
            have hsq1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
              rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by omega : 1 ≤ p)
            calc |E.ap p| / Real.sqrt (p : ℝ) * wSmooth (blockX X l) p
                ≤ 2 / 1 * 1 := mul_le_mul (div_le_div₀ (by norm_num) hap (by norm_num) hsq1) hw.2 hw.1 (by norm_num)
              _ = 2 := by norm_num
        _ = ((primeBlock B X 1).card : ℝ) * 2 := by simp
        _ ≤ 2 * x1 := by linarith
    have hx1_pow : x1 ^ (2 * h) ≤ X ^ (1 / 200 : ℝ) := by
      have hx1_eq : x1 = X ^ (H ^ (-4 : ℤ)) := by
        dsimp only [x1]; unfold blockX blockTheta; simp [H]
      rw [hx1_eq, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      have h1 : H ^ (-4 : ℤ) * ((2 * h : ℕ) : ℝ) = (2 * (h : ℝ)) / H ^ 4 := by
        rw [zpow_neg, show (H : ℝ) ^ (4 : ℤ) = H ^ 4 by norm_cast]; push_cast; ring
      rw [h1, div_le_iff₀ (by positivity)]
      have h2 : 2 * (h : ℝ) ≤ 4 * H ^ 2 := by linarith
      have hH2 : (240 : ℝ) ^ 2 ≤ H ^ 2 := by nlinarith
      nlinarith
    have hQ1_len : (Q1.length : ℝ) ≤ X ^ (1 / 100 : ℝ) := by
      have h1 := charPolyPow_length rs.hB_prime P1 (2 * h)
      have hmax : ((max 1 P1.length : ℕ) : ℝ) ≤ x1 := by
        push_cast; exact max_le (by linarith) hP1_len
      calc (Q1.length : ℝ) ≤ (((max 1 P1.length : ℕ) : ℝ)) ^ (2 * h) := by exact_mod_cast h1
        _ ≤ x1 ^ (2 * h) := pow_le_pow_left₀ (Nat.cast_nonneg _) hmax _
        _ ≤ X ^ (1 / 200 : ℝ) := hx1_pow
        _ ≤ X ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h4h_le : (4 : ℝ) ^ h ≤ X ^ (1 / 48 : ℝ) := by
      have h1 : (4 : ℝ) ^ h = Real.exp ((h : ℝ) * Real.log 4) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]; ring_nf
      have h2 : X ^ (1 / 48 : ℝ) = Real.exp ((1 / 48 : ℝ) * Real.log X) := by
        rw [Real.rpow_def_of_pos hX_pos]; ring_nf
      rw [h1, h2]
      apply Real.exp_le_exp.mpr
      have hlogX_ge : H ^ 4 / 24 ≤ Real.log X := by
        have h5 := Real.pow_div_factorial_le_exp H hH_pos.le 4
        have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
        have hexpH : Real.exp H = Real.log X := Real.exp_log hlogX_pos
        rw [hfac4, hexpH] at h5; exact h5
      have hlog4 : Real.log 4 ≤ 2 := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        simpa using Real.log_le_log (by norm_num) h4
      have h3 : (h : ℝ) * Real.log 4 ≤ 4 * H ^ 2 := by nlinarith
      have hH2 : (240 : ℝ) ^ 2 ≤ H ^ 2 := by nlinarith
      have h4 : 4 * H ^ 2 ≤ (1 / 48 : ℝ) * (H ^ 4 / 24) := by nlinarith
      linarith
    have hQ1_cn : Q1.coeffNorm ≤ X ^ (1 / 48 : ℝ) * X ^ (1 / 200 : ℝ) := by
      calc Q1.coeffNorm ≤ P1.coeffNorm ^ (2 * h) := charPolyPow_coeffNorm rs.hB_prime P1 (2 * h)
        _ ≤ (2 * x1) ^ (2 * h) := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hP1_cn _
        _ = (4 : ℝ) ^ h * x1 ^ (2 * h) := by
            rw [mul_pow, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
        _ ≤ X ^ (1 / 48 : ℝ) * X ^ (1 / 200 : ℝ) := mul_le_mul h4h_le hx1_pow (by positivity) (by positivity)
    -- Apply Prop21 transfer to Q1!
    have htr_Q := htr X (by linarith) Q1 hQ1_len
    simp only [↓reduceIte] at htr_Q
    -- Independent mean of Q1 via cosh-Chernoff!
    let σ_sq : ℝ := 4 * (1 + C_m2) * H
    have hσ_pos : 0 < σ_sq := by positivity
    have hσ_ge : ∑ p ∈ primeBlock B X 1,
        (E.ap p / Real.sqrt (p : ℝ) * wSmooth (blockX X l) p) ^ 2 ≤ σ_sq := by
      calc ∑ p ∈ primeBlock B X 1, (E.ap p / Real.sqrt (p : ℝ) * wSmooth (blockX X l) p) ^ 2
          ≤ ∑ p ∈ primeBlock B X 1, 4 * ((1 : ℝ) / (p : ℝ)) := by
            apply Finset.sum_le_sum; intro p hp
            obtain ⟨hp3, hap⟩ := primeBlock_good rs.h2B hhasse hp
            have hw : 0 ≤ wSmooth (blockX X l) p ∧ wSmooth (blockX X l) p ≤ 1 :=
              ⟨wSmooth_nonneg _ _, wSmooth_le_one (by linarith [blockX_ge_three hX16 hH240 hl1]) (by omega)⟩
            rw [mul_pow, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (p : ℝ))]
            have hap2 : (E.ap p) ^ 2 ≤ 4 := by
              rw [← sq_abs (E.ap p)]
              exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hap 2) (by norm_num)
            have hw2 : (wSmooth (blockX X l) p) ^ 2 ≤ 1 := by nlinarith
            calc (E.ap p) ^ 2 / (p : ℝ) * (wSmooth (blockX X l) p) ^ 2
                ≤ (4 / (p : ℝ)) * 1 := mul_le_mul (div_le_div_of_nonneg_right hap2 (by positivity)) hw2 (sq_nonneg _) (by positivity)
              _ = 4 * (1 / (p : ℝ)) := by ring
        _ = 4 * ∑ p ∈ primeBlock B X 1, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * (H + C_m2) := by linarith
        _ ≤ σ_sq := by dsimp only [σ_sq]; nlinarith
    have hQ1_mean : Q1.indepMean E 0 ≤ 2 * (2 * Real.exp 1 * σ_sq * (h : ℝ)) ^ h := by
      have hS1_gd : ∀ p ∈ primeBlock B X 1, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp =>
        primeBlock_good rs.h2B hhasse hp
      rw [charPoly_indepMean_eq_indepExp E 0 hS1_gd Q1 (charPolyPow_supportedIn rs.hB_prime (polyBlockPPrime_supportedIn _ _ _ _ _ _) _)]
      have hcongr : (fun assign : primeBlock B X 1 → Fin 3 => Q1.eval (extAssign (primeBlock B X 1) assign)) =
          (fun assign : primeBlock B X 1 → Fin 3 =>
            (∑ p ∈ primeBlock B X 1, (E.ap p / Real.sqrt (p : ℝ) * wSmooth (blockX X l) p) *
              (extAssign (primeBlock B X 1) assign p : ℝ)) ^ (2 * h)) := by
        funext assign; rw [charPolyPow_eval, polyBlockPPrime_eval]
      rw [hcongr]
      exact indepExp_linearSum_even_moment E (primeBlock B X 1) hS1_gd _ hσ_pos hσ_ge hh1
    -- Combine Markov + transfer!
    have havg_le :
        progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
          if (blockM H 1 : ℝ) / C₀ < |blockP E B X l 1 (chiQuad d)| then (1 : ℝ) else 0) ≤
        (2 * C₀ / (blockM H 1 : ℝ)) ^ (2 * h) *
          (2 * (2 * Real.exp 1 * σ_sq * (h : ℝ)) ^ h +
            C_tr * (X ^ (1 / 48 : ℝ) * X ^ (1 / 200 : ℝ)) * X ^ (-(1 / 11 : ℝ))) := by
      have hm := progAvg_mono N₀ κ a Φ hM0_pos Lval 0 hL_nn hpt
      rw [progAvg_const_mul] at hm
      have htr_up : progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => Q1.eval (chiQuad d)) ≤
          2 * (2 * Real.exp 1 * σ_sq * (h : ℝ)) ^ h +
            C_tr * (X ^ (1 / 48 : ℝ) * X ^ (1 / 200 : ℝ)) * X ^ (-(1 / 11 : ℝ)) := by
        have h1 := (abs_le.mp htr_Q).2
        have h2 : C_tr * Q1.coeffNorm * X ^ (-(1 / 11 : ℝ)) ≤
            C_tr * (X ^ (1 / 48 : ℝ) * X ^ (1 / 200 : ℝ)) * X ^ (-(1 / 11 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ1_cn hCtr_pos.le) (by positivity)
        linarith
      exact le_trans hm (mul_le_mul_of_nonneg_left htr_up (by positivity))
    -- Term 1 ≤ 2 * exp(-3 * H^2)
    have ht1 : (2 * C₀ / (blockM H 1 : ℝ)) ^ (2 * h) * (2 * (2 * Real.exp 1 * σ_sq * (h : ℝ)) ^ h) ≤
        2 * Real.exp (-(3 * H ^ 2)) := by
      have heq : (2 * C₀ / (blockM H 1 : ℝ)) ^ (2 * h) * (2 * (2 * Real.exp 1 * σ_sq * (h : ℝ)) ^ h) =
          2 * (8 * Real.exp 1 * C₀ ^ 2 * σ_sq * (h : ℝ) / (blockM H 1 : ℝ) ^ 2) ^ h := by
        rw [pow_mul, ← mul_assoc, mul_comm _ 2, mul_assoc, ← mul_pow]
        congr 2; ring
      rw [heq]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hbase : 8 * Real.exp 1 * C₀ ^ 2 * σ_sq * (h : ℝ) / (blockM H 1 : ℝ) ^ 2 ≤ Real.exp (-2) := by
        have hH_cm : C_mom * Real.exp 2 + 10 ≤ H :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hH_ge))
        have hnum : 8 * Real.exp 1 * C₀ ^ 2 * σ_sq * (h : ℝ) ≤ C_mom * H ^ 3 := by
          calc 8 * Real.exp 1 * C₀ ^ 2 * σ_sq * (h : ℝ)
              ≤ 8 * Real.exp 1 * C₀ ^ 2 * σ_sq * (2 * H ^ 2) :=
                mul_le_mul_of_nonneg_left hh_le (by positivity)
            _ = C_mom * H ^ 3 := by dsimp only [C_mom, σ_sq]; ring
        have hden : H ^ 6 ≤ (blockM H 1 : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hm1_ge 2; linarith
        have hratio : C_mom * H ^ 3 / H ^ 6 ≤ Real.exp (-2) := by
          have hsimp : C_mom * H ^ 3 / H ^ 6 = C_mom / H ^ 3 := by field_simp [hH_pos.ne']
          rw [hsimp, Real.exp_neg, div_le_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 2)]
          have h1 : C_mom * Real.exp 2 ≤ H := by linarith
          have h2 : H ≤ H ^ 3 := by nlinarith
          linarith
        calc 8 * Real.exp 1 * C₀ ^ 2 * σ_sq * (h : ℝ) / (blockM H 1 : ℝ) ^ 2
            ≤ (C_mom * H ^ 3) / H ^ 6 := div_le_div₀ (by positivity) hnum (by positivity) hden
          _ ≤ Real.exp (-2) := hratio
      calc (8 * Real.exp 1 * C₀ ^ 2 * σ_sq * (h : ℝ) / (blockM H 1 : ℝ) ^ 2) ^ h
          ≤ (Real.exp (-2)) ^ h := pow_le_pow_left₀ (by positivity) hbase h
        _ = Real.exp ((h : ℝ) * (-2)) := (Real.exp_nat_mul (-2) h).symm
        _ ≤ Real.exp (-(3 * H ^ 2)) := Real.exp_le_exp.mpr (by linarith)
    -- Term 2 ≤ C_tr * X^(-1/24)
    have ht2 : (2 * C₀ / (blockM H 1 : ℝ)) ^ (2 * h) *
        (C_tr * (X ^ (1 / 48 : ℝ) * X ^ (1 / 200 : ℝ)) * X ^ (-(1 / 11 : ℝ))) ≤
        C_tr * X ^ (-(1 / 24 : ℝ)) := by
      have hbase1 : 2 * C₀ / (blockM H 1 : ℝ) ≤ 1 := by
        rw [div_le_one hm1_pos]
        have hH_c0 : 6 * C₀ * (1 + C_m2) + 10 ≤ H :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hH_ge)
        have h1 : 2 * C₀ ≤ H := by nlinarith
        nlinarith
      have hpow1 : (2 * C₀ / (blockM H 1 : ℝ)) ^ (2 * h) ≤ 1 := pow_le_one₀ (by positivity) hbase1
      have hexp : X ^ (1 / 48 : ℝ) * X ^ (1 / 200 : ℝ) * X ^ (-(1 / 11 : ℝ)) ≤ X ^ (-(1 / 24 : ℝ)) := by
        rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      calc _ ≤ 1 * (C_tr * (X ^ (1 / 48 : ℝ) * X ^ (1 / 200 : ℝ)) * X ^ (-(1 / 11 : ℝ))) :=
            mul_le_mul_of_nonneg_right hpow1 (by positivity)
        _ = C_tr * (X ^ (1 / 48 : ℝ) * X ^ (1 / 200 : ℝ) * X ^ (-(1 / 11 : ℝ))) := by ring
        _ ≤ C_tr * X ^ (-(1 / 24 : ℝ)) := mul_le_mul_of_nonneg_left hexp hCtr_pos.le
    rw [mul_add] at havg_le; linarith
  -- Union bound over l ∈ Icc 1 J
  have hunion : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
      (if ∃ l ∈ Finset.Icc 1 J, (blockM H 1 : ℝ) / C₀ < |blockP E B X l 1 (chiQuad d)| then (1 : ℝ) else 0) ≤
      ∑ l ∈ Finset.Icc 1 J,
        (if (blockM H 1 : ℝ) / C₀ < |blockP E B X l 1 (chiQuad d)| then (1 : ℝ) else 0) := by
    intro d _ _
    split_ifs with hex
    · obtain ⟨l₀, hl₀, hbad₀⟩ := hex
      have h := Finset.single_le_sum
        (f := fun l : ℕ => if (blockM H 1 : ℝ) / C₀ < |blockP E B X l 1 (chiQuad d)| then (1 : ℝ) else 0)
        (fun l _ => by split_ifs <;> norm_num) hl₀
      simpa [hbad₀] using h
    · exact Finset.sum_nonneg fun l _ => by split_ifs <;> norm_num
  have hmono := progAvg_mono N₀ κ a Φ hM0_pos Lval 0 hL_nn hunion
  rw [progAvg_sum] at hmono
  have hX24 : X ^ (-(1 / 24 : ℝ)) ≤ Real.exp (-(3 * H ^ 2)) := by
    rw [Real.rpow_def_of_pos hX_pos]
    apply Real.exp_le_exp.mpr
    have hlogX_ge : H ^ 4 / 24 ≤ Real.log X := by
      have h5 := Real.pow_div_factorial_le_exp H hH_pos.le 4
      have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      have hexpH : Real.exp H = Real.log X := Real.exp_log hlogX_pos
      rw [hfac4, hexpH] at h5; exact h5
    have hH2 : (240 : ℝ) ^ 2 ≤ H ^ 2 := by nlinarith
    have h4 : 3 * H ^ 2 ≤ (1 / 24 : ℝ) * (H ^ 4 / 24) := by nlinarith
    linarith
  have hcard : ((Finset.Icc 1 J).card : ℝ) ≤ 7 * H := by
    have hc : (Finset.Icc 1 J).card = J := by rw [Nat.card_Icc]; omega
    rw [hc]; linarith
  have hpref_le : 7 * H * (2 + C_tr) ≤ Real.exp (H ^ 2) := by
    have hH_c : Real.log (1 + 24 * (1 + C_tr)) + 10 ≤ H :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hH_ge))
    have h1 : 24 * (1 + C_tr) ≤ Real.exp H := by
      calc 24 * (1 + C_tr) ≤ 1 + 24 * (1 + C_tr) := by linarith
        _ = Real.exp (Real.log (1 + 24 * (1 + C_tr))) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp H := Real.exp_le_exp.mpr (by linarith)
    have h2 : H ≤ Real.exp H := by linarith [Real.add_one_le_exp H]
    have h3 : 7 * H * (2 + C_tr) ≤ Real.exp (2 * H) := by
      rw [show 2 * H = H + H by ring, Real.exp_add]
      have h7 : 7 * (2 + C_tr) ≤ 24 * (1 + C_tr) := by linarith
      calc 7 * H * (2 + C_tr) = H * (7 * (2 + C_tr)) := by ring
        _ ≤ Real.exp H * (24 * (1 + C_tr)) := mul_le_mul h2 h7 (by positivity) (Real.exp_pos _).le
        _ ≤ Real.exp H * Real.exp H := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    exact le_trans h3 (Real.exp_le_exp.mpr (by nlinarith))
  calc _ ≤ ∑ l ∈ Finset.Icc 1 J, (2 * Real.exp (-(3 * H ^ 2)) + C_tr * X ^ (-(1 / 24 : ℝ))) :=
        le_trans hmono (Finset.sum_le_sum hsingle_l)
    _ ≤ ∑ _l ∈ Finset.Icc 1 J, ((2 + C_tr) * Real.exp (-(3 * H ^ 2))) := by
        apply Finset.sum_le_sum; intro _ _; nlinarith
    _ = ((Finset.Icc 1 J).card : ℝ) * ((2 + C_tr) * Real.exp (-(3 * H ^ 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (7 * H * (2 + C_tr)) * Real.exp (-(3 * H ^ 2)) := by
        have : 0 ≤ (2 + C_tr) * Real.exp (-(3 * H ^ 2)) := by positivity
        nlinarith
    _ ≤ Real.exp (H ^ 2) * Real.exp (-(3 * H ^ 2)) :=
        mul_le_mul_of_nonneg_right hpref_le (Real.exp_pos _).le
    _ = Real.exp (-(2 * H ^ 2)) := by rw [← Real.exp_add]; congr 1; ring

/-! ## 2. Harper multiscale stopping polynomial `Q_{i,l} / ρ_i` (`i ≥ 2`) -/

/-- Stopping exponent `s_i = ⌊10⁻⁵ / θ_i⌋₊`. -/
noncomputable def stopS (H : ℝ) (i : ℕ) : ℕ :=
  ⌊(1 / 100000 : ℝ) / blockTheta H i⌋₊

/-- Stopping decay factor `ρ_i = exp(-(1/4) s_i log(1 / θ_i))`. -/
noncomputable def stopRho (H : ℝ) (i : ℕ) : ℝ :=
  Real.exp (-(1 / 4 : ℝ) * (stopS H i : ℝ) * Real.log (1 / blockTheta H i))

/-- Normalized Harper stopping polynomial `Q_{i,l} / ρ_i = ρ_i⁻¹ * (C₀ P_i^{(l)} / m_i)^{2 s_i}`. -/
noncomputable def polyStopQ (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X C₀ : ℝ) (l i : ℕ) : CharPoly B :=
  let H := logLog X
  charPolySmul ((stopRho H i)⁻¹)
    (charPolyPow hB
      (charPolySmul (C₀ / (blockM H i : ℝ)) (polyBlockP E B hB X l i))
      (2 * stopS H i))

lemma polyStopQ_eval (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X C₀ : ℝ) (l i : ℕ) (χ : ℕ → ℤ) :
    (polyStopQ E B hB X C₀ l i).eval χ =
      (stopRho (logLog X) i)⁻¹ *
        (C₀ / (blockM (logLog X) i : ℝ) * blockP E B X l i χ) ^ (2 * stopS (logLog X) i) := by
  unfold polyStopQ
  rw [charPolySmul_eval, charPolyPow_eval, charPolySmul_eval, polyBlockP_eval]

lemma polyStopQ_nonneg (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X C₀ : ℝ) (l i : ℕ) :
    (polyStopQ E B hB X C₀ l i).nonnegOnAssign := by
  intro χ _
  rw [polyStopQ_eval, pow_mul]
  exact mul_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) (pow_nonneg (sq_nonneg _) _)

lemma polyStopQ_ge_inv_rho_of_bad (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    {X C₀ : ℝ} (hC0 : 0 < C₀) (hH : 0 < logLog X) (l i : ℕ) (χ : ℕ → ℤ)
    (hbad : (blockM (logLog X) i : ℝ) / C₀ < |blockP E B X l i χ|) :
    (stopRho (logLog X) i)⁻¹ ≤ (polyStopQ E B hB X C₀ l i).eval χ := by
  rw [polyStopQ_eval]
  have hm_pos : (0 : ℝ) < (blockM (logLog X) i : ℝ) := by
    have := blockM_ge_two hH i; positivity
  have h1_le : 1 ≤ |C₀ / (blockM (logLog X) i : ℝ) * blockP E B X l i χ| := by
    rw [abs_mul, abs_of_pos (div_pos hC0 hm_pos)]
    have hmul := mul_le_mul_of_nonneg_left hbad.le (div_nonneg hC0.le hm_pos.le)
    have hsimp : (C₀ / (blockM (logLog X) i : ℝ)) * ((blockM (logLog X) i : ℝ) / C₀) = 1 := by
      field_simp [hC0.ne', hm_pos.ne']
    linarith
  have hpow : 1 ≤ (C₀ / (blockM (logLog X) i : ℝ) * blockP E B X l i χ) ^ (2 * stopS (logLog X) i) := by
    have h := one_le_pow₀ h1_le (n := 2 * stopS (logLog X) i)
    rwa [pow_mul, sq_abs, ← pow_mul] at h
  exact le_mul_of_one_le_right (inv_nonneg.mpr (Real.exp_pos _).le) hpow

set_option maxHeartbeats 800000 in
/-- `polyStopQ` is permitted after block `i - 1` (`2 ≤ i ≤ l ≤ J`) for `δ ≤ δ_stop` and large `X`:
supported above `x_{i-1}`, nonnegative, `indepMean E 0 ≤ 1`, length and coeffNorm `≤ X^{1/1000}`. -/
theorem polyStopQ_permitted (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (h2B : 2 ∈ B) (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    (primes : PrimeSumCitedInput E B) {C₀ : ℝ} (hC0 : 1 ≤ C₀) :
    ∃ δ_stop : ℝ, 0 < δ_stop ∧ δ_stop ≤ 1 / 1000000 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ_stop →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
          let H := logLog X
          let J := blockJ H δ
          ∀ i l : ℕ, 2 ≤ i → i ≤ l → l ≤ J →
            let Q := polyStopQ E B hB X C₀ l i
            Q.supportedAbove (blockX X (i - 1)) ∧
            Q.nonnegOnAssign ∧
            Q.indepMean E 0 ≤ 1 ∧
            (Q.length : ℝ) ≤ X ^ (1 / 1000 : ℝ) ∧
            Q.coeffNorm ≤ X ^ (1 / 1000 : ℝ) := by
  obtain ⟨C_m2, hCm2_pos, hm2⟩ := primes.mertens_second
  let V_blk : ℝ := Real.log 2 + 2 * C_m2
  have hV_pos : 0 < V_blk := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  let σ_sq : ℝ := 4 * V_blk
  let C_sq : ℝ := 3 * V_blk
  -- Subgaussian constant: (4 C₀² * (4 e σ_sq + C_sq² + 1)) * (1/100000) * θ^(1/2) ≤ θ^(1/4)
  let C_sub : ℝ := 4 * C₀ ^ 2 * (4 * Real.exp 1 * σ_sq + C_sq ^ 2 + 1)
  have hCsub_pos : 0 < C_sub := by positivity
  let δ_stop : ℝ := min (1 / 1000000 : ℝ) ((C_sub + 1) ^ (-4 : ℤ))
  have hδs_pos : 0 < δ_stop := lt_min (by norm_num) (by positivity)
  refine ⟨δ_stop, hδs_pos, min_le_left _ _, ?_⟩
  intro δ hδ0 hδ_le
  -- Choose X₀ large enough that H ≥ 240, H^4 ≥ 1/δ, 4 C₀ ≤ x_1, and H^4 log H ≤ (1/10000) log X
  let H_req : ℝ := max 240 (max (δ ^ (-(1 / 4 : ℝ)) + 1) (max (Real.log (1 + 4 * C₀) + 10) 100000))
  let X₀ : ℝ := max 16 (Real.exp (Real.exp H_req))
  refine ⟨X₀, le_max_left _ _, ?_⟩
  intro X hX H J i l hi2 hil hlJ Q
  have hX16 : 16 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hH_ge : H_req ≤ H := by
    have h1 : Real.exp (Real.exp H_req) ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp H_req ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos _) h1
    simpa [H, logLog] using Real.log_le_log (Real.exp_pos _) h2
  have hH240 : 240 ≤ H := le_trans (le_max_left _ _) hH_ge
  have hH_pos : 0 < H := by linarith
  have hJ1 : 1 ≤ J := by omega
  have hthi : blockTheta H i ≤ δ :=
    le_trans (blockTheta_mono hH_pos (le_trans hil hlJ)) (blockTheta_blockJ_le hH_pos hδ0 hJ1)
  have hthi_pos : 0 < blockTheta H i := blockTheta_pos hH_pos i
  have hthi_le_s : blockTheta H i ≤ δ_stop := le_trans hthi hδ_le
  have hthi_1m : blockTheta H i ≤ 1 / 1000000 := le_trans hthi_le_s (min_le_left _ _)
  let s : ℕ := stopS H i
  have hs_ge1 : 1 ≤ s := by
    have h10 : (10 : ℝ) ≤ (1 / 100000 : ℝ) / blockTheta H i := by
      rw [le_div_iff₀ hthi_pos]; linarith
    have : 10 ≤ s := Nat.le_floor h10
    omega
  have hs_le : (s : ℝ) ≤ (1 / 100000 : ℝ) / blockTheta H i := Nat.floor_le (by positivity)
  have hs_mul_th : (s : ℝ) * blockTheta H i ≤ 1 / 100000 := by
    have := mul_le_mul_of_nonneg_right hs_le hthi_pos.le
    rwa [div_mul_cancel₀ _ hthi_pos.ne'] at this
  -- 1. Supported above blockX X (i - 1)
  have hsupp_in : Q.supportedIn (primeBlock B X i) :=
    charPolySmul_supportedIn (charPolyPow_supportedIn hB
      (charPolySmul_supportedIn (polyBlockP_supportedIn E B hB X l i)) _)
  have hsupp_ab : Q.supportedAbove (blockX X (i - 1)) :=
    charPoly_supportedAbove_of_supportedIn hsupp_in fun p hp =>
      (primeBlock_range_bounds hX16 hH240 hp).2 hi2
  -- 2. Independent mean ≤ 1
  have hmean : Q.indepMean E 0 ≤ 1 := by
    let S := primeBlock B X i
    have hS_gd : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp => primeBlock_good h2B hhasse hp
    rw [charPoly_indepMean_eq_indepExp E 0 hS_gd Q hsupp_in]
    -- Pointwise: (P_i)^{2 s} ≤ 2^{2 s} ((P'_i)^{2 s} + C_sq^{2 s})
    have hinv_i : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ V_blk := by
      have h := sum_inv_primeBlock_le E B hCm2_pos hm2 hX16 hH240 (i := i) (by omega) (by linarith)
      have hne1 : i ≠ 1 := by omega
      simpa only [hne1, ↓reduceIte] using h
    have hpt_P : ∀ assign : S → Fin 3,
        let χ := extAssign S assign
        (blockP E B X l i χ) ^ (2 * s) ≤
          4 ^ s * ((∑ p ∈ S, E.ap p / Real.sqrt (p : ℝ) * wSmooth (blockX X l) p * (χ p : ℝ)) ^ (2 * s) +
            (C_sq ^ 2) ^ s) := by
      intro assign; dsimp only
      set χ := extAssign S assign
      set a := ∑ p ∈ S, E.ap p / Real.sqrt (p : ℝ) * wSmooth (blockX X l) p * (χ p : ℝ)
      set b := blockP E B X l i χ - a
      have hb_le : |b| ≤ C_sq := by
        have h := abs_blockP_sub_prime_le E B hB h2B hhasse hX16 hH240 (l := l) (i := i) (by omega) χ (extAssign_values S assign)
        rw [polyBlockPPrime_eval] at h
        dsimp only [b, a, C_sq]; linarith
      have hab : |blockP E B X l i χ| ≤ |a| + C_sq := by
        have : blockP E B X l i χ = a + b := by dsimp only [b]; ring
        rw [this]; exact (abs_add_le a b).trans (by linarith)
      have hsq : (blockP E B X l i χ) ^ 2 ≤ 2 * (a ^ 2 + C_sq ^ 2) := by
        have h1 : (blockP E B X l i χ) ^ 2 ≤ (|a| + C_sq) ^ 2 := by
          rw [← sq_abs (blockP E B X l i χ)]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
        have h2 : (|a| + C_sq) ^ 2 ≤ 2 * (a ^ 2 + C_sq ^ 2) := by
          nlinarith [sq_nonneg (|a| - C_sq), sq_abs a]
        linarith
      have hsum_pow : (a ^ 2 + C_sq ^ 2) ^ s ≤ 2 ^ s * ((a ^ 2) ^ s + (C_sq ^ 2) ^ s) := by
        have hle_max : a ^ 2 + C_sq ^ 2 ≤ 2 * max (a ^ 2) (C_sq ^ 2) := by
          rcases le_total (a ^ 2) (C_sq ^ 2) with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith
        calc (a ^ 2 + C_sq ^ 2) ^ s ≤ (2 * max (a ^ 2) (C_sq ^ 2)) ^ s :=
              pow_le_pow_left₀ (by positivity) hle_max s
          _ = 2 ^ s * (max (a ^ 2) (C_sq ^ 2)) ^ s := mul_pow _ _ _
          _ ≤ 2 ^ s * ((a ^ 2) ^ s + (C_sq ^ 2) ^ s) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rcases le_total (a ^ 2) (C_sq ^ 2) with h | h
              · rw [max_eq_right h]; linarith [pow_nonneg (sq_nonneg a) s]
              · rw [max_eq_left h]; linarith [pow_nonneg (sq_nonneg C_sq) s]
      calc (blockP E B X l i χ) ^ (2 * s) = ((blockP E B X l i χ) ^ 2) ^ s := pow_mul _ _ _
        _ ≤ (2 * (a ^ 2 + C_sq ^ 2)) ^ s := pow_le_pow_left₀ (sq_nonneg _) hsq s
        _ = 2 ^ s * (a ^ 2 + C_sq ^ 2) ^ s := mul_pow _ _ _
        _ ≤ 2 ^ s * (2 ^ s * ((a ^ 2) ^ s + (C_sq ^ 2) ^ s)) := mul_le_mul_of_nonneg_left hsum_pow (by positivity)
        _ = 4 ^ s * (a ^ (2 * s) + (C_sq ^ 2) ^ s) := by
            rw [← mul_assoc, ← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num, pow_mul]
    have hσ_ge : ∑ p ∈ S, (E.ap p / Real.sqrt (p : ℝ) * wSmooth (blockX X l) p) ^ 2 ≤ σ_sq := by
      calc _ ≤ ∑ p ∈ S, 4 * ((1 : ℝ) / (p : ℝ)) := by
            apply Finset.sum_le_sum; intro p hp
            obtain ⟨hp3, hap⟩ := primeBlock_good h2B hhasse hp
            have hw : 0 ≤ wSmooth (blockX X l) p ∧ wSmooth (blockX X l) p ≤ 1 :=
              ⟨wSmooth_nonneg _ _, wSmooth_le_one (by linarith [blockX_ge_three hX16 hH240 (by omega : 1 ≤ l)]) (by omega)⟩
            rw [mul_pow, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (p : ℝ))]
            have hap2 : (E.ap p) ^ 2 ≤ 4 := by
              rw [← sq_abs (E.ap p)]
              exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hap 2) (by norm_num)
            have hw2 : (wSmooth (blockX X l) p) ^ 2 ≤ 1 := by nlinarith
            calc (E.ap p) ^ 2 / (p : ℝ) * (wSmooth (blockX X l) p) ^ 2
                ≤ (4 / (p : ℝ)) * 1 := mul_le_mul (div_le_div_of_nonneg_right hap2 (by positivity)) hw2 (sq_nonneg _) (by positivity)
              _ = 4 * (1 / (p : ℝ)) := by ring
        _ = 4 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ σ_sq := by dsimp only [σ_sq]; linarith
    have hP_mom : indepExp E 0 S (fun assign => (blockP E B X l i (extAssign S assign)) ^ (2 * s)) ≤
        4 ^ s * ((4 * Real.exp 1 * σ_sq + C_sq ^ 2 + 1) * (s : ℝ)) ^ s := by
      have hmono := indepExp_mono E 0 S hS_gd hpt_P
      rw [indepExp_const_mul, indepExp_add] at hmono
      have hlin := indepExp_linearSum_even_moment E S hS_gd
        (fun p => E.ap p / Real.sqrt (p : ℝ) * wSmooth (blockX X l) p) (by positivity) hσ_ge hs_ge1
      have hconst : indepExp E 0 S (fun _ => (C_sq ^ 2) ^ s) = (C_sq ^ 2) ^ s := by
        have h1 := indepExp_const_mul E 0 S ((C_sq ^ 2) ^ s) (fun _ => (1 : ℝ))
        simp only [mul_one] at h1
        rw [h1, indepExp_one E 0 S hS_gd, mul_one]
      rw [hconst] at hmono
      have hs1_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge1
      have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ s := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs_ge1
      have hcomb : 2 * (2 * Real.exp 1 * σ_sq * (s : ℝ)) ^ s + (C_sq ^ 2) ^ s ≤
          ((4 * Real.exp 1 * σ_sq + C_sq ^ 2 + 1) * (s : ℝ)) ^ s := by
        have h1 : 2 * (2 * Real.exp 1 * σ_sq * (s : ℝ)) ^ s ≤ (4 * Real.exp 1 * σ_sq * (s : ℝ)) ^ s := by
          calc 2 * (2 * Real.exp 1 * σ_sq * (s : ℝ)) ^ s
              ≤ 2 ^ s * (2 * Real.exp 1 * σ_sq * (s : ℝ)) ^ s :=
                mul_le_mul_of_nonneg_right h2_le (by positivity)
            _ = (4 * Real.exp 1 * σ_sq * (s : ℝ)) ^ s := by rw [← mul_pow]; congr 1; ring
        have h2 : (C_sq ^ 2) ^ s ≤ (C_sq ^ 2 * (s : ℝ)) ^ s :=
          pow_le_pow_left₀ (by positivity) (by nlinarith) s
        have h3 : (4 * Real.exp 1 * σ_sq * (s : ℝ)) ^ s + (C_sq ^ 2 * (s : ℝ)) ^ s ≤
            ((4 * Real.exp 1 * σ_sq + C_sq ^ 2 + 1) * (s : ℝ)) ^ s := by
          -- Wait: x^s + y^s ≤ (x + y)^s for x, y ≥ 0, s ≥ 1!
          have hx : 0 ≤ 4 * Real.exp 1 * σ_sq * (s : ℝ) := by positivity
          have hy : 0 ≤ C_sq ^ 2 * (s : ℝ) := by positivity
          -- prove x^s + y^s ≤ (x + y)^s directly in 3 lines!
          have hpow_add : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → u ^ s + v ^ s ≤ (u + v) ^ s := by
            intro u v hu hv
            rcases eq_or_lt_of_le (add_nonneg hu hv) with h0 | hpos
            · have hu0 : u = 0 := by linarith
              have hv0 : v = 0 := by linarith
              rw [hu0, hv0, zero_add, zero_pow (by omega : s ≠ 0), add_zero]
            · have hu1 : u / (u + v) ≤ 1 := by rw [div_le_one hpos]; linarith
              have hv1 : v / (u + v) ≤ 1 := by rw [div_le_one hpos]; linarith
              have hup : (u / (u + v)) ^ s ≤ u / (u + v) := by
                calc (u / (u + v)) ^ s = (u / (u + v)) ^ (s - 1) * (u / (u + v)) := by
                      rw [← pow_succ, Nat.sub_add_cancel hs_ge1]
                  _ ≤ 1 * (u / (u + v)) := mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hu1) (by positivity)
                  _ = u / (u + v) := one_mul _
              have hvp : (v / (u + v)) ^ s ≤ v / (u + v) := by
                calc (v / (u + v)) ^ s = (v / (u + v)) ^ (s - 1) * (v / (u + v)) := by
                      rw [← pow_succ, Nat.sub_add_cancel hs_ge1]
                  _ ≤ 1 * (v / (u + v)) := mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hv1) (by positivity)
                  _ = v / (u + v) := one_mul _
              have hsum1 : (u / (u + v)) ^ s + (v / (u + v)) ^ s ≤ 1 := by
                have hadd : u / (u + v) + v / (u + v) = 1 := by field_simp [hpos.ne']
                linarith
              rw [div_pow, div_pow, ← add_div, div_le_one (pow_pos hpos s)] at hsum1
              exact hsum1
          have h4 := hpow_add hx hy
          have h5 : 4 * Real.exp 1 * σ_sq * (s : ℝ) + C_sq ^ 2 * (s : ℝ) ≤
              (4 * Real.exp 1 * σ_sq + C_sq ^ 2 + 1) * (s : ℝ) := by nlinarith
          exact le_trans h4 (pow_le_pow_left₀ (by positivity) h5 s)
        linarith
      exact le_trans hmono (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    -- Now divide by (m_i / C₀)^(2 s) and stopRho H i!
    have hQ_eq : indepExp E 0 S (fun assign => Q.eval (extAssign S assign)) =
        (stopRho H i)⁻¹ * (C₀ / (blockM H i : ℝ)) ^ (2 * s) *
          indepExp E 0 S (fun assign => (blockP E B X l i (extAssign S assign)) ^ (2 * s)) := by
      rw [← indepExp_const_mul]
      congr 1; funext assign
      rw [polyStopQ_eval, mul_pow, mul_assoc]
    rw [hQ_eq]
    have hm_ge : (blockTheta H i) ^ (-(3 / 4 : ℝ)) ≤ (blockM H i : ℝ) := blockM_ge_theta_rpow hH_pos i
    have hm_sq : (blockTheta H i) ^ (-(3 / 2 : ℝ)) ≤ (blockM H i : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hm_ge 2
      rwa [← Real.rpow_natCast, ← Real.rpow_mul hthi_pos.le,
        show (-(3 / 4 : ℝ)) * (2 : ℕ) = -(3 / 2 : ℝ) by norm_num] at h
    have hbase_le : C_sub * (s : ℝ) / (blockM H i : ℝ) ^ 2 ≤ (blockTheta H i) ^ (1 / 4 : ℝ) := by
      have h1 : C_sub * (s : ℝ) / (blockM H i : ℝ) ^ 2 ≤
          C_sub * (blockTheta H i) ^ (-1 : ℝ) / (blockTheta H i) ^ (-(3 / 2 : ℝ)) := by
        have hs1 : (s : ℝ) ≤ (blockTheta H i) ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one, ← one_div]
          exact le_trans hs_le (div_le_div_of_nonneg_right (by norm_num) hthi_pos.le)
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hs1 hCsub_pos.le) (by positivity) hm_sq
      have h2 : (blockTheta H i) ^ (-1 : ℝ) / (blockTheta H i) ^ (-(3 / 2 : ℝ)) =
          (blockTheta H i) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_sub hthi_pos]; norm_num
      conv_rhs at h1 => rw [mul_div_assoc, h2]
      have hCsub_th : C_sub * (blockTheta H i) ^ (1 / 4 : ℝ) ≤ 1 := by
        have hle : blockTheta H i ≤ (C_sub + 1) ^ (-4 : ℤ) := le_trans hthi_le_s (min_le_right _ _)
        have hpow := Real.rpow_le_rpow hthi_pos.le hle (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [show ((C_sub + 1) ^ (-4 : ℤ) : ℝ) = (C_sub + 1) ^ (-4 : ℝ) by exact_mod_cast Real.rpow_intCast _ _,
          ← Real.rpow_mul (by positivity), show (-4 : ℝ) * (1 / 4 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one] at hpow
        have hmul := mul_le_mul_of_nonneg_left hpow hCsub_pos.le
        have hlt1 : C_sub * (C_sub + 1)⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ (by positivity)]; linarith
        linarith
      have hsplit : (blockTheta H i) ^ (1 / 2 : ℝ) = (blockTheta H i) ^ (1 / 4 : ℝ) * (blockTheta H i) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hthi_pos]; norm_num
      rw [hsplit, ← mul_assoc] at h1
      have h3 : (C_sub * (blockTheta H i) ^ (1 / 4 : ℝ)) * (blockTheta H i) ^ (1 / 4 : ℝ) ≤
          1 * (blockTheta H i) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hCsub_th (by positivity)
      linarith
    have hrho_eq : ((blockTheta H i) ^ (1 / 4 : ℝ)) ^ s = stopRho H i := by
      unfold stopRho
      rw [← Real.rpow_natCast, ← Real.rpow_mul hthi_pos.le, Real.rpow_def_of_pos hthi_pos]
      congr 1
      dsimp only [s]
      rw [show 1 / blockTheta H i = (blockTheta H i)⁻¹ from one_div _, Real.log_inv]; ring
    have hmul_le : (C₀ / (blockM H i : ℝ)) ^ (2 * s) *
        (4 ^ s * ((4 * Real.exp 1 * σ_sq + C_sq ^ 2 + 1) * (s : ℝ)) ^ s) =
        (C_sub * (s : ℝ) / (blockM H i : ℝ) ^ 2) ^ s := by
      rw [pow_mul, ← mul_assoc, ← mul_pow, ← mul_pow]
      congr 1; dsimp only [C_sub]; ring
    have hrho_pos : 0 < stopRho H i := Real.exp_pos _
    calc (stopRho H i)⁻¹ * (C₀ / (blockM H i : ℝ)) ^ (2 * s) *
          indepExp E 0 S (fun assign => (blockP E B X l i (extAssign S assign)) ^ (2 * s))
        ≤ (stopRho H i)⁻¹ * ((C₀ / (blockM H i : ℝ)) ^ (2 * s) *
            (4 ^ s * ((4 * Real.exp 1 * σ_sq + C_sq ^ 2 + 1) * (s : ℝ)) ^ s)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_mom (by positivity)) (inv_pos.mpr hrho_pos).le
      _ = (stopRho H i)⁻¹ * (C_sub * (s : ℝ) / (blockM H i : ℝ) ^ 2) ^ s := by rw [hmul_le]
      _ ≤ (stopRho H i)⁻¹ * ((blockTheta H i) ^ (1 / 4 : ℝ)) ^ s :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_le s) (inv_pos.mpr hrho_pos).le
      _ = (stopRho H i)⁻¹ * stopRho H i := by rw [hrho_eq]
      _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
  -- 3. Length and coeffNorm ≤ X^(1/1000)
  have hxi3 : 3 ≤ blockX X i := blockX_ge_three hX16 hH240 (by omega)
  have hxi_pos : 0 < blockX X i := by linarith
  have hsizes := polyBlockPDS_sizes E B hB h2B hhasse hcp hX16 hH240 le_rfl (by norm_num) (by omega : 1 ≤ i) hil
  have hPlen : ((polyBlockP E B hB X l i).length : ℝ) ≤ (blockX X i) ^ 2 := hsizes.1
  have hPcn : (polyBlockP E B hB X l i).coeffNorm ≤ 4 * blockX X i := hsizes.2.1
  have hxi_pow : (blockX X i) ^ (4 * s) ≤ X ^ (1 / 20000 : ℝ) := by
    have hxi_eq : blockX X i = X ^ (blockTheta H i) := by
      unfold blockX; rw [if_neg (by omega : i ≠ 0)]
    rw [hxi_eq, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    push_cast; linarith
  have hQ_len : (Q.length : ℝ) ≤ X ^ (1 / 1000 : ℝ) := by
    dsimp only [Q]; unfold polyStopQ
    rw [charPolySmul_length]
    have h1 := charPolyPow_length hB (charPolySmul (C₀ / (blockM H i : ℝ)) (polyBlockP E B hB X l i)) (2 * s)
    rw [charPolySmul_length] at h1
    have hmax : ((max 1 (polyBlockP E B hB X l i).length : ℕ) : ℝ) ≤ (blockX X i) ^ 2 := by
      push_cast; exact max_le (by nlinarith) hPlen
    calc _ ≤ (((max 1 (polyBlockP E B hB X l i).length : ℕ) : ℝ)) ^ (2 * s) := by exact_mod_cast h1
      _ ≤ ((blockX X i) ^ 2) ^ (2 * s) := pow_le_pow_left₀ (Nat.cast_nonneg _) hmax _
      _ = (blockX X i) ^ (4 * s) := by rw [← pow_mul]; congr 1; omega
      _ ≤ X ^ (1 / 20000 : ℝ) := hxi_pow
      _ ≤ X ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hQ_cn : Q.coeffNorm ≤ X ^ (1 / 1000 : ℝ) := by
    dsimp only [Q]; unfold polyStopQ
    rw [charPolySmul_coeffNorm, abs_of_pos (inv_pos.mpr (show 0 < stopRho (logLog X) i from Real.exp_pos _))]
    have h4C0_le : 4 * C₀ ≤ blockX X i := by
      have hH_c : Real.log (1 + 4 * C₀) + 10 ≤ H :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hH_ge))
      have hx1_ge : Real.exp (2 * H) ≤ blockX X 1 := by
        have hH_big : 100000 ≤ H :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hH_ge))
        have hlogX_ge : H ^ 6 / 720 ≤ Real.log X := by
          have h6 := Real.pow_div_factorial_le_exp H hH_pos.le 6
          have hfac6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
          have hexpH : Real.exp H = Real.log X := Real.exp_log hlogX_pos
          rw [hfac6, hexpH] at h6; exact h6
        have hlog_x1 : 2 * H ≤ Real.log (blockX X 1) := by
          unfold blockX blockTheta
          rw [if_neg (by norm_num : (1 : ℕ) ≠ 0), Real.log_rpow hX_pos]
          simp only [Nat.sub_self, pow_zero, one_mul, zpow_neg]
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
          change 2 * H * H ^ 4 ≤ Real.log X
          have hH5_nn : 0 ≤ H ^ 5 := by positivity
          have h1 : 1440 * H ^ 5 ≤ H ^ 6 := by
            have : H ^ 6 = H * H ^ 5 := by ring
            rw [this]; nlinarith
          calc 2 * H * H ^ 4 = 2 * H ^ 5 := by ring
            _ ≤ H ^ 6 / 720 := by linarith
            _ ≤ Real.log X := hlogX_ge
        calc Real.exp (2 * H) ≤ Real.exp (Real.log (blockX X 1)) := Real.exp_le_exp.mpr hlog_x1
          _ = blockX X 1 := Real.exp_log (by linarith [blockX_ge_three hX16 hH240 le_rfl])
      calc 4 * C₀ ≤ 1 + 4 * C₀ := by linarith
        _ = Real.exp (Real.log (1 + 4 * C₀)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (2 * H) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ blockX X 1 := hx1_ge
        _ ≤ blockX X i := blockX_mono hX16 (by omega)
    have hC0m_le : |C₀ / (blockM H i : ℝ)| ≤ C₀ := by
      have hm1 : (1 : ℝ) ≤ (blockM H i : ℝ) := by have := blockM_ge_two hH_pos i; exact_mod_cast (by omega : 1 ≤ blockM H i)
      rw [abs_of_pos (by positivity)]; exact div_le_self (by linarith) hm1
    have hpow_cn : (charPolyPow hB (charPolySmul (C₀ / (blockM H i : ℝ)) (polyBlockP E B hB X l i)) (2 * s)).coeffNorm ≤
        X ^ (1 / 20000 : ℝ) := by
      refine (charPolyPow_coeffNorm hB _ _).trans ?_
      rw [charPolySmul_coeffNorm]
      have h1 : |C₀ / (blockM H i : ℝ)| * (polyBlockP E B hB X l i).coeffNorm ≤ (blockX X i) ^ 2 := by
        calc _ ≤ C₀ * (4 * blockX X i) :=
              mul_le_mul hC0m_le hPcn (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith)
          _ = (4 * C₀) * blockX X i := by ring
          _ ≤ blockX X i * blockX X i := mul_le_mul_of_nonneg_right h4C0_le hxi_pos.le
          _ = (blockX X i) ^ 2 := (sq _).symm
      calc _ ≤ ((blockX X i) ^ 2) ^ (2 * s) :=
            pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) h1 _
        _ = (blockX X i) ^ (4 * s) := by rw [← pow_mul]; congr 1; omega
        _ ≤ X ^ (1 / 20000 : ℝ) := hxi_pow
    -- Bound (stopRho H i)⁻¹ ≤ X^(1/2000) since log(1/ρ_i) ≤ H^5 ≤ (1/2000) log X
    have hrho_inv : (stopRho H i)⁻¹ ≤ X ^ (1 / 2000 : ℝ) := by
      unfold stopRho
      rw [← Real.exp_neg, Real.rpow_def_of_pos hX_pos]
      apply Real.exp_le_exp.mpr
      have hth_ge : H ^ (-4 : ℤ) ≤ blockTheta H i := by
        have h1 : blockTheta H 1 ≤ blockTheta H i := blockTheta_mono hH_pos (by omega)
        simpa [blockTheta] using h1
      have hinv_th : 1 / blockTheta H i ≤ H ^ 4 := by
        rw [div_le_iff₀ hthi_pos]
        have hmul := mul_le_mul_of_nonneg_right hth_ge (by positivity : 0 ≤ H ^ 4)
        have hcan : H ^ (-4 : ℤ) * H ^ 4 = 1 := by
          rw [zpow_neg, show (H : ℝ) ^ (4 : ℤ) = H ^ 4 by norm_cast, inv_mul_cancel₀ (by positivity)]
        linarith
      have hlog_inv : Real.log (1 / blockTheta H i) ≤ 4 * H := by
        have h1 := Real.log_le_log (by positivity) hinv_th
        rw [Real.log_pow] at h1
        have hlogH : Real.log H ≤ H := le_trans (Real.log_le_sub_one_of_pos hH_pos) (by linarith)
        push_cast at h1; linarith
      have hs_H4 : (s : ℝ) ≤ H ^ 4 := by
        calc (s : ℝ) ≤ (1 / 100000 : ℝ) / blockTheta H i := hs_le
          _ ≤ 1 / blockTheta H i := div_le_div_of_nonneg_right (by norm_num) hthi_pos.le
          _ ≤ H ^ 4 := hinv_th
      have hlogX_ge : H ^ 7 / 5040 ≤ Real.log X := by
        have h7 := Real.pow_div_factorial_le_exp H hH_pos.le 7
        have hfac7 : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
        have hexpH : Real.exp H = Real.log X := Real.exp_log hlogX_pos
        rw [hfac7, hexpH] at h7; exact h7
      have hH_big : 100000 ≤ H :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hH_ge))
      have hbound : -(-(1 / 4 : ℝ) * (s : ℝ) * Real.log (1 / blockTheta H i)) ≤ H ^ 5 := by
        have : (1 / 4 : ℝ) * (s : ℝ) * Real.log (1 / blockTheta H i) ≤ (1 / 4 : ℝ) * H ^ 4 * (4 * H) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs_H4 (by norm_num)) hlog_inv
            (Real.log_nonneg (by rw [one_le_div hthi_pos]; linarith)) (by positivity)
        linarith
      have hH5 : H ^ 5 ≤ (1 / 2000 : ℝ) * (H ^ 7 / 5040) := by
        have hH2 : (10080000 : ℝ) ≤ H ^ 2 := by nlinarith
        have hH5_nn : 0 ≤ H ^ 5 := by positivity
        have hmul : (10080000 : ℝ) * H ^ 5 ≤ H ^ 2 * H ^ 5 := mul_le_mul_of_nonneg_right hH2 hH5_nn
        have heq7 : H ^ 2 * H ^ 5 = H ^ 7 := by ring
        linarith
      linarith
    calc _ ≤ X ^ (1 / 2000 : ℝ) * X ^ (1 / 20000 : ℝ) :=
          mul_le_mul hrho_inv hpow_cn (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = X ^ ((1 / 2000 : ℝ) + 1 / 20000) := (Real.rpow_add hX_pos _ _).symm
      _ ≤ X ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  exact ⟨hsupp_ab, polyStopQ_nonneg E B hB X C₀ l i, hmean, hQ_len, hQ_cn⟩

/-! ## 3. Convergent geometric sum over stopping levels `j ∈ Icc 1 (J - 1)` -/

/-- For fixed `C_exp ≥ 0` and `δ ≤ δ_geom(C_exp)` sufficiently small,
`∑_{j=1}^{J-1} (J - j) * stopRho H (j + 1) * exp(C_exp / θ_j) ≤ 1`. -/
lemma harper_stopping_geom_sum {C_exp : ℝ} (hC : 0 ≤ C_exp) :
    ∃ δ_geom : ℝ, 0 < δ_geom ∧ δ_geom ≤ 1 / 1000000 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ_geom →
      ∀ H : ℝ, 240 ≤ H →
        let J := blockJ H δ
        ∑ j ∈ Finset.Icc 1 (J - 1),
          ((J - j : ℕ) : ℝ) * stopRho H (j + 1) * Real.exp (C_exp / blockTheta H j) ≤ 1 := by
  let M : ℝ := 1600000 * (C_exp + 4)
  let δ_geom : ℝ := min (1 / 1000000 : ℝ) (Real.exp (-M))
  have hδg_pos : 0 < δ_geom := lt_min (by norm_num) (Real.exp_pos _)
  refine ⟨δ_geom, hδg_pos, min_le_left _ _, ?_⟩
  intro δ hδ0 hδ_le H hH J
  rcases le_or_gt J 1 with hJ1 | hJ2
  · have hemp : Finset.Icc 1 (J - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; norm_num
  have hJ_pos : 1 ≤ J := by omega
  have hH_pos : 0 < H := by linarith
  have hlog_inv_δ : M ≤ Real.log (1 / δ) := by
    have h1 : δ ≤ Real.exp (-M) := le_trans hδ_le (min_le_right _ _)
    rw [one_div, Real.log_inv]
    have h2 := Real.log_le_log hδ0 h1
    rw [Real.log_exp] at h2; linarith
  have hterm : ∀ j ∈ Finset.Icc 1 (J - 1),
      ((J - j : ℕ) : ℝ) * stopRho H (j + 1) * Real.exp (C_exp / blockTheta H j) ≤
        (Real.exp (-1)) ^ (J - j) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_lt : j + 1 ≤ J := by have := (Finset.mem_Icc.mp hj).2; omega
    have hthj_pos : 0 < blockTheta H j := blockTheta_pos hH_pos j
    have hth1_eq : blockTheta H (j + 1) = 2 * blockTheta H j := by
      unfold blockTheta; rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ']; ring
    have hth1_le : blockTheta H (j + 1) ≤ δ :=
      le_trans (blockTheta_mono hH_pos hj_lt) (blockTheta_blockJ_le hH_pos hδ0 hJ_pos)
    have hth1_pos : 0 < blockTheta H (j + 1) := by linarith
    have hs_ge : (1 / 400000 : ℝ) / blockTheta H j ≤ (stopS H (j + 1) : ℝ) := by
      have h1 : (1 / 100000 : ℝ) / blockTheta H (j + 1) - 1 ≤ (stopS H (j + 1) : ℝ) := by
        unfold stopS
        have := Nat.lt_floor_add_one ((1 / 100000 : ℝ) / blockTheta H (j + 1)); linarith
      have h10 : 2 ≤ (1 / 100000 : ℝ) / blockTheta H (j + 1) := by
        rw [le_div_iff₀ hth1_pos]; have : δ ≤ 1 / 1000000 := le_trans hδ_le (min_le_left _ _); linarith
      have hhalf : (1 / 200000 : ℝ) / blockTheta H (j + 1) ≤ (1 / 100000 : ℝ) / blockTheta H (j + 1) - 1 := by
        have hdiv : (1 / 200000 : ℝ) / blockTheta H (j + 1) = (1 / 100000 : ℝ) / blockTheta H (j + 1) / 2 := by ring
        linarith
      have hle_s : (1 / 200000 : ℝ) / blockTheta H (j + 1) ≤ (stopS H (j + 1) : ℝ) := le_trans hhalf h1
      rw [hth1_eq] at hle_s
      have hsimp : (1 / 200000 : ℝ) / (2 * blockTheta H j) = (1 / 400000 : ℝ) / blockTheta H j := by ring
      linarith
    have hlog_ge : M ≤ Real.log (1 / blockTheta H (j + 1)) := by
      have h1 : 1 / δ ≤ 1 / blockTheta H (j + 1) := one_div_le_one_div_of_le hth1_pos hth1_le
      exact le_trans hlog_inv_δ (Real.log_le_log (by positivity) h1)
    have hrho_exp : stopRho H (j + 1) ≤ Real.exp (-((C_exp + 4) / blockTheta H j)) := by
      unfold stopRho
      apply Real.exp_le_exp.mpr
      have hmul : ((1 / 400000 : ℝ) / blockTheta H j) * M ≤
          (stopS H (j + 1) : ℝ) * Real.log (1 / blockTheta H (j + 1)) :=
        mul_le_mul hs_ge hlog_ge (by dsimp only [M]; positivity) (by positivity)
      have hsimp : (1 / 4 : ℝ) * (((1 / 400000 : ℝ) / blockTheta H j) * M) = (C_exp + 4) / blockTheta H j := by
        dsimp only [M]; ring
      linarith
    -- Bound (J - j) ≤ 1 / θ_j (since 2^(J - j) * θ_j = θ_J ≤ 1, so J - j ≤ 2^(J - j) ≤ 1 / θ_j!)
    have hJj_le : ((J - j : ℕ) : ℝ) ≤ 1 / blockTheta H j := by
      have hthJ : blockTheta H J = (2 : ℝ) ^ (J - j) * blockTheta H j := by
        unfold blockTheta; rw [show J - 1 = (J - j) + (j - 1) by omega, pow_add]; ring
      have hthJ_le1 : blockTheta H J ≤ 1 :=
        le_trans (blockTheta_blockJ_le hH_pos hδ0 hJ_pos) (le_trans hδ_le (le_trans (min_le_left _ _) (by norm_num)))
      have hnat : (J - j : ℕ) ≤ 2 ^ (J - j) := Nat.le_of_lt Nat.lt_two_pow_self
      have h2_le : ((J - j : ℕ) : ℝ) ≤ (2 : ℝ) ^ (J - j) := by exact_mod_cast hnat
      rw [le_div_iff₀ hthj_pos]
      calc ((J - j : ℕ) : ℝ) * blockTheta H j ≤ (2 : ℝ) ^ (J - j) * blockTheta H j :=
            mul_le_mul_of_nonneg_right h2_le hthj_pos.le
        _ = blockTheta H J := hthJ.symm
        _ ≤ 1 := hthJ_le1
    have hJj_exp : ((J - j : ℕ) : ℝ) ≤ Real.exp (1 / blockTheta H j) :=
      le_trans hJj_le (by linarith [Real.add_one_le_exp (1 / blockTheta H j)])
    calc ((J - j : ℕ) : ℝ) * stopRho H (j + 1) * Real.exp (C_exp / blockTheta H j)
        ≤ Real.exp (1 / blockTheta H j) * Real.exp (-((C_exp + 4) / blockTheta H j)) *
            Real.exp (C_exp / blockTheta H j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hJj_exp hrho_exp (Real.exp_pos _).le (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = Real.exp (-(3 / blockTheta H j)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-((J - j : ℕ) : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have h13 : 1 / blockTheta H j ≤ 3 / blockTheta H j :=
            div_le_div_of_nonneg_right (by norm_num) hthj_pos.le
          linarith
      _ = (Real.exp (-1)) ^ (J - j) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  -- Sum (exp (-1))^(J - j) for j ∈ Icc 1 (J - 1) (each exponent is ≥ 1, so sum ≤ e⁻¹/(1 - e⁻¹) ≤ 1!)
  have hinj : Set.InjOn (fun j : ℕ => J - j) (Finset.Icc 1 (J - 1) : Set ℕ) := by
    intro a ha b hb hab; dsimp only at hab
    have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).2; omega
  have himg : (Finset.Icc 1 (J - 1)).image (fun j => J - j) ⊆ Finset.Icc 1 J := by
    intro k hk; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have := (Finset.mem_Icc.mp hj).1; have := (Finset.mem_Icc.mp hj).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hgeom : ∑ k ∈ Finset.Icc 1 J, (Real.exp (-1)) ^ k ≤ 1 := by
    have hsplit : ∑ k ∈ Finset.Icc 1 J, (Real.exp (-1)) ^ k =
        Real.exp (-1) * ∑ k ∈ Finset.range J, (Real.exp (-1)) ^ k := by
      have hbi : Finset.Icc 1 J = (Finset.range J).image (· + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨m, hm, rfl⟩; omega
      rw [hbi, Finset.sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _; rw [pow_succ']
    rw [hsplit, geom_sum_eq (ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)))]
    have h1 : ((Real.exp (-1)) ^ J - 1) / (Real.exp (-1) - 1) =
        (1 - (Real.exp (-1)) ^ J) / (1 - Real.exp (-1)) := by rw [← neg_div_neg_eq]; ring_nf
    rw [h1]
    have he1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpos1 : 0 < 1 - Real.exp (-1) := by linarith
    calc Real.exp (-1) * ((1 - (Real.exp (-1)) ^ J) / (1 - Real.exp (-1)))
        ≤ Real.exp (-1) * (1 / (1 - Real.exp (-1))) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-1)).le J]) hpos1.le)
            (Real.exp_pos _).le
      _ ≤ (1 / 2) * (1 / (1 / 2)) := by
          apply mul_le_mul he1 (one_div_le_one_div_of_le (by norm_num) (by linarith)) (by positivity) (by norm_num)
      _ = 1 := by norm_num
  calc ∑ j ∈ Finset.Icc 1 (J - 1), ((J - j : ℕ) : ℝ) * stopRho H (j + 1) * Real.exp (C_exp / blockTheta H j)
      ≤ ∑ j ∈ Finset.Icc 1 (J - 1), (Real.exp (-1)) ^ (J - j) := Finset.sum_le_sum hterm
    _ = ∑ k ∈ (Finset.Icc 1 (J - 1)).image (fun j => J - j), (Real.exp (-1)) ^ k :=
        (Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)).symm
    _ ≤ ∑ k ∈ Finset.Icc 1 J, (Real.exp (-1)) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
    _ ≤ 1 := hgeom

/-! ## 4. Upper estimates in `\eqref{eq:localmom}` and `\eqref{eq:localtail}` -/

/-- Helper: first exceptional block partition for `¬ E_1(d)`. -/
lemma stopping_partition {J : ℕ} (hJ : 1 ≤ J) (bad : ℕ → Prop)
    (h1 : ¬ bad 1) :
    (∀ i ∈ Finset.Icc 1 J, ¬ bad i) ∨
    ∃ j ∈ Finset.Icc 1 (J - 1), (∀ i ∈ Finset.Icc 1 j, ¬ bad i) ∧ bad (j + 1) := by
  by_cases hall : ∀ i ∈ Finset.Icc 1 J, ¬ bad i
  · exact Or.inl hall
  · push Not at hall
    -- Take the least i ∈ Icc 1 J with bad i
    let S := (Finset.Icc 1 J).filter bad
    have hS_ne : S.Nonempty := by
      obtain ⟨i, hi, hbi⟩ := hall
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hbi⟩⟩
    let i₀ := S.min' hS_ne
    have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS_ne
    have hi₀_Icc : i₀ ∈ Finset.Icc 1 J := (Finset.mem_filter.mp hi₀_mem).1
    have hi₀_bad : bad i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_ne1 : i₀ ≠ 1 := fun h => h1 (h ▸ hi₀_bad)
    have hi₀_ge2 : 2 ≤ i₀ := by have := (Finset.mem_Icc.mp hi₀_Icc).1; omega
    right
    refine ⟨i₀ - 1, Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hi₀_Icc).2; omega⟩, ?_, ?_⟩
    · intro i hi hbi
      have hi_mem : i ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, by have := (Finset.mem_Icc.mp hi).2; have := (Finset.mem_Icc.mp hi₀_Icc).2; omega⟩, hbi⟩
      have hle : i₀ ≤ i := Finset.min'_le S i hi_mem
      have := (Finset.mem_Icc.mp hi).2; omega
    · rwa [Nat.sub_add_cancel (by omega : 1 ≤ i₀)]

set_option maxHeartbeats 1200000 in
/-- Upper bound in `\eqref{eq:localmom}` for `0 < u ≤ K` and `0 ≤ lam ≤ 1`. -/
theorem local_moment_upper (E : ShortEllipticCurve) (B : Finset ℕ)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    (primes : PrimeSumCitedInput E B)
    (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) (dom : ℤ → Prop) (Lval : ℤ → ℝ)
    (hL_nonneg : ∀ X : ℝ, 2 ≤ X → ∀ d ∈ coprimeProgFinset N₀ κ a X,
      Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 → 0 ≤ Lval d)
    (hprog_fund : ∀ X : ℝ, 2 ≤ X → ∀ d ∈ coprimeProgFinset N₀ κ a X,
      Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 → Int.IsFundamentalDiscr d ∧ dom d)
    (rs : RS15ProgressionInput E B N₀ κ a Φ Lval)
    (N : ℕ) (hN : 0 < N) (rh : EllipticRHExplicitInput E B N dom Lval)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ (C X₀ : ℝ), 0 < C ∧ 16 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        ∀ u lam : ℝ, 0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
          progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
            if 0 < Lval d then (Lval d) ^ u * Real.exp (-u * lam * D_sum E B d) else 0) ≤
          C * Real.exp (logLog X * Psi E lam u) := by
  let C₀ : ℝ := 2 * (K + 1) * Real.exp 2
  have hC0_ge1 : 1 ≤ C₀ := by
    have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num); nlinarith
  obtain ⟨C_E, hCE_pos, hrh_maj⟩ := prop_3_1_rh_majorant_proof E B N hN dom Lval rh
  obtain ⟨C_tr, hCtr_pos, htr⟩ := charPoly_transfer E B rs.h2B hhasse N₀ κ a Φ Lval rs 0
  obtain ⟨C_2K, X_lem32, hC2K_pos, hX32_16, hlem32⟩ :=
    lem_3_2_rough_moments_proof E B hhasse primes N₀ κ a Φ dom Lval hL_nonneg hprog_fund rs N hN rh
      (by linarith : 0 < 2 * K)
  obtain ⟨δ₄, cZ, CZ, hδ4_pos, hδ4_le14, hcZ_pos, hcZ_le, hlem4_1, _⟩ :=
    lem_4_1_parts_1_2 E B rs.h2B hhasse hcp primes hK
  obtain ⟨δ_sz, hδsz_pos, hδsz_le14, hsizes_all⟩ :=
    polyBlock_size_bounds E B rs.hB_prime rs.h2B hhasse hcp primes hK (by norm_num : (1 : ℝ) ≤ 3)
      (by norm_num : (1 : ℝ) ≤ 2) hC0_ge1
  obtain ⟨δ_stop, hδs_pos, hδs_le, hstop_all⟩ :=
    polyStopQ_permitted E B rs.hB_prime rs.h2B hhasse hcp primes hC0_ge1
  let C_exp : ℝ := C_E * K + (K ^ 2 + 1)
  obtain ⟨δ_geom, hδg_pos, hδg_le, hgeom_all⟩ := harper_stopping_geom_sum (show 0 ≤ C_exp by positivity)
  -- Choose fixed δ small enough for all bounds AND 40 * 12 * δ^(1/4) + 1/1000 ≤ 1/100
  let δ : ℝ := min (min (min δ₄ δ_sz) (min δ_stop δ_geom))
    (min ((6 : ℝ) ^ (-(4 / 3 : ℝ))) ((1 / 60000 : ℝ) ^ 4))
  have hδ_pos : 0 < δ := lt_min (lt_min (lt_min hδ4_pos hδsz_pos) (lt_min hδs_pos hδg_pos))
    (lt_min (by positivity) (by norm_num))
  have hδ_le_14 : δ ≤ 1 / 4 := le_trans (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))) hδ4_le14
  have hδ_exp : 8 * Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) ≤ 1 := by
    have h6 : 6 ≤ δ ^ (-(3 / 4 : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hδ_pos
        (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num : (-(3 / 4 : ℝ)) ≤ 0)
      rw [← Real.rpow_mul (by norm_num)] at h1
      have : (-(4 / 3 : ℝ)) * (-(3 / 4 : ℝ)) = 1 := by norm_num
      rw [this, Real.rpow_one] at h1; exact h1
    have h8 : (8 : ℝ) ≤ Real.exp 6 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact le_trans h8 (Real.exp_le_exp.mpr h6)
  have hδ_14 : 40 * (12 * δ ^ (1 / 4 : ℝ)) + 1 / 1000 ≤ 1 / 100 := by
    have h1 : δ ^ (1 / 4 : ℝ) ≤ 1 / 60000 := by
      have h := Real.rpow_le_rpow hδ_pos.le (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    linarith
  -- Instantiate X₀ thresholds at this fixed δ
  obtain ⟨X_b1, hXb1_16, hb1_prob⟩ := block1_exceptional_prob E B hhasse primes N₀ κ a Φ Lval hL_nonneg rs
    (by linarith : 0 < C₀) hδ_pos hδ_le_14
  obtain ⟨X_z, hXz_16, hZ_bds⟩ := hlem4_1 δ hδ_pos (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  obtain ⟨X_sz, hXsz_16, hsz_bds⟩ := hsizes_all δ hδ_pos (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  obtain ⟨X_st, hXst_16, hst_bds⟩ := hstop_all δ hδ_pos (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hCZ_pos : 0 < CZ := lt_of_lt_of_le hcZ_pos hcZ_le
  let H_req : ℝ := max 240 (max (δ ^ (-(1 / 4 : ℝ)) + 1) (C_2K + 2 * (K ^ 2 + 1) + Real.log (2 + C_tr) + 10))
  let X₀ : ℝ := max (max (max X_lem32 X_b1) (max X_z (max X_sz X_st))) (Real.exp (Real.exp H_req))
  have hX0_16 : 16 ≤ X₀ := le_trans hX32_16 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  let C_J : ℝ := Real.exp (2 * C_exp / δ)
  let C : ℝ := 1 + 2 * CZ * (1 + C_tr) * (C_J + 1)
  refine ⟨C, X₀, by positivity, hX0_16, ?_⟩
  intro X hX u lam hu0 huK hlam0 hlam1
  let H := logLog X
  let J := blockJ H δ
  have hX16 : 16 ≤ X := le_trans hX0_16 hX
  have hX_pos : 0 < X := by linarith
  have hX_32 : X_lem32 ≤ X := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hX
  have hX_b1 : X_b1 ≤ X := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hX
  have hX_z : X_z ≤ X := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hX
  have hX_sz : X_sz ≤ X := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hX
  have hX_st : X_st ≤ X := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hX
  have hH_ge : H_req ≤ H := by
    have h1 : Real.exp (Real.exp H_req) ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp H_req ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos _) h1
    simpa [H, logLog] using Real.log_le_log (Real.exp_pos _) h2
  have hH240 : 240 ≤ H := le_trans (le_max_left _ _) hH_ge
  have hH_pos : 0 < H := by linarith
  have hHδ : H ^ (-4 : ℤ) ≤ δ := by
    have h1 : δ ^ (-(1 / 4 : ℝ)) ≤ H := by
      have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hH_ge); linarith
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num : (-4 : ℝ) ≤ 0)
    rw [← Real.rpow_mul hδ_pos.le] at h2
    have : (-(1 / 4 : ℝ)) * (-4 : ℝ) = 1 := by norm_num
    rw [this, Real.rpow_one] at h2
    simpa [Real.rpow_intCast] using h2
  have hJ1 : 1 ≤ J := by dsimp only [J, blockJ]; rw [if_pos hHδ]; omega
  have hL_nn := hL_nonneg X (by linarith)
  have hM0_pos : 0 < rs.c0 * X := mul_pos rs.hc0 hX_pos
  have hPsi_abs := abs_Psi_le E hK hu0 huK hlam0 hlam1
  -- Helper: progAvg 0 (W^{[j]} * Y) ≤ 1 + C_tr for any permitted Y after j (length, coeffNorm ≤ X^(1/1000))
  have hWY_avg : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ Y : CharPoly B,
      Y.supportedAbove (blockX X j) → Y.indepMean E 0 ≤ 1 →
      (Y.length : ℝ) ≤ X ^ (1 / 1000 : ℝ) → Y.coeffNorm ≤ X ^ (1 / 1000 : ℝ) →
      progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
        prefixWNorm E B X u lam 0 j j (chiQuad d) * Y.eval (chiQuad d)) ≤ 1 + C_tr := by
    intro j hj1 hjJ Y hY_ab hY_mean hY_len hY_cn
    let Ppre : CharPoly B := charPolyIccProd rs.hB_prime 1 j (fun h => polyBlockWNorm E B rs.hB_prime X u lam 0 j h)
    let Ptot : CharPoly B := charPolyMul rs.hB_prime Ppre Y
    have hPpre_eval : ∀ χ, Ppre.eval χ = prefixWNorm E B X u lam 0 j j χ := fun χ => by
      dsimp only [Ppre]; rw [charPolyIccProd_eval]; unfold prefixWNorm
      apply Finset.prod_congr rfl; intro h _; exact polyBlockWNorm_eval _ _ _ _ _ _ _ _ _ _
    have hsum_bm : 40 * ∑ h ∈ Finset.Icc 1 j, blockTheta H h * (blockM H h : ℝ) + 1 / 1000 ≤ 1 / 100 := by
      have hsub : Finset.Icc 1 j ⊆ Finset.Icc 1 J := fun h hh =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, le_trans (Finset.mem_Icc.mp hh).2 hjJ⟩
      have hs1 : ∑ h ∈ Finset.Icc 1 j, blockTheta H h * (blockM H h : ℝ) ≤
          ∑ h ∈ Finset.Icc 1 J, blockTheta H h * (blockM H h : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => mul_nonneg (blockTheta_pos hH_pos h).le (Nat.cast_nonneg _)
      have hs2 := sum_blockTheta_mul_blockM_le hH_pos hδ_pos (by linarith) hHδ
      linarith
    have hPpre_len : (Ppre.length : ℝ) ≤ X ^ (40 * ∑ h ∈ Finset.Icc 1 j, blockTheta H h * (blockM H h : ℝ)) := by
      have h1 := charPolyIccProd_length rs.hB_prime 1 j
        (fun h => polyBlockWNorm E B rs.hB_prime X u lam 0 j h)
        (fun h => X ^ (40 * blockTheta H h * (blockM H h : ℝ)))
        (fun h hh => by
          have hb := (hsz_bds X hX_sz u lam hu0 huK hlam0 hlam1 0 j h (Finset.mem_Icc.mp hh).1
            (Finset.mem_Icc.mp hh).2 hjJ).1.1
          simpa only [mul_assoc, mul_comm (blockTheta H h)] using hb)
      calc _ ≤ ∏ h ∈ Finset.Icc 1 j, X ^ (40 * blockTheta H h * (blockM H h : ℝ)) := h1
        _ = X ^ (∑ h ∈ Finset.Icc 1 j, 40 * blockTheta H h * (blockM H h : ℝ)) :=
            (Real.rpow_sum_of_pos hX_pos _ _).symm
        _ = X ^ (40 * ∑ h ∈ Finset.Icc 1 j, blockTheta H h * (blockM H h : ℝ)) := by
            congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _; ring
    have hPpre_cn : Ppre.coeffNorm ≤ X ^ (40 * ∑ h ∈ Finset.Icc 1 j, blockTheta H h * (blockM H h : ℝ)) := by
      have h1 := charPolyIccProd_coeffNorm rs.hB_prime 1 j
        (fun h => polyBlockWNorm E B rs.hB_prime X u lam 0 j h)
        (fun h => X ^ (40 * blockTheta H h * (blockM H h : ℝ)))
        (fun h hh => by
          have hb := (hsz_bds X hX_sz u lam hu0 huK hlam0 hlam1 0 j h (Finset.mem_Icc.mp hh).1
            (Finset.mem_Icc.mp hh).2 hjJ).1.2
          simpa only [mul_assoc, mul_comm (blockTheta H h)] using hb)
      calc _ ≤ ∏ h ∈ Finset.Icc 1 j, X ^ (40 * blockTheta H h * (blockM H h : ℝ)) := h1
        _ = X ^ (∑ h ∈ Finset.Icc 1 j, 40 * blockTheta H h * (blockM H h : ℝ)) :=
            (Real.rpow_sum_of_pos hX_pos _ _).symm
        _ = X ^ (40 * ∑ h ∈ Finset.Icc 1 j, blockTheta H h * (blockM H h : ℝ)) := by
            congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _; ring
    have hPtot_len : (Ptot.length : ℝ) ≤ X ^ (1 / 100 : ℝ) := by
      calc (Ptot.length : ℝ) ≤ (Ppre.length : ℝ) * (Y.length : ℝ) := by exact_mod_cast charPolyMul_length rs.hB_prime _ _
        _ ≤ X ^ (40 * ∑ h ∈ Finset.Icc 1 j, blockTheta H h * (blockM H h : ℝ)) * X ^ (1 / 1000 : ℝ) :=
            mul_le_mul hPpre_len hY_len (Nat.cast_nonneg _) (by positivity)
        _ = X ^ (40 * ∑ h ∈ Finset.Icc 1 j, blockTheta H h * (blockM H h : ℝ) + 1 / 1000) := (Real.rpow_add hX_pos _ _).symm
        _ ≤ X ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hsum_bm
    have hPtot_cn : Ptot.coeffNorm ≤ X ^ (1 / 100 : ℝ) := by
      calc Ptot.coeffNorm ≤ Ppre.coeffNorm * Y.coeffNorm := charPolyMul_coeffNorm rs.hB_prime _ _
        _ ≤ X ^ (40 * ∑ h ∈ Finset.Icc 1 j, blockTheta H h * (blockM H h : ℝ)) * X ^ (1 / 1000 : ℝ) :=
            mul_le_mul hPpre_cn hY_cn (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = X ^ (40 * ∑ h ∈ Finset.Icc 1 j, blockTheta H h * (blockM H h : ℝ) + 1 / 1000) := (Real.rpow_add hX_pos _ _).symm
        _ ≤ X ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hsum_bm
    have hPpre_mean : Ppre.indepMean E 0 = 1 := by
      dsimp only [Ppre]
      rw [charPolyIccProd_indepMean E 0 rs.hB_prime rs.h2B hhasse hX16 hH240 1 j le_rfl _
        (fun h _ => polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)]
      apply Finset.prod_eq_one; intro h _
      exact polyBlockWNorm_indepMean E B rs.hB_prime rs.h2B hhasse X u lam 0 j h
    have hPtot_mean : Ptot.indepMean E 0 ≤ 1 := by
      have hSn_le : ∀ p ∈ (Finset.Icc 1 j).biUnion (primeBlock B X),
          p.Prime ∧ p ∉ B ∧ (p : ℝ) ≤ blockX X j := fun p hp => by
        obtain ⟨k, hk, hpk⟩ := Finset.mem_biUnion.mp hp
        exact ⟨(primeBlock_mem_props hpk).1, (primeBlock_mem_props hpk).2,
          le_trans (primeBlock_range_bounds hX16 hH240 hpk).1 (blockX_mono hX16 (Finset.mem_Icc.mp hk).2)⟩
      rw [charPolyMul_indepMean_of_cut E 0 rs.hB_prime rs.h2B hhasse
        (charPolyIccProd_supportedIn rs.hB_prime 1 j _ (primeBlock B X) fun h _ =>
          polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _) hSn_le hY_ab, hPpre_mean, one_mul]
      exact hY_mean
    have htr_P := htr X (by linarith) Ptot hPtot_len
    simp only [↓reduceIte] at htr_P
    have hev : (fun d => prefixWNorm E B X u lam 0 j j (chiQuad d) * Y.eval (chiQuad d)) =
        (fun d => Ptot.eval (chiQuad d)) := by
      funext d; dsimp only [Ptot]; rw [charPolyMul_eval, hPpre_eval]
    rw [hev]
    have h1 := (abs_le.mp htr_P).2
    have hpow_le : Ptot.coeffNorm * X ^ (-(1 / 11 : ℝ)) ≤ 1 := by
      calc Ptot.coeffNorm * X ^ (-(1 / 11 : ℝ))
          ≤ X ^ (1 / 100 : ℝ) * X ^ (-(1 / 11 : ℝ)) := mul_le_mul_of_nonneg_right hPtot_cn (by positivity)
        _ = X ^ ((1 / 100 : ℝ) + -(1 / 11 : ℝ)) := (Real.rpow_add hX_pos _ _).symm
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    nlinarith
  -- Now split the integrand into E_1 (exceptional block 1) + ¬ E_1 (partitioned by stopping level j)
  let bad : ℤ → ℕ → Prop := fun d i =>
    ∃ l ∈ Finset.Icc i J, (blockM H i : ℝ) / C₀ < |blockP E B X l i (chiQuad d)|
  let f : ℤ → ℝ := fun d => if 0 < Lval d then (Lval d) ^ u * Real.exp (-u * lam * D_sum E B d) else 0
  have hf_nn : ∀ d, 0 ≤ f d := fun d => by dsimp only [f]; split_ifs <;> positivity
  -- Bound 1: E_1 contribution ≤ exp(H * Psi E lam u) via Cauchy-Schwarz + Lem32
  have hE1_bd : progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => if bad d 1 then f d else 0) ≤
      Real.exp (H * Psi E lam u) := by
    have hcs := progAvg_zero_cauchy_schwarz N₀ κ a Φ (X := X) hM0_pos Lval
      (fun d => if bad d 1 then (1 : ℝ) else 0) f
    have hprod_eq : (fun d => (if bad d 1 then (1 : ℝ) else 0) * f d) =
        (fun d => if bad d 1 then f d else 0) := by funext d; split_ifs <;> ring
    have hsq1_eq : (fun d => (if bad d 1 then (1 : ℝ) else 0) ^ 2) =
        (fun d => if bad d 1 then (1 : ℝ) else 0) := by funext d; split_ifs <;> norm_num
    rw [hprod_eq, hsq1_eq] at hcs
    have hprob : progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => if bad d 1 then (1 : ℝ) else 0) ≤
        Real.exp (-(2 * H ^ 2)) := by convert hb1_prob X hX_b1
    have hf2_pt : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
        (f d) ^ 2 ≤ (charPolyOne rs.hB_prime).eval (chiQuad d) + (Lval d) ^ (2 * K) := by
      intro d hd hΦ
      rw [charPolyOne_eval]
      dsimp only [f]
      split_ifs with hLpos
      · have hDnn : 0 ≤ D_sum E B d := by
          unfold D_sum; apply Finset.sum_nonneg; intro p hp
          have hpr := (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).1
          have hpB := (Finset.mem_sdiff.mp hp).2
          rcases hcp p hpr hpB with h | h | h <;> rw [h] <;> exact Real.log_nonneg (by norm_num)
        have hexp1 : Real.exp (-u * lam * D_sum E B d) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have : 0 ≤ u * lam * D_sum E B d := (by positivity); linarith)
        have h1 : (Lval d) ^ u * Real.exp (-u * lam * D_sum E B d) ≤ (Lval d) ^ u :=
          mul_le_of_le_one_right (by positivity) hexp1
        have hsq : ((Lval d) ^ u * Real.exp (-u * lam * D_sum E B d)) ^ 2 ≤ (Lval d) ^ (2 * u) := by
          calc _ ≤ ((Lval d) ^ u) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
            _ = (Lval d) ^ (2 * u) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
        rcases le_or_gt (Lval d) 1 with hle1 | hgt1
        · have : (Lval d) ^ (2 * u) ≤ 1 := Real.rpow_le_one hLpos.le hle1 (by linarith)
          linarith [Real.rpow_nonneg hLpos.le (2 * K)]
        · have : (Lval d) ^ (2 * u) ≤ (Lval d) ^ (2 * K) :=
            Real.rpow_le_rpow_of_exponent_le hgt1.le (by linarith)
          linarith
      · rw [zero_pow (by norm_num)]; have := hL_nn d hd hΦ; positivity
    have h1_avg : progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => (charPolyOne rs.hB_prime).eval (chiQuad d)) ≤
        1 + C_tr := by
      have htr1 := htr X (by linarith) (charPolyOne rs.hB_prime)
        (by rw [charPolyOne_length]; exact_mod_cast Real.one_le_rpow (by linarith) (by norm_num))
      simp only [↓reduceIte, charPolyOne_coeffNorm, mul_one] at htr1
      have hind1 : (charPolyOne rs.hB_prime).indepMean E 0 = 1 := by
        simp [CharPoly.indepMean, charPolyOne, indepMonomialExp]
      rw [hind1] at htr1
      have hpow : X ^ (-(1 / 11 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      linarith [(abs_le.mp htr1).2, mul_le_of_le_one_right hCtr_pos.le hpow]
    have hf2_avg : progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => (f d) ^ 2) ≤
        (1 + C_tr) + Real.exp (C_2K * H) := by
      have hm := progAvg_mono N₀ κ a Φ hM0_pos Lval 0 hL_nn hf2_pt
      rw [progAvg_add] at hm
      linarith [hlem32 X hX_32]
    have hprod_le : (progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => if bad d 1 then f d else 0)) ^ 2 ≤
        (Real.exp (H * Psi E lam u)) ^ 2 := by
      have hH_big : C_2K + 2 * (K ^ 2 + 1) + Real.log (2 + C_tr) + 10 ≤ H :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hH_ge)
      have h2_le : (1 + C_tr) + Real.exp (C_2K * H) ≤ Real.exp ((C_2K + Real.log (2 + C_tr) + 1) * H) := by
        have h1 : 1 + C_tr ≤ Real.exp (Real.log (2 + C_tr)) := by
          calc 1 + C_tr ≤ 2 + C_tr := by linarith
            _ = Real.exp (Real.log (2 + C_tr)) := (Real.exp_log (by positivity)).symm
        have h2 : 2 * Real.exp (C_2K * H + Real.log (2 + C_tr)) ≤
            Real.exp ((C_2K + Real.log (2 + C_tr) + 1) * H) := by
          have h2e : (2 : ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp H]
          calc 2 * Real.exp (C_2K * H + Real.log (2 + C_tr))
              ≤ Real.exp H * Real.exp (C_2K * H + Real.log (2 + C_tr)) :=
                mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
            _ = Real.exp (H + (C_2K * H + Real.log (2 + C_tr))) := (Real.exp_add _ _).symm
            _ ≤ Real.exp ((C_2K + Real.log (2 + C_tr) + 1) * H) := by
                apply Real.exp_le_exp.mpr
                have : Real.log (2 + C_tr) * 1 ≤ Real.log (2 + C_tr) * H :=
                  mul_le_mul_of_nonneg_left (by linarith) (Real.log_nonneg (by linarith))
                linarith
        have h3 : Real.exp (Real.log (2 + C_tr)) ≤ Real.exp (C_2K * H + Real.log (2 + C_tr)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have h4 : Real.exp (C_2K * H) ≤ Real.exp (C_2K * H + Real.log (2 + C_tr)) :=
          Real.exp_le_exp.mpr (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 + C_tr by linarith)])
        linarith
      have hsq_rhs : (Real.exp (H * Psi E lam u)) ^ 2 = Real.exp (2 * H * Psi E lam u) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hsq_rhs]
      calc _ ≤ Real.exp (-(2 * H ^ 2)) * Real.exp ((C_2K + Real.log (2 + C_tr) + 1) * H) :=
            le_trans hcs (mul_le_mul hprob (le_trans hf2_avg h2_le)
              (progAvg_mono N₀ κ a Φ hM0_pos Lval 0 hL_nn (f := fun _ => 0) (fun _ _ _ => sq_nonneg _) |> fun h => by
                simpa [progAvg] using h) (Real.exp_pos _).le)
        _ = Real.exp (-(2 * H ^ 2) + (C_2K + Real.log (2 + C_tr) + 1) * H) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (2 * H * Psi E lam u) := by
            apply Real.exp_le_exp.mpr
            have hPsi_lo : -(K ^ 2 + 1) ≤ Psi E lam u := (abs_le.mp hPsi_abs).1
            nlinarith
    have hnn : 0 ≤ progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => if bad d 1 then f d else 0) := by
      have := progAvg_mono N₀ κ a Φ hM0_pos Lval 0 hL_nn (f := fun _ => 0)
        (g := fun d => if bad d 1 then f d else 0) (fun d _ _ => by split_ifs; exact hf_nn d; exact le_rfl)
      simpa [progAvg] using this
    nlinarith [Real.exp_pos (H * Psi E lam u)]
  -- Bound 2: ¬ E_1 contribution via stopping_partition!
  have hnotE1_pt : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
      (if ¬ bad d 1 then f d else 0) ≤
      2 * CZ * Real.exp (H * Psi E lam u) * (C_J * prefixWNorm E B X u lam 0 J J (chiQuad d)) +
      ∑ j ∈ Finset.Icc 1 (J - 1), ∑ l ∈ Finset.Icc (j + 1) J,
        (2 * CZ * Real.exp (H * Psi E lam u) * stopRho H (j + 1) * Real.exp (C_exp / blockTheta H j)) *
          (prefixWNorm E B X u lam 0 j j (chiQuad d) * (polyStopQ E B rs.hB_prime X C₀ l (j + 1)).eval (chiQuad d)) := by
    intro d hd hΦ
    have hW_nn : ∀ j : ℕ, 0 ≤ prefixWNorm E B X u lam 0 j j (chiQuad d) := fun j =>
      Finset.prod_nonneg fun i _ =>
        div_nonneg (blockW_pos E B X u lam 0 j i _).le (blockZ_pos E B rs.h2B hhasse X u lam 0 j i).le
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 (J - 1), ∑ l ∈ Finset.Icc (j + 1) J,
        (2 * CZ * Real.exp (H * Psi E lam u) * stopRho H (j + 1) * Real.exp (C_exp / blockTheta H j)) *
          (prefixWNorm E B X u lam 0 j j (chiQuad d) * (polyStopQ E B rs.hB_prime X C₀ l (j + 1)).eval (chiQuad d)) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
        mul_nonneg (by unfold stopRho; positivity)
          (mul_nonneg (hW_nn j) (polyStopQ_nonneg E B rs.hB_prime X C₀ l (j + 1) _ (chiQuad_values d)))
    have hJ_nn : 0 ≤ 2 * CZ * Real.exp (H * Psi E lam u) * (C_J * prefixWNorm E B X u lam 0 J J (chiQuad d)) :=
      mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (hW_nn J))
    by_cases hnot1 : ¬ bad d 1
    · rw [if_pos hnot1]
      dsimp only [f]
      split_ifs with hLpos
      · obtain ⟨hfund, hdom⟩ := hprog_fund X (by linarith) d hd hΦ
        have hd0 : d ≠ 0 := by
          have hpos := (Finset.mem_filter.mp hd).2.1
          intro h; rw [h, mul_zero] at hpos; exact lt_irrefl 0 hpos
        have hd_le : (|d| : ℝ) ≤ 3 * X := by
          have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
          exact le_trans (by exact_mod_cast abs_le.mpr hIcc) (Int.floor_le (3 * X))
        -- Helper: for any j ∈ Icc 1 J where all h ∈ Icc 1 j satisfy ¬ bad d h:
        -- (Lval d)^u * exp(-u lam D(d)) ≤ 2 CZ exp(H Ψ_λ(u)) exp(C_exp / θ_j) W^{[j]}
        have hlevel : ∀ j : ℕ, 1 ≤ j → j ≤ J → (∀ h ∈ Finset.Icc 1 j, ¬ bad d h) →
            (Lval d) ^ u * Real.exp (-u * lam * D_sum E B d) ≤
              2 * CZ * Real.exp (H * Psi E lam u) * Real.exp (C_exp / blockTheta H j) *
                prefixWNorm E B X u lam 0 j j (chiQuad d) := by
          intro j hj1 hjJ hgood_j
          have hthj_le : blockTheta H j ≤ δ :=
            le_trans (blockTheta_mono hH_pos hjJ) (blockTheta_blockJ_le hH_pos hδ_pos hJ1)
          have hthj_pos : 0 < blockTheta H j := blockTheta_pos hH_pos j
          have hcut := cut_upper E B hcp hCE_pos hX16 hH240 hlam0 hj1 (by linarith) hd0 hd_le hLpos
            (fun x hx1 hx2 => hrh_maj X (by linarith) d hfund hdom hd_le hLpos x hx1 hx2)
          have hgoodP : ∀ h ∈ Finset.Icc 1 j, |blockP E B X j h (chiQuad d)| ≤ (blockM H h : ℝ) / C₀ := by
            intro h hh
            have hnb := hgood_j h hh
            dsimp only [bad] at hnb; push Not at hnb
            exact hnb j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).2, hjJ⟩)
          have htay := exp_u_prefixS_le_prefixWNorm E B rs.h2B hhasse hcp hH240 hK le_rfl hu0 huK hlam0
            hδ_pos hδ_le_14 hδ_exp hjJ (chiQuad d) (chiQuad_values d) hgoodP
          have hZup := ((hZ_bds X hX_z u lam hu0 huK hlam0 hlam1 0).1 j j hj1 le_rfl hjJ).2
          -- Compare H_j * Psi with H * Psi: H_j - H = log θ_j ≤ 0, so (H_j - H) Psi ≤ (K^2+1) log(1/θ_j) ≤ (K^2+1)/θ_j!
          have hHJ_psi : blockH X j * Psi E lam u ≤ H * Psi E lam u + (K ^ 2 + 1) / blockTheta H j := by
            have heq := blockH_eq hX16 hj1
            change blockH X j = H + Real.log (blockTheta H j) at heq
            have hlog_neg : Real.log (blockTheta H j) ≤ 0 := Real.log_nonpos hthj_pos.le (by linarith)
            have hlog_inv : -Real.log (blockTheta H j) ≤ 1 / blockTheta H j := by
              rw [← Real.log_inv, ← one_div]
              exact le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
            have hPsi_lo : -(K ^ 2 + 1) ≤ Psi E lam u := (abs_le.mp hPsi_abs).1
            have hmul : Real.log (blockTheta H j) * Psi E lam u ≤ (K ^ 2 + 1) * (-Real.log (blockTheta H j)) := by
              nlinarith
            have hmul2 : (K ^ 2 + 1) * (-Real.log (blockTheta H j)) ≤ (K ^ 2 + 1) / blockTheta H j := by
              have := mul_le_mul_of_nonneg_left hlog_inv (by positivity : 0 ≤ K ^ 2 + 1)
              rwa [mul_one_div] at this
            rw [heq, add_mul]; linarith
          rw [Real.rpow_def_of_pos hLpos, ← Real.exp_add]
          have hexp_eq : Real.log (Lval d) * u + -u * lam * D_sum E B d =
              u * (Real.log (Lval d) - lam * D_sum E B d) := by ring
          rw [hexp_eq]
          calc Real.exp (u * (Real.log (Lval d) - lam * D_sum E B d))
              ≤ Real.exp (u * prefixS E B X lam j j (chiQuad d) + C_E * K / blockTheta H j) := by
                apply Real.exp_le_exp.mpr
                have h1 := mul_le_mul_of_nonneg_left hcut hu0
                have h2 : u * (C_E / blockTheta H j) ≤ C_E * K / blockTheta H j := by
                  have hmul := mul_le_mul_of_nonneg_right huK (div_nonneg hCE_pos.le hthj_pos.le)
                  have heq : K * (C_E / blockTheta H j) = C_E * K / blockTheta H j := by ring
                  linarith
                linarith
            _ = Real.exp (C_E * K / blockTheta H j) * Real.exp (u * prefixS E B X lam j j (chiQuad d)) := by
                rw [Real.exp_add, mul_comm]
            _ ≤ Real.exp (C_E * K / blockTheta H j) *
                  (2 * (CZ * Real.exp (blockH X j * Psi E lam u)) * prefixWNorm E B X u lam 0 j j (chiQuad d)) := by
                apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
                exact le_trans htay (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZup (by norm_num)) (hW_nn j))
            _ ≤ Real.exp (C_E * K / blockTheta H j) *
                  (2 * (CZ * Real.exp (H * Psi E lam u + (K ^ 2 + 1) / blockTheta H j)) *
                    prefixWNorm E B X u lam 0 j j (chiQuad d)) := by
                apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
                apply mul_le_mul_of_nonneg_right _ (hW_nn j)
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hHJ_psi) hCZ_pos.le
            _ = 2 * CZ * Real.exp (H * Psi E lam u) * Real.exp (C_exp / blockTheta H j) *
                  prefixWNorm E B X u lam 0 j j (chiQuad d) := by
                rw [Real.exp_add]
                have hce : Real.exp (C_E * K / blockTheta H j) * Real.exp ((K ^ 2 + 1) / blockTheta H j) =
                    Real.exp (C_exp / blockTheta H j) := by
                  rw [← Real.exp_add]; congr 1; dsimp only [C_exp]; ring
                rw [← hce]; ring
        rcases stopping_partition hJ1 (bad d) hnot1 with hall | ⟨j₀, hj₀, hgood₀, hbad₀⟩
        · have hJ_bd := hlevel J hJ1 le_rfl hall
          have hthJ_gt := blockTheta_J_gt_half_delta hH_pos hδ_pos hHδ
          have hCJ_ge : Real.exp (C_exp / blockTheta H J) ≤ C_J := by
            dsimp only [C_J]; apply Real.exp_le_exp.mpr
            have h1 : 1 / blockTheta H J ≤ 2 / δ := by rw [div_le_div_iff₀ (blockTheta_pos hH_pos J) hδ_pos]; linarith
            have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C_exp by positivity)
            linarith [show C_exp * (1 / blockTheta H J) = C_exp / blockTheta H J by ring,
              show C_exp * (2 / δ) = 2 * C_exp / δ by ring]
          have h1 : 2 * CZ * Real.exp (H * Psi E lam u) * Real.exp (C_exp / blockTheta H J) *
              prefixWNorm E B X u lam 0 J J (chiQuad d) ≤
              2 * CZ * Real.exp (H * Psi E lam u) * (C_J * prefixWNorm E B X u lam 0 J J (chiQuad d)) := by
            have hm := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hCJ_ge (show 0 ≤ 2 * CZ * Real.exp (H * Psi E lam u) by positivity)) (hW_nn J)
            have heq : 2 * CZ * Real.exp (H * Psi E lam u) * C_J * prefixWNorm E B X u lam 0 J J (chiQuad d) =
                2 * CZ * Real.exp (H * Psi E lam u) * (C_J * prefixWNorm E B X u lam 0 J J (chiQuad d)) := by ring
            linarith
          linarith
        · obtain ⟨l₀, hl₀, hbad_l₀⟩ := hbad₀
          have hj₀_1 : 1 ≤ j₀ := (Finset.mem_Icc.mp hj₀).1
          have hj₀_J : j₀ ≤ J := by have := (Finset.mem_Icc.mp hj₀).2; omega
          have hlev := hlevel j₀ hj₀_1 hj₀_J hgood₀
          have hQ_ge := polyStopQ_ge_inv_rho_of_bad E B rs.hB_prime (by linarith) hH_pos l₀ (j₀ + 1)
            (chiQuad d) hbad_l₀
          have hrho_Q : 1 ≤ stopRho H (j₀ + 1) * (polyStopQ E B rs.hB_prime X C₀ l₀ (j₀ + 1)).eval (chiQuad d) := by
            have hrho_pos : 0 < stopRho H (j₀ + 1) := Real.exp_pos _
            have := mul_le_mul_of_nonneg_left hQ_ge hrho_pos.le
            rwa [mul_inv_cancel₀ hrho_pos.ne'] at this
          have hsingle_l :
              (2 * CZ * Real.exp (H * Psi E lam u) * stopRho H (j₀ + 1) * Real.exp (C_exp / blockTheta H j₀)) *
                (prefixWNorm E B X u lam 0 j₀ j₀ (chiQuad d) * (polyStopQ E B rs.hB_prime X C₀ l₀ (j₀ + 1)).eval (chiQuad d)) ≤
              ∑ l ∈ Finset.Icc (j₀ + 1) J,
                (2 * CZ * Real.exp (H * Psi E lam u) * stopRho H (j₀ + 1) * Real.exp (C_exp / blockTheta H j₀)) *
                  (prefixWNorm E B X u lam 0 j₀ j₀ (chiQuad d) * (polyStopQ E B rs.hB_prime X C₀ l (j₀ + 1)).eval (chiQuad d)) :=
            Finset.single_le_sum (fun l _ => mul_nonneg (by unfold stopRho; positivity)
              (mul_nonneg (hW_nn j₀) (polyStopQ_nonneg E B rs.hB_prime X C₀ l (j₀ + 1) _ (chiQuad_values d)))) hl₀
          have hsingle_j :
              (∑ l ∈ Finset.Icc (j₀ + 1) J,
                (2 * CZ * Real.exp (H * Psi E lam u) * stopRho H (j₀ + 1) * Real.exp (C_exp / blockTheta H j₀)) *
                  (prefixWNorm E B X u lam 0 j₀ j₀ (chiQuad d) * (polyStopQ E B rs.hB_prime X C₀ l (j₀ + 1)).eval (chiQuad d))) ≤
              ∑ j ∈ Finset.Icc 1 (J - 1), ∑ l ∈ Finset.Icc (j + 1) J,
                (2 * CZ * Real.exp (H * Psi E lam u) * stopRho H (j + 1) * Real.exp (C_exp / blockTheta H j)) *
                  (prefixWNorm E B X u lam 0 j j (chiQuad d) * (polyStopQ E B rs.hB_prime X C₀ l (j + 1)).eval (chiQuad d)) :=
            Finset.single_le_sum
              (f := fun j => ∑ l ∈ Finset.Icc (j + 1) J,
                (2 * CZ * Real.exp (H * Psi E lam u) * stopRho H (j + 1) * Real.exp (C_exp / blockTheta H j)) *
                  (prefixWNorm E B X u lam 0 j j (chiQuad d) * (polyStopQ E B rs.hB_prime X C₀ l (j + 1)).eval (chiQuad d)))
              (fun j _ => Finset.sum_nonneg fun l _ =>
                mul_nonneg (by unfold stopRho; positivity)
                  (mul_nonneg (hW_nn j) (polyStopQ_nonneg E B rs.hB_prime X C₀ l (j + 1) _ (chiQuad_values d)))) hj₀
          have hmul1 :
              2 * CZ * Real.exp (H * Psi E lam u) * Real.exp (C_exp / blockTheta H j₀) *
                prefixWNorm E B X u lam 0 j₀ j₀ (chiQuad d) ≤
              (2 * CZ * Real.exp (H * Psi E lam u) * stopRho H (j₀ + 1) * Real.exp (C_exp / blockTheta H j₀)) *
                (prefixWNorm E B X u lam 0 j₀ j₀ (chiQuad d) *
                  (polyStopQ E B rs.hB_prime X C₀ l₀ (j₀ + 1)).eval (chiQuad d)) := by
            have := mul_le_mul_of_nonneg_left hrho_Q
              (mul_nonneg (show 0 ≤ 2 * CZ * Real.exp (H * Psi E lam u) * Real.exp (C_exp / blockTheta H j₀) by positivity) (hW_nn j₀))
            linarith
          linarith
      · linarith
    · rw [if_neg hnot1]; linarith
  -- Integrate hnotE1_pt and apply hWY_avg + harper_stopping_geom_sum!
  have hnotE1_bd : progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => if ¬ bad d 1 then f d else 0) ≤
      2 * CZ * (1 + C_tr) * (C_J + 1) * Real.exp (H * Psi E lam u) := by
    have hm := progAvg_mono N₀ κ a Φ hM0_pos Lval 0 hL_nn hnotE1_pt
    rw [progAvg_add, progAvg_const_mul, progAvg_const_mul, progAvg_sum] at hm
    have h1_le_X1000 : (1 : ℝ) ≤ X ^ (1 / 1000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hJ_term : progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => prefixWNorm E B X u lam 0 J J (chiQuad d)) ≤
        1 + C_tr := by
      have h := hWY_avg J hJ1 le_rfl (charPolyOne rs.hB_prime) (charPolyOne_supportedAbove rs.hB_prime _)
        (by simp [CharPoly.indepMean, charPolyOne, indepMonomialExp])
        (by rw [charPolyOne_length]; exact_mod_cast h1_le_X1000)
        (by rw [charPolyOne_coeffNorm]; exact h1_le_X1000)
      simpa only [charPolyOne_eval, mul_one] using h
    have hsum_term :
        ∑ j ∈ Finset.Icc 1 (J - 1), progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
          ∑ l ∈ Finset.Icc (j + 1) J,
            (2 * CZ * Real.exp (H * Psi E lam u) * stopRho H (j + 1) * Real.exp (C_exp / blockTheta H j)) *
              (prefixWNorm E B X u lam 0 j j (chiQuad d) * (polyStopQ E B rs.hB_prime X C₀ l (j + 1)).eval (chiQuad d))) ≤
        2 * CZ * (1 + C_tr) * Real.exp (H * Psi E lam u) := by
      calc _ = ∑ j ∈ Finset.Icc 1 (J - 1), ∑ l ∈ Finset.Icc (j + 1) J,
              (2 * CZ * Real.exp (H * Psi E lam u) * stopRho H (j + 1) * Real.exp (C_exp / blockTheta H j)) *
                progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
                  prefixWNorm E B X u lam 0 j j (chiQuad d) * (polyStopQ E B rs.hB_prime X C₀ l (j + 1)).eval (chiQuad d)) := by
            apply Finset.sum_congr rfl; intro j _
            rw [progAvg_sum]
            apply Finset.sum_congr rfl; intro l _
            exact progAvg_const_mul _ _ _ _ _ _ _ _ _ _
        _ ≤ ∑ j ∈ Finset.Icc 1 (J - 1), ∑ _l ∈ Finset.Icc (j + 1) J,
              (2 * CZ * Real.exp (H * Psi E lam u) * stopRho H (j + 1) * Real.exp (C_exp / blockTheta H j)) *
                (1 + C_tr) := by
            apply Finset.sum_le_sum; intro j hj
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hjJ : j ≤ J := by have := (Finset.mem_Icc.mp hj).2; omega
            apply Finset.sum_le_sum; intro l hl
            obtain ⟨hQ_ab, _, hQ_mean, hQ_len, hQ_cn⟩ := hst_bds X hX_st (j + 1) l (by omega)
              (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2
            rw [Nat.add_sub_cancel] at hQ_ab
            exact mul_le_mul_of_nonneg_left (hWY_avg j hj1 hjJ _ hQ_ab hQ_mean hQ_len hQ_cn)
              (by unfold stopRho; positivity)
        _ = 2 * CZ * (1 + C_tr) * Real.exp (H * Psi E lam u) *
              ∑ j ∈ Finset.Icc 1 (J - 1), ((J - j : ℕ) : ℝ) * stopRho H (j + 1) * Real.exp (C_exp / blockTheta H j) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j hj
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
            have hsub : J + 1 - (j + 1) = J - j := by omega
            rw [hsub]; ring
        _ ≤ 2 * CZ * (1 + C_tr) * Real.exp (H * Psi E lam u) * 1 :=
            mul_le_mul_of_nonneg_left
              (hgeom_all δ hδ_pos (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))) H hH240)
              (by positivity)
        _ = 2 * CZ * (1 + C_tr) * Real.exp (H * Psi E lam u) := mul_one _
    have hJ_mul : 2 * CZ * Real.exp (H * Psi E lam u) *
        (C_J * progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => prefixWNorm E B X u lam 0 J J (chiQuad d))) ≤
        2 * CZ * (1 + C_tr) * C_J * Real.exp (H * Psi E lam u) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ_term (show 0 ≤ C_J by positivity))
        (by positivity : 0 ≤ 2 * CZ * Real.exp (H * Psi E lam u))
      linarith
    linarith
  -- Combine E_1 + ¬ E_1
  have hsplit_f : f = fun d => (if bad d 1 then f d else 0) + (if ¬ bad d 1 then f d else 0) := by
    funext d; by_cases h : bad d 1 <;> simp [h]
  calc progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 f
      = progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => if bad d 1 then f d else 0) +
        progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => if ¬ bad d 1 then f d else 0) := by
          conv_lhs => rw [hsplit_f]
          exact progAvg_add _ _ _ _ _ _ _ _ _ _
    _ ≤ Real.exp (H * Psi E lam u) + 2 * CZ * (1 + C_tr) * (C_J + 1) * Real.exp (H * Psi E lam u) :=
        add_le_add hE1_bd hnotE1_bd
    _ = C * Real.exp (H * Psi E lam u) := by dsimp only [C]; ring

/-- Clean elementary bound `1 / (√H * (1 - exp(-2 u))) ≤ ((1 + 2 K) * (1 + 1 / c₀)) / (1 + u √H)`
valid for ALL `c₀ > 0`, `K ≥ 1`, `H ≥ 1`, `c₀ / √H ≤ u ≤ K`. -/
lemma inv_sqrtH_one_sub_exp_le' {H u c₀ K : ℝ} (hH : 1 ≤ H) (hc0 : 0 < c₀) (hK : 1 ≤ K)
    (hu_lo : c₀ / Real.sqrt H ≤ u) (huK : u ≤ K) :
    1 / (Real.sqrt H * (1 - Real.exp (-(2 * u)))) ≤
      ((1 + 2 * K) * (1 + 1 / c₀)) / (1 + u * Real.sqrt H) := by
  have hsqH : 0 < Real.sqrt H := Real.sqrt_pos.mpr (by linarith)
  have hu_pos : 0 < u := lt_of_lt_of_le (div_pos hc0 hsqH) hu_lo
  have h1m : 2 * u / (1 + 2 * u) ≤ 1 - Real.exp (-(2 * u)) := by
    have he : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
    have hinv : Real.exp (-(2 * u)) ≤ 1 / (1 + 2 * u) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) he
    have hsub : 1 - 1 / (1 + 2 * u) = 2 * u / (1 + 2 * u) := by
      field_simp [(show 1 + 2 * u ≠ 0 by linarith)]; ring
    linarith
  have hpos1 : 0 < 1 - Real.exp (-(2 * u)) := lt_of_lt_of_le (by positivity) h1m
  rw [div_le_div_iff₀ (mul_pos hsqH hpos1) (by positivity)]
  have h1 : ((1 + 2 * K) * (1 + 1 / c₀)) * (Real.sqrt H * (2 * u / (1 + 2 * u))) ≤
      ((1 + 2 * K) * (1 + 1 / c₀)) * (Real.sqrt H * (1 - Real.exp (-(2 * u)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1m hsqH.le) (by positivity)
  have h2 : 1 + u * Real.sqrt H ≤ ((1 + 2 * K) * (1 + 1 / c₀)) * (Real.sqrt H * (2 * u / (1 + 2 * u))) := by
    have hden_pos : 0 < 1 + 2 * u := by linarith
    have hrew : ((1 + 2 * K) * (1 + 1 / c₀)) * (Real.sqrt H * (2 * u / (1 + 2 * u))) =
        ((1 + 2 * K) * (1 + 1 / c₀) * (2 * (u * Real.sqrt H))) / (1 + 2 * u) := by ring
    rw [hrew, le_div_iff₀ hden_pos]
    have hc0_u : c₀ ≤ u * Real.sqrt H := by
      have := (div_le_iff₀ hsqH).mp hu_lo; linarith
    have h1_le : 1 ≤ (1 / c₀) * (u * Real.sqrt H) := by
      rw [one_div_mul_eq_div, one_le_div hc0]; exact hc0_u
    have hsum : 1 + u * Real.sqrt H ≤ (1 + 1 / c₀) * (u * Real.sqrt H) := by linarith
    have hmul : (1 + u * Real.sqrt H) * (1 + 2 * u) ≤ (1 + 2 * K) * ((1 + 1 / c₀) * (u * Real.sqrt H)) := by
      have := mul_le_mul hsum (show 1 + 2 * u ≤ 1 + 2 * K by linarith) (by linarith) (by positivity)
      linarith
    have : 0 ≤ (1 + 2 * K) * (1 + 1 / c₀) * (u * Real.sqrt H) := by positivity
    linarith
  linarith

set_option maxHeartbeats 1200000 in
/-- Upper bound in `\eqref{eq:localtail}` uniformly for `c₀ / √H ≤ u ≤ K` and `|q| ≤ Q_bd`. -/
theorem local_tail_upper (E : ShortEllipticCurve) (B : Finset ℕ)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    (primes : PrimeSumCitedInput E B)
    (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) (dom : ℤ → Prop) (Lval : ℤ → ℝ)
    (hL_nonneg : ∀ X : ℝ, 2 ≤ X → ∀ d ∈ coprimeProgFinset N₀ κ a X,
      Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 → 0 ≤ Lval d)
    (hprog_fund : ∀ X : ℝ, 2 ≤ X → ∀ d ∈ coprimeProgFinset N₀ κ a X,
      Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 → Int.IsFundamentalDiscr d ∧ dom d)
    (rs : RS15ProgressionInput E B N₀ κ a Φ Lval)
    (N : ℕ) (hN : 0 < N) (rh : EllipticRHExplicitInput E B N dom Lval)
    {K c₀ Q_bd : ℝ} (hK : 1 ≤ K) (hc0 : 0 < c₀) (hQ : 0 ≤ Q_bd) :
    ∃ (C X₀ : ℝ), 0 < C ∧ 16 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        let H := logLog X
        ∀ u lam q : ℝ, c₀ / Real.sqrt H ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 → |q| ≤ Q_bd →
          let y := H * PsiDeriv E lam u + q
          progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
            if 0 < Lval d ∧ y ≤ Real.log (Lval d) - lam * D_sum E B d then (1 : ℝ) else 0) ≤
          C * (Real.exp (H * Psi E lam u - u * y) / (1 + u * Real.sqrt H)) := by
  obtain ⟨C_unit, C₀, C₃, δ₅, hCu_pos, hC0_ge, hC3_ge1, hδ5_pos, hlem5_1, _⟩ :=
    lem_5_1_localized_transfer_proof E B hhasse hcp primes N₀ κ a Φ Lval hL_nonneg rs hK
  have hC0_ge1 : 1 ≤ C₀ := by
    have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num); nlinarith
  obtain ⟨C_E, hCE_pos, hrh_maj⟩ := prop_3_1_rh_majorant_proof E B N hN dom Lval rh
  obtain ⟨δ₄, cZ, CZ, hδ4_pos, hδ4_le14, hcZ_pos, hcZ_le, hlem4_1, _⟩ :=
    lem_4_1_parts_1_2 E B rs.h2B hhasse hcp primes hK
  obtain ⟨δ_stop, hδs_pos, hδs_le, hstop_all⟩ :=
    polyStopQ_permitted E B rs.hB_prime rs.h2B hhasse hcp primes hC0_ge1
  let C_exp : ℝ := C_E * K + (K ^ 2 + 1)
  obtain ⟨δ_geom, hδg_pos, hδg_le, hgeom_all⟩ := harper_stopping_geom_sum (show 0 ≤ C_exp by positivity)
  let δ : ℝ := min (min (min δ₅ δ₄) (min δ_stop δ_geom)) ((6 : ℝ) ^ (-(4 / 3 : ℝ)))
  have hδ_pos : 0 < δ := lt_min (lt_min (lt_min hδ5_pos hδ4_pos) (lt_min hδs_pos hδg_pos)) (by positivity)
  have hδ_le_14 : δ ≤ 1 / 4 := le_trans (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))) hδ4_le14
  have hδ_exp : 8 * Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) ≤ 1 := by
    have h6 : 6 ≤ δ ^ (-(3 / 4 : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hδ_pos (min_le_right _ _) (by norm_num : (-(3 / 4 : ℝ)) ≤ 0)
      rw [← Real.rpow_mul (by norm_num)] at h1
      have : (-(4 / 3 : ℝ)) * (-(3 / 4 : ℝ)) = 1 := by norm_num
      rw [this, Real.rpow_one] at h1; exact h1
    have h8 : (8 : ℝ) ≤ Real.exp 6 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact le_trans h8 (Real.exp_le_exp.mpr h6)
  obtain ⟨X_b1, hXb1_16, hb1_prob⟩ := block1_exceptional_prob E B hhasse primes N₀ κ a Φ Lval hL_nonneg rs
    (lt_of_lt_of_le (by positivity) hC0_ge) hδ_pos hδ_le_14
  obtain ⟨X_u, hXu_16, hunit⟩ := hlem5_1 δ hδ_pos (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
  obtain ⟨X_z, hXz_16, hZ_bds⟩ := hlem4_1 δ hδ_pos (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
  obtain ⟨X_st, hXst_16, hst_bds⟩ := hstop_all δ hδ_pos (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hCZ_pos : 0 < CZ := lt_of_lt_of_le hcZ_pos hcZ_le
  let H_req : ℝ := max 240 (max (δ ^ (-(1 / 4 : ℝ)) + 1) (2 * (K ^ 2 + 1) + K * (K + 4) + K * Q_bd + Real.log (1 + K) + 10))
  let X₀ : ℝ := max (max (max X_b1 X_u) (max X_z X_st)) (Real.exp (Real.exp H_req))
  have hX0_16 : 16 ≤ X₀ := le_trans hXb1_16 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  let C_J : ℝ := Real.exp (2 * C_exp / δ)
  let C_geo : ℝ := (1 + 2 * K) * (1 + 1 / c₀)
  let C : ℝ := 1 + 2 * CZ * C_unit * C_geo * (C_J + 1)
  refine ⟨C, X₀, by positivity, hX0_16, ?_⟩
  intro X hX H u lam q hu_lo huK hlam0 hlam1 hq y
  let J := blockJ H δ
  have hX16 : 16 ≤ X := le_trans hX0_16 hX
  have hX_pos : 0 < X := by linarith
  have hX_b1 : X_b1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hX
  have hX_u : X_u ≤ X := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hX
  have hX_z : X_z ≤ X := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hX
  have hX_st : X_st ≤ X := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hX
  have hH_ge : H_req ≤ H := by
    have h1 : Real.exp (Real.exp H_req) ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp H_req ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos _) h1
    simpa [H, logLog] using Real.log_le_log (Real.exp_pos _) h2
  have hH240 : 240 ≤ H := le_trans (le_max_left _ _) hH_ge
  have hH_pos : 0 < H := by linarith
  have hsqH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
  have hu_pos : 0 < u := lt_of_lt_of_le (div_pos hc0 hsqH_pos) hu_lo
  have hHδ : H ^ (-4 : ℤ) ≤ δ := by
    have h1 : δ ^ (-(1 / 4 : ℝ)) ≤ H := by
      have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hH_ge); linarith
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num : (-4 : ℝ) ≤ 0)
    rw [← Real.rpow_mul hδ_pos.le] at h2
    have : (-(1 / 4 : ℝ)) * (-4 : ℝ) = 1 := by norm_num
    rw [this, Real.rpow_one] at h2
    simpa [Real.rpow_intCast] using h2
  have hJ1 : 1 ≤ J := by dsimp only [J, blockJ]; rw [if_pos hHδ]; omega
  have hL_nn := hL_nonneg X (by linarith)
  have hM0_pos : 0 < rs.c0 * X := mul_pos rs.hc0 hX_pos
  have hPsi_abs := abs_Psi_le E hK hu_pos.le huK hlam0 hlam1
  have hPd_abs := abs_PsiDeriv_le E hK hu_pos.le huK hlam0 hlam1
  -- Choose a single Nat M_cnt large enough for all d ∈ coprimeProgFinset and j ∈ Icc 1 J
  let M_cnt : ℕ := ((Finset.Icc 1 J).sup fun j =>
    (coprimeProgFinset N₀ κ a X).sup fun d =>
      ⌊max 0 (prefixS E B X lam j j (chiQuad d) - (y - C_E / blockTheta H j)) / 2⌋₊) + 1
  -- Helper: unit-interval geometric-sum bound for any level j ∈ Icc 1 J and permitted Y after j
  have htail_level : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ Y : CharPoly B,
      Y.supportedAbove (blockX X j) → Y.nonnegOnAssign → Y.indepMean E 0 ≤ 1 →
      (Y.length : ℝ) ≤ X ^ (1 / 1000 : ℝ) → Y.coeffNorm ≤ X ^ (1 / 1000 : ℝ) →
      progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
        let yj := y - C_E / blockTheta H j
        if yj ≤ prefixS E B X lam j j (chiQuad d) then
          Real.exp (-u * prefixS E B X lam j j (chiQuad d)) *
            prefixWNorm E B X u lam 0 j j (chiQuad d) * Y.eval (chiQuad d)
        else 0) ≤
      C_unit * C_geo * Real.exp (-u * (y - C_E / blockTheta H j)) / (1 + u * Real.sqrt H) := by
    intro j hj1 hjJ Y hY_ab hY_nn hY_mean hY_len hY_cn
    let yj : ℝ := y - C_E / blockTheta H j
    -- Pointwise cover [yj, ∞) on coprimeProgFinset by unit intervals centered at yj + 2 m + 1 (m < M_cnt)
    have hpt_cov : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
        (if yj ≤ prefixS E B X lam j j (chiQuad d) then
          Real.exp (-u * prefixS E B X lam j j (chiQuad d)) *
            prefixWNorm E B X u lam 0 j j (chiQuad d) * Y.eval (chiQuad d)
        else 0) ≤
        ∑ m ∈ Finset.range M_cnt,
          Real.exp (-u * (yj + 2 * (m : ℝ))) *
            (if |prefixS E B X lam j j (chiQuad d) - (yj + 2 * (m : ℝ) + 1)| ≤ 1 then
              prefixWNorm E B X u lam 0 j j (chiQuad d) * Y.eval (chiQuad d)
            else 0) := by
      intro d hd _
      have hWY_nn : 0 ≤ prefixWNorm E B X u lam 0 j j (chiQuad d) * Y.eval (chiQuad d) :=
        mul_nonneg (Finset.prod_nonneg fun i _ =>
          div_nonneg (blockW_pos E B X u lam 0 j i _).le (blockZ_pos E B rs.h2B hhasse X u lam 0 j i).le)
          (hY_nn _ (chiQuad_values d))
      split_ifs with hge
      · let m0 : ℕ := ⌊(prefixS E B X lam j j (chiQuad d) - yj) / 2⌋₊
        have hm0_mem : m0 ∈ Finset.range M_cnt := by
          rw [Finset.mem_range]
          have h1 : m0 ≤ (coprimeProgFinset N₀ κ a X).sup fun d' =>
              ⌊max 0 (prefixS E B X lam j j (chiQuad d') - yj) / 2⌋₊ := by
            have heq : max 0 (prefixS E B X lam j j (chiQuad d) - yj) = prefixS E B X lam j j (chiQuad d) - yj :=
              max_eq_right (by linarith)
            have := Finset.le_sup (f := fun d' => ⌊max 0 (prefixS E B X lam j j (chiQuad d') - yj) / 2⌋₊) hd
            dsimp only [m0]; rwa [heq] at this
          have h2 : ((coprimeProgFinset N₀ κ a X).sup fun d' =>
              ⌊max 0 (prefixS E B X lam j j (chiQuad d') - yj) / 2⌋₊) ≤
              (Finset.Icc 1 J).sup fun j' => (coprimeProgFinset N₀ κ a X).sup fun d' =>
                ⌊max 0 (prefixS E B X lam j' j' (chiQuad d') - (y - C_E / blockTheta H j')) / 2⌋₊ :=
            Finset.le_sup (f := fun j' => (coprimeProgFinset N₀ κ a X).sup fun d' =>
              ⌊max 0 (prefixS E B X lam j' j' (chiQuad d') - (y - C_E / blockTheta H j')) / 2⌋₊)
              (Finset.mem_Icc.mpr ⟨hj1, hjJ⟩)
          dsimp only [M_cnt]; omega
        have hfl1 : (m0 : ℝ) ≤ (prefixS E B X lam j j (chiQuad d) - yj) / 2 := Nat.floor_le (by linarith)
        have hfl2 : (prefixS E B X lam j j (chiQuad d) - yj) / 2 < (m0 : ℝ) + 1 := Nat.lt_floor_add_one _
        have hin : |prefixS E B X lam j j (chiQuad d) - (yj + 2 * (m0 : ℝ) + 1)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        have hexp_le : Real.exp (-u * prefixS E B X lam j j (chiQuad d)) ≤
            Real.exp (-u * (yj + 2 * (m0 : ℝ))) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hsingle := Finset.single_le_sum
          (f := fun m : ℕ => Real.exp (-u * (yj + 2 * (m : ℝ))) *
            (if |prefixS E B X lam j j (chiQuad d) - (yj + 2 * (m : ℝ) + 1)| ≤ 1 then
              prefixWNorm E B X u lam 0 j j (chiQuad d) * Y.eval (chiQuad d)
            else 0))
          (fun m _ => mul_nonneg (Real.exp_pos _).le (by split_ifs; exact hWY_nn; exact le_rfl)) hm0_mem
        rw [if_pos hin] at hsingle
        have hmul := mul_le_mul_of_nonneg_right hexp_le hWY_nn
        linarith
      · exact Finset.sum_nonneg fun m _ =>
          mul_nonneg (Real.exp_pos _).le (by split_ifs; exact hWY_nn; exact le_rfl)
    have hX_bn : X ^ (1 / 1000 : ℝ) ≤ X ^ ((1 / 1000 : ℝ) +
        C₃ * ∑ i ∈ Finset.Ioc j J, blockTheta H i * (blockM H i : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      have : 0 ≤ C₃ * ∑ i ∈ Finset.Ioc j J, blockTheta H i * (blockM H i : ℝ) :=
        mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => mul_nonneg (blockTheta_pos hH_pos i).le (Nat.cast_nonneg _))
      linarith
    have hhm := progAvg_mono N₀ κ a Φ hM0_pos Lval 0 hL_nn hpt_cov
    rw [progAvg_sum] at hhm
    have hgeom_m : ∑ m ∈ Finset.range M_cnt, (Real.exp (-(2 * u))) ^ m ≤ 1 / (1 - Real.exp (-(2 * u))) := by
      have hlt1 : Real.exp (-(2 * u)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      rw [geom_sum_eq hlt1.ne]
      have h1 : ((Real.exp (-(2 * u))) ^ M_cnt - 1) / (Real.exp (-(2 * u)) - 1) =
          (1 - (Real.exp (-(2 * u))) ^ M_cnt) / (1 - Real.exp (-(2 * u))) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-(2 * u))).le M_cnt]) (by linarith)
    calc _ ≤ ∑ m ∈ Finset.range M_cnt,
            Real.exp (-u * (yj + 2 * (m : ℝ))) * (C_unit / Real.sqrt H) := by
          refine le_trans hhm (Finset.sum_le_sum fun m _ => ?_)
          rw [progAvg_const_mul]
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have hu := hunit X hX_u u lam hu_pos.le huK hlam0 hlam1 0 j j hj1 le_rfl hjJ Y hY_ab hY_nn
            hY_mean (le_trans hY_len hX_bn) (le_trans hY_cn hX_bn) (yj + 2 * (m : ℝ) + 1)
          simpa only [↓reduceIte] using hu
      _ = C_unit * Real.exp (-u * yj) * (1 / Real.sqrt H) *
            ∑ m ∈ Finset.range M_cnt, (Real.exp (-(2 * u))) ^ m := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m _
          rw [← Real.exp_nat_mul]
          have heq : Real.exp (-u * (yj + 2 * (m : ℝ))) = Real.exp (-u * yj) * Real.exp ((m : ℝ) * -(2 * u)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [heq]; ring
      _ ≤ C_unit * Real.exp (-u * yj) * (1 / (Real.sqrt H * (1 - Real.exp (-(2 * u))))) := by
          have := mul_le_mul_of_nonneg_left hgeom_m (by positivity : 0 ≤ C_unit * Real.exp (-u * yj) * (1 / Real.sqrt H))
          have hsimp : C_unit * Real.exp (-u * yj) * (1 / Real.sqrt H) * (1 / (1 - Real.exp (-(2 * u)))) =
              C_unit * Real.exp (-u * yj) * (1 / (Real.sqrt H * (1 - Real.exp (-(2 * u))))) := by field_simp
          linarith
      _ ≤ C_unit * Real.exp (-u * yj) * (C_geo / (1 + u * Real.sqrt H)) :=
          mul_le_mul_of_nonneg_left (inv_sqrtH_one_sub_exp_le' (by linarith) hc0 hK hu_lo huK) (by positivity)
      _ = C_unit * C_geo * Real.exp (-u * yj) / (1 + u * Real.sqrt H) := by ring
  -- Bound 1: E_1 contribution ≤ exp(H Ψ - u y) / (1 + u √H)
  let bad : ℤ → ℕ → Prop := fun d i =>
    ∃ l ∈ Finset.Icc i J, (blockM H i : ℝ) / C₀ < |blockP E B X l i (chiQuad d)|
  let ind : ℤ → ℝ := fun d => if 0 < Lval d ∧ y ≤ Real.log (Lval d) - lam * D_sum E B d then (1 : ℝ) else 0
  have hE1_bd : progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => if bad d 1 then ind d else 0) ≤
      Real.exp (H * Psi E lam u - u * y) / (1 + u * Real.sqrt H) := by
    have hm : progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => if bad d 1 then ind d else 0) ≤
        Real.exp (-(2 * H ^ 2)) :=
      le_trans (progAvg_mono N₀ κ a Φ hM0_pos Lval 0 hL_nn
        (g := fun d => if bad d 1 then (1 : ℝ) else 0) (fun d _ _ => by
          dsimp only [ind]
          by_cases h1 : bad d 1
          · rw [if_pos h1, if_pos h1]; split_ifs <;> norm_num
          · rw [if_neg h1, if_neg h1])) (by convert hb1_prob X hX_b1)
    have hH_big : 2 * (K ^ 2 + 1) + K * (K + 4) + K * Q_bd + Real.log (1 + K) + 10 ≤ H :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hH_ge)
    have hden_le : 1 + u * Real.sqrt H ≤ Real.exp (Real.log (1 + K) + H) := by
      have h1 : 1 + u * Real.sqrt H ≤ (1 + K) * H := by
        have hsq : Real.sqrt H ≤ H := by
          have := Real.sqrt_le_sqrt (show H ≤ H ^ 2 by nlinarith); rwa [Real.sqrt_sq hH_pos.le] at this
        nlinarith
      have h2 : H ≤ Real.exp H := by linarith [Real.add_one_le_exp H]
      rw [Real.exp_add, Real.exp_log (by linarith)]
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by linarith))
    have h_uy : u * y ≤ (K * (K + 4) + K * Q_bd) * H := by
      have hy_le : |y| ≤ (K + 4) * H + Q_bd := by
        dsimp only [y]
        have h1 := abs_add_le (H * PsiDeriv E lam u) q
        rw [abs_mul, abs_of_pos hH_pos] at h1
        have h2 := mul_le_mul_of_nonneg_left hPd_abs hH_pos.le
        linarith
      have h1 : u * y ≤ K * |y| := le_trans (le_abs_self _) (by rw [abs_mul, abs_of_pos hu_pos]; exact mul_le_mul_of_nonneg_right huK (abs_nonneg _))
      have h2 : K * Q_bd ≤ K * Q_bd * H := by
        have hKQ_nn : 0 ≤ K * Q_bd := mul_nonneg (by linarith) hQ
        nlinarith
      nlinarith
    have hPsi_lo : -(K ^ 2 + 1) ≤ Psi E lam u := (abs_le.mp hPsi_abs).1
    refine le_trans hm ?_
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-(2 * H ^ 2)) * (1 + u * Real.sqrt H)
        ≤ Real.exp (-(2 * H ^ 2)) * Real.exp (Real.log (1 + K) + H) :=
          mul_le_mul_of_nonneg_left hden_le (Real.exp_pos _).le
      _ = Real.exp (-(2 * H ^ 2) + Real.log (1 + K) + H) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (H * Psi E lam u - u * y) := by
          apply Real.exp_le_exp.mpr
          have hPsiH : -(K ^ 2 + 1) * H ≤ H * Psi E lam u := by nlinarith
          have hH2 : (2 * (K ^ 2 + 1) + K * (K + 4) + K * Q_bd + Real.log (1 + K) + 10) * H ≤ H ^ 2 := by nlinarith
          have hlogK_le : Real.log (1 + K) ≤ Real.log (1 + K) * H := by
            have : 0 ≤ Real.log (1 + K) := Real.log_nonneg (by linarith)
            nlinarith
          nlinarith
  -- Bound 2: ¬ E_1 contribution via stopping_partition + htail_level!
  have hnotE1_pt : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
      (if ¬ bad d 1 then ind d else 0) ≤
      2 * CZ * Real.exp (H * Psi E lam u + (K ^ 2 + 1) / blockTheta H J) *
        (if y - C_E / blockTheta H J ≤ prefixS E B X lam J J (chiQuad d) then
          Real.exp (-u * prefixS E B X lam J J (chiQuad d)) *
            prefixWNorm E B X u lam 0 J J (chiQuad d) * (charPolyOne rs.hB_prime).eval (chiQuad d)
        else 0) +
      ∑ j ∈ Finset.Icc 1 (J - 1), ∑ l ∈ Finset.Icc (j + 1) J,
        (2 * CZ * Real.exp (H * Psi E lam u + (K ^ 2 + 1) / blockTheta H j) * stopRho H (j + 1)) *
          (if y - C_E / blockTheta H j ≤ prefixS E B X lam j j (chiQuad d) then
            Real.exp (-u * prefixS E B X lam j j (chiQuad d)) *
              prefixWNorm E B X u lam 0 j j (chiQuad d) *
                (polyStopQ E B rs.hB_prime X C₀ l (j + 1)).eval (chiQuad d)
          else 0) := by
    intro d hd hΦ
    have hW_nn : ∀ j : ℕ, 0 ≤ prefixWNorm E B X u lam 0 j j (chiQuad d) := fun j =>
      Finset.prod_nonneg fun i _ =>
        div_nonneg (blockW_pos E B X u lam 0 j i _).le (blockZ_pos E B rs.h2B hhasse X u lam 0 j i).le
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 (J - 1), ∑ l ∈ Finset.Icc (j + 1) J,
        (2 * CZ * Real.exp (H * Psi E lam u + (K ^ 2 + 1) / blockTheta H j) * stopRho H (j + 1)) *
          (if y - C_E / blockTheta H j ≤ prefixS E B X lam j j (chiQuad d) then
            Real.exp (-u * prefixS E B X lam j j (chiQuad d)) *
              prefixWNorm E B X u lam 0 j j (chiQuad d) *
                (polyStopQ E B rs.hB_prime X C₀ l (j + 1)).eval (chiQuad d)
          else 0) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
        mul_nonneg (by unfold stopRho; positivity) (by
          split_ifs
          · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hW_nn j))
              (polyStopQ_nonneg E B rs.hB_prime X C₀ l (j + 1) _ (chiQuad_values d))
          · exact le_rfl)
    have hJ_nn : 0 ≤ 2 * CZ * Real.exp (H * Psi E lam u + (K ^ 2 + 1) / blockTheta H J) *
        (if y - C_E / blockTheta H J ≤ prefixS E B X lam J J (chiQuad d) then
          Real.exp (-u * prefixS E B X lam J J (chiQuad d)) *
            prefixWNorm E B X u lam 0 J J (chiQuad d) * (charPolyOne rs.hB_prime).eval (chiQuad d)
        else 0) := by
      apply mul_nonneg (by positivity)
      split_ifs
      · rw [charPolyOne_eval, mul_one]; exact mul_nonneg (Real.exp_pos _).le (hW_nn J)
      · exact le_rfl
    by_cases hnot1 : ¬ bad d 1
    · rw [if_pos hnot1]
      dsimp only [ind]
      by_cases hy_cond : 0 < Lval d ∧ y ≤ Real.log (Lval d) - lam * D_sum E B d
      · rw [if_pos hy_cond]
        obtain ⟨hLpos, hy_le⟩ := hy_cond
        obtain ⟨hfund, hdom⟩ := hprog_fund X (by linarith) d hd hΦ
        have hd0 : d ≠ 0 := by
          have hpos := (Finset.mem_filter.mp hd).2.1
          intro h; rw [h, mul_zero] at hpos; exact lt_irrefl 0 hpos
        have hd_le : (|d| : ℝ) ≤ 3 * X := by
          have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
          exact le_trans (by exact_mod_cast abs_le.mpr hIcc) (Int.floor_le (3 * X))
        have hlev : ∀ j : ℕ, 1 ≤ j → j ≤ J → (∀ h ∈ Finset.Icc 1 j, ¬ bad d h) →
            y - C_E / blockTheta H j ≤ prefixS E B X lam j j (chiQuad d) ∧
            1 ≤ 2 * CZ * Real.exp (H * Psi E lam u + (K ^ 2 + 1) / blockTheta H j) *
              (Real.exp (-u * prefixS E B X lam j j (chiQuad d)) * prefixWNorm E B X u lam 0 j j (chiQuad d)) := by
          intro j hj1 hjJ hgood_j
          have hthj_le : blockTheta H j ≤ δ :=
            le_trans (blockTheta_mono hH_pos hjJ) (blockTheta_blockJ_le hH_pos hδ_pos hJ1)
          have hthj_pos : 0 < blockTheta H j := blockTheta_pos hH_pos j
          have hcut := cut_upper E B hcp hCE_pos hX16 hH240 hlam0 hj1 (by linarith) hd0 hd_le hLpos
            (fun x hx1 hx2 => hrh_maj X (by linarith) d hfund hdom hd_le hLpos x hx1 hx2)
          have hgoodP : ∀ h ∈ Finset.Icc 1 j, |blockP E B X j h (chiQuad d)| ≤ (blockM H h : ℝ) / C₀ := by
            intro h hh
            have hnb := hgood_j h hh
            dsimp only [bad] at hnb; push Not at hnb
            exact hnb j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).2, hjJ⟩)
          have htay := exp_u_prefixS_le_prefixWNorm E B rs.h2B hhasse hcp hH240 hK hC0_ge hu_pos.le huK hlam0
            hδ_pos hδ_le_14 hδ_exp hjJ (chiQuad d) (chiQuad_values d) hgoodP
          have hZup := ((hZ_bds X hX_z u lam hu_pos.le huK hlam0 hlam1 0).1 j j hj1 le_rfl hjJ).2
          have hHJ_psi : blockH X j * Psi E lam u ≤ H * Psi E lam u + (K ^ 2 + 1) / blockTheta H j := by
            have heq := blockH_eq hX16 hj1
            change blockH X j = H + Real.log (blockTheta H j) at heq
            have hlog_neg : Real.log (blockTheta H j) ≤ 0 := Real.log_nonpos hthj_pos.le (by linarith)
            have hlog_inv : -Real.log (blockTheta H j) ≤ 1 / blockTheta H j := by
              rw [← Real.log_inv, ← one_div]
              exact le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
            have hPsi_lo : -(K ^ 2 + 1) ≤ Psi E lam u := (abs_le.mp hPsi_abs).1
            have hmul : Real.log (blockTheta H j) * Psi E lam u ≤ (K ^ 2 + 1) * (-Real.log (blockTheta H j)) := by nlinarith
            have hmul2 : (K ^ 2 + 1) * (-Real.log (blockTheta H j)) ≤ (K ^ 2 + 1) / blockTheta H j := by
              have := mul_le_mul_of_nonneg_left hlog_inv (by positivity : 0 ≤ K ^ 2 + 1)
              rwa [mul_one_div] at this
            rw [heq, add_mul]; linarith
          refine ⟨by linarith, ?_⟩
          have h1 : Real.exp (u * prefixS E B X lam j j (chiQuad d)) ≤
              2 * CZ * Real.exp (H * Psi E lam u + (K ^ 2 + 1) / blockTheta H j) *
                prefixWNorm E B X u lam 0 j j (chiQuad d) := by
            calc _ ≤ 2 * (CZ * Real.exp (blockH X j * Psi E lam u)) * prefixWNorm E B X u lam 0 j j (chiQuad d) :=
                  le_trans htay (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZup (by norm_num)) (hW_nn j))
              _ ≤ 2 * (CZ * Real.exp (H * Psi E lam u + (K ^ 2 + 1) / blockTheta H j)) *
                    prefixWNorm E B X u lam 0 j j (chiQuad d) := by
                  apply mul_le_mul_of_nonneg_right _ (hW_nn j)
                  apply mul_le_mul_of_nonneg_left _ (by norm_num)
                  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hHJ_psi) hCZ_pos.le
              _ = _ := by ring
          have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-u * prefixS E B X lam j j (chiQuad d))).le
          have hcancel : Real.exp (-u * prefixS E B X lam j j (chiQuad d)) *
              Real.exp (u * prefixS E B X lam j j (chiQuad d)) = 1 := by
            rw [← Real.exp_add, show -u * prefixS E B X lam j j (chiQuad d) +
              u * prefixS E B X lam j j (chiQuad d) = 0 by ring, Real.exp_zero]
          linarith
        rcases stopping_partition hJ1 (bad d) hnot1 with hall | ⟨j₀, hj₀, hgood₀, hbad₀⟩
        · obtain ⟨hge_J, h1_J⟩ := hlev J hJ1 le_rfl hall
          rw [if_pos hge_J, charPolyOne_eval, mul_one]; linarith
        · obtain ⟨l₀, hl₀, hbad_l₀⟩ := hbad₀
          have hj₀_1 : 1 ≤ j₀ := (Finset.mem_Icc.mp hj₀).1
          have hj₀_J : j₀ ≤ J := by have := (Finset.mem_Icc.mp hj₀).2; omega
          obtain ⟨hge_j₀, h1_j₀⟩ := hlev j₀ hj₀_1 hj₀_J hgood₀
          have hQ_ge := polyStopQ_ge_inv_rho_of_bad E B rs.hB_prime (by linarith) hH_pos l₀ (j₀ + 1)
            (chiQuad d) hbad_l₀
          have hrho_Q : 1 ≤ stopRho H (j₀ + 1) * (polyStopQ E B rs.hB_prime X C₀ l₀ (j₀ + 1)).eval (chiQuad d) := by
            have hrho_pos : 0 < stopRho H (j₀ + 1) := Real.exp_pos _
            have := mul_le_mul_of_nonneg_left hQ_ge hrho_pos.le
            rwa [mul_inv_cancel₀ hrho_pos.ne'] at this
          have hsingle_l := Finset.single_le_sum
            (f := fun l => (2 * CZ * Real.exp (H * Psi E lam u + (K ^ 2 + 1) / blockTheta H j₀) * stopRho H (j₀ + 1)) *
              (if y - C_E / blockTheta H j₀ ≤ prefixS E B X lam j₀ j₀ (chiQuad d) then
                Real.exp (-u * prefixS E B X lam j₀ j₀ (chiQuad d)) *
                  prefixWNorm E B X u lam 0 j₀ j₀ (chiQuad d) *
                    (polyStopQ E B rs.hB_prime X C₀ l (j₀ + 1)).eval (chiQuad d)
              else 0))
            (fun l _ => mul_nonneg (by unfold stopRho; positivity) (by
              rw [if_pos hge_j₀]
              exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hW_nn j₀))
                (polyStopQ_nonneg E B rs.hB_prime X C₀ l (j₀ + 1) _ (chiQuad_values d)))) hl₀
          have hsingle_j := Finset.single_le_sum
            (f := fun j => ∑ l ∈ Finset.Icc (j + 1) J,
              (2 * CZ * Real.exp (H * Psi E lam u + (K ^ 2 + 1) / blockTheta H j) * stopRho H (j + 1)) *
                (if y - C_E / blockTheta H j ≤ prefixS E B X lam j j (chiQuad d) then
                  Real.exp (-u * prefixS E B X lam j j (chiQuad d)) *
                    prefixWNorm E B X u lam 0 j j (chiQuad d) *
                      (polyStopQ E B rs.hB_prime X C₀ l (j + 1)).eval (chiQuad d)
                else 0))
            (fun j _ => Finset.sum_nonneg fun l _ => mul_nonneg (by unfold stopRho; positivity) (by
              split_ifs
              · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hW_nn j))
                  (polyStopQ_nonneg E B rs.hB_prime X C₀ l (j + 1) _ (chiQuad_values d))
              · exact le_rfl)) hj₀
          rw [if_pos hge_j₀] at hsingle_l
          have hmul := mul_le_mul h1_j₀ hrho_Q (by norm_num) (by positivity)
          have hrew : (2 * CZ * Real.exp (H * Psi E lam u + (K ^ 2 + 1) / blockTheta H j₀) *
                (Real.exp (-u * prefixS E B X lam j₀ j₀ (chiQuad d)) * prefixWNorm E B X u lam 0 j₀ j₀ (chiQuad d))) *
              (stopRho H (j₀ + 1) * (polyStopQ E B rs.hB_prime X C₀ l₀ (j₀ + 1)).eval (chiQuad d)) =
              (2 * CZ * Real.exp (H * Psi E lam u + (K ^ 2 + 1) / blockTheta H j₀) * stopRho H (j₀ + 1)) *
                (Real.exp (-u * prefixS E B X lam j₀ j₀ (chiQuad d)) *
                  prefixWNorm E B X u lam 0 j₀ j₀ (chiQuad d) *
                    (polyStopQ E B rs.hB_prime X C₀ l₀ (j₀ + 1)).eval (chiQuad d)) := by ring
          linarith
      · rw [if_neg hy_cond]; linarith
    · rw [if_neg hnot1]; linarith
  -- Integrate hnotE1_pt and apply htail_level + harper_stopping_geom_sum!
  have hnotE1_bd : progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => if ¬ bad d 1 then ind d else 0) ≤
      2 * CZ * C_unit * C_geo * (C_J + 1) * (Real.exp (H * Psi E lam u - u * y) / (1 + u * Real.sqrt H)) := by
    have hm := progAvg_mono N₀ κ a Φ hM0_pos Lval 0 hL_nn hnotE1_pt
    rw [progAvg_add, progAvg_const_mul, progAvg_sum] at hm
    have h1_le_X1000 : (1 : ℝ) ≤ X ^ (1 / 1000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hJ_term := htail_level J hJ1 le_rfl (charPolyOne rs.hB_prime) (charPolyOne_supportedAbove rs.hB_prime _)
      (fun _ _ => by simp [charPolyOne_eval])
      (by simp [CharPoly.indepMean, charPolyOne, indepMonomialExp])
      (by rw [charPolyOne_length]; exact_mod_cast h1_le_X1000)
      (by rw [charPolyOne_coeffNorm]; exact h1_le_X1000)
    have hexp_comb : ∀ j : ℕ, 1 ≤ j → j ≤ J →
        Real.exp (H * Psi E lam u + (K ^ 2 + 1) / blockTheta H j) *
          Real.exp (-u * (y - C_E / blockTheta H j)) ≤
        Real.exp (H * Psi E lam u - u * y) * Real.exp (C_exp / blockTheta H j) := by
      intro j _ _
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : u * (C_E / blockTheta H j) ≤ C_E * K / blockTheta H j := by
        have hmul := mul_le_mul_of_nonneg_right huK (div_nonneg hCE_pos.le (blockTheta_pos hH_pos j).le)
        have heq : K * (C_E / blockTheta H j) = C_E * K / blockTheta H j := by ring
        linarith
      dsimp only [C_exp]; ring_nf at h1 ⊢; linarith
    have hthJ_gt := blockTheta_J_gt_half_delta hH_pos hδ_pos hHδ
    have hCJ_ge : Real.exp (C_exp / blockTheta H J) ≤ C_J := by
      dsimp only [C_J]; apply Real.exp_le_exp.mpr
      have h1 : 1 / blockTheta H J ≤ 2 / δ := by rw [div_le_div_iff₀ (blockTheta_pos hH_pos J) hδ_pos]; linarith
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C_exp by positivity)
      linarith [show C_exp * (1 / blockTheta H J) = C_exp / blockTheta H J by ring,
        show C_exp * (2 / δ) = 2 * C_exp / δ by ring]
    have hJ_part :
        2 * CZ * Real.exp (H * Psi E lam u + (K ^ 2 + 1) / blockTheta H J) *
          progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
            if y - C_E / blockTheta H J ≤ prefixS E B X lam J J (chiQuad d) then
              Real.exp (-u * prefixS E B X lam J J (chiQuad d)) *
                prefixWNorm E B X u lam 0 J J (chiQuad d) * (charPolyOne rs.hB_prime).eval (chiQuad d)
            else 0) ≤
        2 * CZ * C_unit * C_geo * C_J * (Real.exp (H * Psi E lam u - u * y) / (1 + u * Real.sqrt H)) := by
      calc _ ≤ 2 * CZ * Real.exp (H * Psi E lam u + (K ^ 2 + 1) / blockTheta H J) *
              (C_unit * C_geo * Real.exp (-u * (y - C_E / blockTheta H J)) / (1 + u * Real.sqrt H)) :=
            mul_le_mul_of_nonneg_left hJ_term (by positivity)
        _ = (2 * CZ * C_unit * C_geo / (1 + u * Real.sqrt H)) *
              (Real.exp (H * Psi E lam u + (K ^ 2 + 1) / blockTheta H J) *
                Real.exp (-u * (y - C_E / blockTheta H J))) := by ring
        _ ≤ (2 * CZ * C_unit * C_geo / (1 + u * Real.sqrt H)) *
              (Real.exp (H * Psi E lam u - u * y) * C_J) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact le_trans (hexp_comb J hJ1 le_rfl)
              (mul_le_mul_of_nonneg_left hCJ_ge (Real.exp_pos _).le)
        _ = 2 * CZ * C_unit * C_geo * C_J * (Real.exp (H * Psi E lam u - u * y) / (1 + u * Real.sqrt H)) := by ring
    have hsum_part :
        ∑ j ∈ Finset.Icc 1 (J - 1), progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
          ∑ l ∈ Finset.Icc (j + 1) J,
            (2 * CZ * Real.exp (H * Psi E lam u + (K ^ 2 + 1) / blockTheta H j) * stopRho H (j + 1)) *
              (if y - C_E / blockTheta H j ≤ prefixS E B X lam j j (chiQuad d) then
                Real.exp (-u * prefixS E B X lam j j (chiQuad d)) *
                  prefixWNorm E B X u lam 0 j j (chiQuad d) *
                    (polyStopQ E B rs.hB_prime X C₀ l (j + 1)).eval (chiQuad d)
              else 0)) ≤
        2 * CZ * C_unit * C_geo * (Real.exp (H * Psi E lam u - u * y) / (1 + u * Real.sqrt H)) := by
      calc _ = ∑ j ∈ Finset.Icc 1 (J - 1), ∑ l ∈ Finset.Icc (j + 1) J,
              (2 * CZ * Real.exp (H * Psi E lam u + (K ^ 2 + 1) / blockTheta H j) * stopRho H (j + 1)) *
                progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
                  if y - C_E / blockTheta H j ≤ prefixS E B X lam j j (chiQuad d) then
                    Real.exp (-u * prefixS E B X lam j j (chiQuad d)) *
                      prefixWNorm E B X u lam 0 j j (chiQuad d) *
                        (polyStopQ E B rs.hB_prime X C₀ l (j + 1)).eval (chiQuad d)
                  else 0) := by
            apply Finset.sum_congr rfl; intro j _
            rw [progAvg_sum]
            apply Finset.sum_congr rfl; intro l _
            exact progAvg_const_mul _ _ _ _ _ _ _ _ _ _
        _ ≤ ∑ j ∈ Finset.Icc 1 (J - 1), ∑ _l ∈ Finset.Icc (j + 1) J,
              (2 * CZ * C_unit * C_geo * (Real.exp (H * Psi E lam u - u * y) / (1 + u * Real.sqrt H))) *
                (stopRho H (j + 1) * Real.exp (C_exp / blockTheta H j)) := by
            apply Finset.sum_le_sum; intro j hj
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hjJ : j ≤ J := by have := (Finset.mem_Icc.mp hj).2; omega
            apply Finset.sum_le_sum; intro l hl
            obtain ⟨hQ_ab, hQ_nn, hQ_mean, hQ_len, hQ_cn⟩ := hst_bds X hX_st (j + 1) l (by omega)
              (Finset.mem_Icc.mp hl).1 (Finset.mem_Icc.mp hl).2
            rw [Nat.add_sub_cancel] at hQ_ab
            have ht := htail_level j hj1 hjJ _ hQ_ab hQ_nn hQ_mean hQ_len hQ_cn
            calc _ ≤ (2 * CZ * Real.exp (H * Psi E lam u + (K ^ 2 + 1) / blockTheta H j) * stopRho H (j + 1)) *
                    (C_unit * C_geo * Real.exp (-u * (y - C_E / blockTheta H j)) / (1 + u * Real.sqrt H)) :=
                  mul_le_mul_of_nonneg_left ht (by unfold stopRho; positivity)
              _ = (2 * CZ * C_unit * C_geo * stopRho H (j + 1) / (1 + u * Real.sqrt H)) *
                    (Real.exp (H * Psi E lam u + (K ^ 2 + 1) / blockTheta H j) *
                      Real.exp (-u * (y - C_E / blockTheta H j))) := by ring
              _ ≤ (2 * CZ * C_unit * C_geo * stopRho H (j + 1) / (1 + u * Real.sqrt H)) *
                    (Real.exp (H * Psi E lam u - u * y) * Real.exp (C_exp / blockTheta H j)) :=
                  mul_le_mul_of_nonneg_left (hexp_comb j hj1 hjJ) (by unfold stopRho; positivity)
              _ = _ := by ring
        _ = (2 * CZ * C_unit * C_geo * (Real.exp (H * Psi E lam u - u * y) / (1 + u * Real.sqrt H))) *
              ∑ j ∈ Finset.Icc 1 (J - 1), ((J - j : ℕ) : ℝ) * stopRho H (j + 1) * Real.exp (C_exp / blockTheta H j) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j hj
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
            have hsub : J + 1 - (j + 1) = J - j := by omega
            rw [hsub]; ring
        _ ≤ (2 * CZ * C_unit * C_geo * (Real.exp (H * Psi E lam u - u * y) / (1 + u * Real.sqrt H))) * 1 :=
            mul_le_mul_of_nonneg_left
              (hgeom_all δ hδ_pos (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))) H hH240)
              (by positivity)
        _ = _ := mul_one _
    linarith
  -- Combine E_1 + ¬ E_1
  have hsplit_ind : ind = fun d => (if bad d 1 then ind d else 0) + (if ¬ bad d 1 then ind d else 0) := by
    funext d; by_cases h : bad d 1 <;> simp [h]
  calc progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 ind
      = progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => if bad d 1 then ind d else 0) +
        progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => if ¬ bad d 1 then ind d else 0) := by
          conv_lhs => rw [hsplit_ind]
          exact progAvg_add _ _ _ _ _ _ _ _ _ _
    _ ≤ Real.exp (H * Psi E lam u - u * y) / (1 + u * Real.sqrt H) +
        2 * CZ * C_unit * C_geo * (C_J + 1) * (Real.exp (H * Psi E lam u - u * y) / (1 + u * Real.sqrt H)) :=
        add_le_add hE1_bd hnotE1_bd
    _ = C * (Real.exp (H * Psi E lam u - u * y) / (1 + u * Real.sqrt H)) := by dsimp only [C]; ring

end ShaTwistTails.Proofs
