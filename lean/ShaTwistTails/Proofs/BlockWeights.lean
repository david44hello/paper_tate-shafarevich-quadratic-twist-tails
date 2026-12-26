/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.Arithmetic
public import ShaTwistTails.Proofs.BlockExpNorm
public import ShaTwistTails.Proofs.BlockMGF
public import ShaTwistTails.Proofs.BlockTilted
public import ShaTwistTails.Proofs.CharPolyAlg
public import ShaTwistTails.Proofs.PsiCalculus
public import ShaTwistTails.Proofs.TaylorBlock

/-!
# Block Taylor weights vs. exponential normalizers and tilted moments (Lemma 4.1 Parts 1–2)

Proves:
1. Block prime-reciprocal sum bounds `sum_inv_primeBlock_le` (`≤ log 2 + 2 C_m2` for `i > 1`,
   `≤ H + C_m2` for `i = 1`);
2. Unweighted exponential moments `block_unweighted_abs_exp_moment` for `exp(A (|P_i| + D_i))`;
3. `blockW_L1_approx`: `E_r[|W_i - exp(u S_i - r P_i)|] ≤ 6 exp(-m_i) blockZExp_i`, hence
   `|blockZ_i - blockZExp_i| ≤ 6 exp(-m_i) blockZExp_i` and
   `E_r[|W_i / Z_i - exp(u S_i - r P_i) / Z_i^{exp}|] ≤ 24 exp(-m_i)`;
4. **Lemma 4.1 Part 1** (prefix normalizer bounds): `δ`-uniform `∏_{i ≤ n} Z_i ≍ exp(H_n Ψ_λ(u))`;
5. **Lemma 4.1 Part 2** (unweighted and tilted exponential moment bounds): `δ`-uniform unweighted and tilted exponential
   moments `≤ C_A` (`i > 1`) and `≤ exp(C_A H)` (`i = 1`).
-/

@[expose] public section

open scoped BigOperators Classical

namespace ShaTwistTails.Proofs

/-! ## 1. Basic block geometry & prime-reciprocal sums -/

lemma blockTheta_blockJ_le {H δ : ℝ} (hH : 0 < H) (hδ : 0 < δ) (hJ : 1 ≤ blockJ H δ) :
    blockTheta H (blockJ H δ) ≤ δ := by
  have hHδ : H ^ (-4 : ℤ) ≤ δ := by
    by_contra h
    have : blockJ H δ = 0 := if_neg h
    omega
  exact blockTheta_le_delta hH hδ hHδ le_rfl

lemma blockM_ge_theta_rpow {H : ℝ} (hH : 0 < H) (i : ℕ) :
    (blockTheta H i) ^ (-(3 / 4 : ℝ)) ≤ (blockM H i : ℝ) :=
  (blockM_bounds hH i).1

lemma abs_indepExp_le (E : ShortEllipticCurve) (r : Fin 2) (S : Finset ℕ)
    (hS_gd : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2) (f : (S → Fin 3) → ℝ) :
    |indepExp E r S f| ≤ indepExp E r S (fun a => |f a|) := by
  unfold indepExp
  calc |∑ a : S → Fin 3, (∏ p : S, probR E r p.1 (val3 (a p))) * f a|
      ≤ ∑ a : S → Fin 3, |(∏ p : S, probR E r p.1 (val3 (a p))) * f a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : S → Fin 3, (∏ p : S, probR E r p.1 (val3 (a p))) * |f a| := by
        apply Finset.sum_congr rfl; intro a _
        have hnn : 0 ≤ ∏ p : S, probR E r p.1 (val3 (a p)) :=
          Finset.prod_nonneg fun p _ => probR_nonneg E r (hS_gd p.1 p.2).1 (hS_gd p.1 p.2).2 _
        rw [abs_mul, abs_of_nonneg hnn]

lemma indepExp_nonneg (E : ShortEllipticCurve) (r : Fin 2) (S : Finset ℕ)
    (hS_gd : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2) {f : (S → Fin 3) → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ indepExp E r S f := by
  unfold indepExp
  exact Finset.sum_nonneg fun a _ =>
    mul_nonneg (Finset.prod_nonneg fun p _ =>
      probR_nonneg E r (hS_gd p.1 p.2).1 (hS_gd p.1 p.2).2 _) (hf a)

lemma extAssign_values (S : Finset ℕ) (assign : S → Fin 3) (p : ℕ) :
    extAssign S assign p = 0 ∨ extAssign S assign p = 1 ∨ extAssign S assign p = -1 := by
  unfold extAssign
  split_ifs with hp
  · match assign ⟨p, hp⟩ with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl

lemma primeBlock_mem_props {B : Finset ℕ} {X : ℝ} {i p : ℕ} (hp : p ∈ primeBlock B X i) :
    p.Prime ∧ p ∉ B := by
  unfold primeBlock at hp
  exact ⟨(Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1).2,
    (Finset.mem_sdiff.mp hp).2⟩

lemma primeBlock_good {E : ShortEllipticCurve} {B : Finset ℕ} (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    {X : ℝ} {i p : ℕ} (hp : p ∈ primeBlock B X i) :
    3 ≤ p ∧ |E.ap p| ≤ 2 := by
  obtain ⟨hpr, hpB⟩ := primeBlock_mem_props hp
  have hne2 : p ≠ 2 := fun h => hpB (h ▸ h2B)
  have hp2 := hpr.two_le
  exact ⟨by omega, hhasse p hpr hpB⟩

/-- For `H = logLog X ≥ 240`, `blockX X 1 ≥ 3`, and hence `blockX X i ≥ 3` for all `i ≥ 1`. -/
lemma blockX_ge_three {X : ℝ} (hX : 16 ≤ X) (hH : 240 ≤ logLog X) {i : ℕ} (hi : 1 ≤ i) :
    3 ≤ blockX X i := by
  have h1 : 3 ≤ blockX X 1 := by
    have hX_pos : 0 < X := by linarith
    have hlogX_eq : Real.log X = Real.exp (logLog X) := by
      unfold logLog
      exact (Real.exp_log (Real.log_pos (by linarith))).symm
    have hH_nn : 0 ≤ logLog X := by linarith
    have h5 := Real.pow_div_factorial_le_exp (logLog X) hH_nn 5
    have hfac5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [hfac5] at h5
    have h2H4 : 2 * (logLog X) ^ 4 ≤ Real.log X := by
      rw [hlogX_eq]
      have hmul : 2 * (logLog X) ^ 4 ≤ (logLog X) ^ 5 / 120 := by
        have hpos4 : 0 ≤ (logLog X) ^ 4 := by positivity
        have h240 : 240 * (logLog X) ^ 4 ≤ (logLog X) * (logLog X) ^ 4 :=
          mul_le_mul_of_nonneg_right hH hpos4
        have hpow5 : (logLog X) * (logLog X) ^ 4 = (logLog X) ^ 5 := by ring
        linarith
      linarith
    have hlog_x1 : 2 ≤ Real.log (blockX X 1) := by
      unfold blockX blockTheta
      rw [if_neg (by norm_num : (1 : ℕ) ≠ 0), Real.log_rpow hX_pos]
      simp only [Nat.sub_self, pow_zero, one_mul]
      have hH4_pos : 0 < (logLog X) ^ 4 := by positivity
      have heq : (logLog X) ^ (-(4 : ℤ)) * Real.log X = Real.log X / (logLog X) ^ 4 := by
        rw [zpow_neg, inv_mul_eq_div]; rfl
      rw [heq, le_div_iff₀ hH4_pos]; linarith
    have hx1_pos : 0 < blockX X 1 := Real.rpow_pos_of_pos hX_pos _
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    calc (3 : ℝ) ≤ Real.exp 2 := h3
      _ ≤ Real.exp (Real.log (blockX X 1)) := Real.exp_le_exp.mpr hlog_x1
      _ = blockX X 1 := Real.exp_log hx1_pos
  exact le_trans h1 (blockX_mono hX hi)

/-- `blockH X (i + 1) = blockH X i + log 2` for `i ≥ 1` and `X ≥ 16`, `logLog X ≥ 240`. -/
lemma blockH_succ {X : ℝ} (hX : 16 ≤ X) (hH : 240 ≤ logLog X) {i : ℕ} (hi : 1 ≤ i) :
    blockH X (i + 1) = blockH X i + Real.log 2 := by
  have h1 := blockH_eq hX hi
  have h2 := blockH_eq hX (by omega : 1 ≤ i + 1)
  have hth : blockTheta (logLog X) (i + 1) = 2 * blockTheta (logLog X) i := by
    unfold blockTheta
    have hsub : i + 1 - 1 = (i - 1) + 1 := by omega
    rw [hsub, pow_succ']; ring
  have hth_pos : 0 < blockTheta (logLog X) i := blockTheta_pos (by linarith) i
  rw [h2, h1, hth, Real.log_mul (by norm_num) hth_pos.ne']
  ring

/-- `blockH X i ≤ logLog X` whenever `blockTheta (logLog X) i ≤ 1`. -/
lemma blockH_le_logLog {X : ℝ} (hX : 16 ≤ X) (hH : 240 ≤ logLog X) {i : ℕ} (hi : 1 ≤ i)
    (hth : blockTheta (logLog X) i ≤ 1) :
    blockH X i ≤ logLog X := by
  rw [blockH_eq hX hi]
  have hlog : Real.log (blockTheta (logLog X) i) ≤ 0 :=
    Real.log_nonpos (blockTheta_pos (by linarith) i).le hth
  linarith

/-- Prime-reciprocal sum on a single block `primeBlock B X i`:
- for `i = 1`: `≤ logLog X + C_m2`;
- for `i > 1`: `≤ Real.log 2 + 2 * C_m2`. -/
lemma sum_inv_primeBlock_le (E : ShortEllipticCurve) (B : Finset ℕ)
    {C_m2 : ℝ} (hCm2 : 0 < C_m2)
    (hm2 : ∀ y : ℝ, 3 ≤ y → |(∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y)| ≤ C_m2)
    {X : ℝ} (hX : 16 ≤ X) (hH : 240 ≤ logLog X) {i : ℕ} (hi : 1 ≤ i)
    (hth : blockTheta (logLog X) i ≤ 1) :
    ∑ p ∈ primeBlock B X i, (1 : ℝ) / (p : ℝ) ≤
      if i = 1 then logLog X + C_m2 else Real.log 2 + 2 * C_m2 := by
  by_cases hi1 : i = 1
  · subst hi1
    rw [if_pos rfl]
    have hsub : primeBlock B X 1 ⊆ Nat.primesLE ⌊blockX X 1⌋₊ := by
      intro p hp; unfold primeBlock at hp
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
    have hx1 : 3 ≤ blockX X 1 := blockX_ge_three hX hH le_rfl
    have hm := (abs_le.mp (hm2 (blockX X 1) hx1)).2
    have hH1 : blockH X 1 ≤ logLog X := blockH_le_logLog hX hH le_rfl hth
    calc ∑ p ∈ primeBlock B X 1, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ Nat.primesLE ⌊blockX X 1⌋₊, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ blockH X 1 + C_m2 := by unfold blockH logLog; linarith
      _ ≤ logLog X + C_m2 := by linarith
  · rw [if_neg hi1]
    have hi2 : 2 ≤ i := by omega
    have hprev_ge1 : 1 ≤ i - 1 := by omega
    have hsub_pr : Nat.primesLE ⌊blockX X (i - 1)⌋₊ ⊆ Nat.primesLE ⌊blockX X i⌋₊ := by
      intro p hp
      rw [Nat.primesLE, Nat.mem_primesBelow] at hp ⊢
      have hmono : blockX X (i - 1) ≤ blockX X i :=
        blockX_mono hX (by omega)
      exact ⟨lt_of_lt_of_le hp.1 (Nat.add_le_add_right (Nat.floor_mono hmono) 1), hp.2⟩
    have hsub_sdiff : primeBlock B X i ⊆
        Nat.primesLE ⌊blockX X i⌋₊ \ Nat.primesLE ⌊blockX X (i - 1)⌋₊ := by
      intro p hp; unfold primeBlock at hp; exact (Finset.mem_sdiff.mp hp).1
    have hsum_sdiff :
        ∑ p ∈ Nat.primesLE ⌊blockX X i⌋₊ \ Nat.primesLE ⌊blockX X (i - 1)⌋₊, (1 : ℝ) / (p : ℝ) =
          (∑ p ∈ Nat.primesLE ⌊blockX X i⌋₊, (1 : ℝ) / (p : ℝ)) -
          (∑ p ∈ Nat.primesLE ⌊blockX X (i - 1)⌋₊, (1 : ℝ) / (p : ℝ)) := by
      have h := Finset.sum_sdiff (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) hsub_pr
      linarith
    have hxi : 3 ≤ blockX X i := blockX_ge_three hX hH hi
    have hxp : 3 ≤ blockX X (i - 1) := blockX_ge_three hX hH hprev_ge1
    have hmi := (abs_le.mp (hm2 (blockX X i) hxi)).2
    have hmp := (abs_le.mp (hm2 (blockX X (i - 1)) hxp)).1
    have hH_diff : blockH X i = blockH X (i - 1) + Real.log 2 := by
      have := blockH_succ hX hH hprev_ge1
      have heq : i - 1 + 1 = i := by omega
      rwa [heq] at this
    calc ∑ p ∈ primeBlock B X i, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ Nat.primesLE ⌊blockX X i⌋₊ \ Nat.primesLE ⌊blockX X (i - 1)⌋₊, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_sdiff fun _ _ _ => by positivity
      _ = (∑ p ∈ Nat.primesLE ⌊blockX X i⌋₊, (1 : ℝ) / (p : ℝ)) -
          (∑ p ∈ Nat.primesLE ⌊blockX X (i - 1)⌋₊, (1 : ℝ) / (p : ℝ)) := hsum_sdiff
      _ ≤ (blockH X i + C_m2) - (blockH X (i - 1) - C_m2) := by unfold blockH logLog; linarith
      _ = Real.log 2 + 2 * C_m2 := by linarith

/-- Block `blockP` and `blockD` as sums of `pTerm` and `dTerm` on `primeBlock B X i`. -/
lemma blockP_eq_sum_pTerm (E : ShortEllipticCurve) (B : Finset ℕ) (X : ℝ) (j i : ℕ) (χ : ℕ → ℤ) :
    blockP E B X j i χ = ∑ p ∈ primeBlock B X i, pTerm E (blockX X j) p (χ p) := rfl

lemma blockD_eq_sum_dTerm (E : ShortEllipticCurve) (B : Finset ℕ) (X : ℝ) (i : ℕ) (χ : ℕ → ℤ) :
    blockD E B X i χ = ∑ p ∈ primeBlock B X i, dTerm E p (χ p) := rfl

lemma blockD_nonneg (E : ShortEllipticCurve) (B : Finset ℕ)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    (X : ℝ) (i : ℕ) (χ : ℕ → ℤ) (hχ : ∀ p : ℕ, χ p = 0 ∨ χ p = 1 ∨ χ p = -1) :
    0 ≤ blockD E B X i χ := by
  unfold blockD
  apply Finset.sum_nonneg; intro p hp
  obtain ⟨hpr, hpB⟩ := primeBlock_mem_props hp
  have hlog : 0 ≤ Real.log (E.cp p : ℝ) := by
    apply Real.log_nonneg; rcases hcp p hpr hpB with h | h | h <;> rw [h] <;> norm_num
  have h1m : 0 ≤ 1 - (χ p : ℝ) ^ 2 := by
    rcases hχ p with h | h | h <;> rw [h] <;> norm_num
  exact mul_nonneg hlog h1m

/-- Unweighted exponential moment of `exp(A (|P_i| + D_i))` on `primeBlock B X i`:
bounded by an explicit `δ`-uniform constant for `i > 1`, and `exp(C_1 H)` for `i = 1`. -/
theorem block_unweighted_abs_exp_moment (E : ShortEllipticCurve) (B : Finset ℕ) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    (primes : PrimeSumCitedInput E B) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C_gt C_1 : ℝ, 0 < C_gt ∧ 0 < C_1 ∧
      ∀ X : ℝ, 16 ≤ X → 240 ≤ logLog X →
      ∀ r : Fin 2, ∀ j i : ℕ, 1 ≤ i → i ≤ j → blockTheta (logLog X) j ≤ 1 →
        let S := primeBlock B X i
        let val := indepExp E r S (fun assign =>
          let χ := extAssign S assign
          Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)))
        if i = 1 then val ≤ Real.exp (C_1 * logLog X) else val ≤ C_gt := by
  obtain ⟨C_m2, hCm2_pos, hm2⟩ := primes.mertens_second
  let C_gt : ℝ := 2 * Real.exp (200 * A + 500 * Real.exp (6 * A) * (Real.log 2 + 2 * C_m2))
  let C_1 : ℝ := 200 * A + 500 * Real.exp (6 * A) * (1 + C_m2) + 2
  refine ⟨C_gt, C_1, by positivity, by positivity, ?_⟩
  intro X hX hH r j i hi hij hthj
  have hthi : blockTheta (logLog X) i ≤ 1 :=
    le_trans (blockTheta_mono (by linarith) hij) hthj
  have hxj : 3 ≤ blockX X j := blockX_ge_three hX hH (le_trans hi hij)
  let S := primeBlock B X i
  have hS_pr : ∀ p ∈ S, p.Prime ∧ p ∉ B := fun p hp => primeBlock_mem_props hp
  have hS_gd : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp => primeBlock_good h2B hhasse hp
  -- Pointwise: exp(A (|P| + D)) ≤ exp(A P + A D) + exp(-A P + A D)
  have hpt : ∀ assign : S → Fin 3,
      let χ := extAssign S assign
      Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)) ≤
        Real.exp (A * blockP E B X j i χ + A * blockD E B X i χ) +
        Real.exp ((-A) * blockP E B X j i χ + A * blockD E B X i χ) := by
    intro assign
    dsimp only
    rcases le_total 0 (blockP E B X j i (extAssign S assign)) with hP | hP
    · rw [abs_of_nonneg hP, mul_add]
      linarith [Real.exp_pos ((-A) * blockP E B X j i (extAssign S assign) +
        A * blockD E B X i (extAssign S assign))]
    · rw [abs_of_nonpos hP, mul_add]
      have heq : A * -blockP E B X j i (extAssign S assign) + A * blockD E B X i (extAssign S assign) =
          (-A) * blockP E B X j i (extAssign S assign) + A * blockD E B X i (extAssign S assign) := by ring
      rw [heq]
      linarith [Real.exp_pos (A * blockP E B X j i (extAssign S assign) +
        A * blockD E B X i (extAssign S assign))]
  have hmono := indepExp_mono E r S hS_gd hpt
  rw [indepExp_add] at hmono
  have hb1 := block_unweighted_exp_moment E B h2B hhasse hcp r (x_j := blockX X j)
    (M := A) (α := A) (β := A) (by linarith) hA (by rw [abs_of_nonneg hA]) (by rw [abs_of_nonneg hA]) S hS_pr
  have hb2 := block_unweighted_exp_moment E B h2B hhasse hcp r (x_j := blockX X j)
    (M := A) (α := -A) (β := A) (by linarith) hA (by rw [abs_neg, abs_of_nonneg hA])
    (by rw [abs_of_nonneg hA]) S hS_pr
  have hsum_le :
      indepExp E r S (fun assign =>
        Real.exp (A * (|blockP E B X j i (extAssign S assign)| + blockD E B X i (extAssign S assign)))) ≤
      2 * Real.exp (200 * A + 500 * Real.exp (6 * A) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) := by
    simp only [blockP_eq_sum_pTerm, blockD_eq_sum_dTerm] at hmono ⊢
    linarith
  have hinv := sum_inv_primeBlock_le E B hCm2_pos hm2 hX hH hi hthi
  by_cases hi1 : i = 1
  · rw [if_pos hi1] at hinv ⊢
    have hH1 : 1 ≤ logLog X := by linarith
    have h2_le_e : (2 : ℝ) ≤ Real.exp (logLog X) := by linarith [Real.add_one_le_exp (logLog X)]
    calc _ ≤ 2 * Real.exp (200 * A + 500 * Real.exp (6 * A) * (logLog X + C_m2)) :=
          le_trans hsum_le (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 500 * Real.exp (6 * A))]))
            (by norm_num))
      _ ≤ Real.exp (logLog X) * Real.exp (200 * A + 500 * Real.exp (6 * A) * (logLog X + C_m2)) :=
          mul_le_mul_of_nonneg_right h2_le_e (Real.exp_pos _).le
      _ = Real.exp (logLog X + (200 * A + 500 * Real.exp (6 * A) * (logLog X + C_m2))) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (C_1 * logLog X) := by
          apply Real.exp_le_exp.mpr
          dsimp only [C_1]
          have hA1 : 200 * A * 1 ≤ 200 * A * logLog X := mul_le_mul_of_nonneg_left hH1 (by positivity)
          have hCm : C_m2 * 1 ≤ C_m2 * logLog X := mul_le_mul_of_nonneg_left hH1 hCm2_pos.le
          have hE : 500 * Real.exp (6 * A) * (logLog X + C_m2) ≤
              500 * Real.exp (6 * A) * ((1 + C_m2) * logLog X) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
  · rw [if_neg hi1] at hinv ⊢
    dsimp only [C_gt]
    exact le_trans hsum_le (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 500 * Real.exp (6 * A))]))
      (by norm_num))

/-! ## 2. Prefix product of `blockZExp` and single-block lower bounds -/

/-- `∏_{i=1}^n blockZExp_i = ∏_{p ≤ x_n, p ∉ B} expFactorSingle`. -/
lemma prod_blockZExp_eq_prefix (E : ShortEllipticCurve) (B : Finset ℕ)
    {X : ℝ} (hX : 16 ≤ X) (hH : 240 ≤ logLog X) (u lam : ℝ) (r : Fin 2) (j n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, blockZExp E B X u lam r j i =
      ∏ p ∈ Nat.primesLE ⌊blockX X n⌋₊ \ B, expFactorSingle E lam (blockX X j) u r p := by
  unfold blockZExp
  rw [← Finset.prod_biUnion]
  · rw [biUnion_primeBlock_eq B hX n]
  · intro i hi k hk hik
    exact primeBlock_disjoint B hX (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hk).1 hik

/-- Elementary bound `|Psi E lam u| ≤ K² + 1` on `0 ≤ u ≤ K`, `0 ≤ lam ≤ 1`, `1 ≤ K`. -/
lemma abs_Psi_le (E : ShortEllipticCurve) {K u lam : ℝ} (hK : 1 ≤ K)
    (hu0 : 0 ≤ u) (huK : u ≤ K) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    |Psi E lam u| ≤ K ^ 2 + 1 := by
  obtain ⟨hd1, hd2, hd4, hdsum⟩ := galoisDensity_props_proof E
  unfold Psi
  have h1 : |u * (u - 1) / 2| ≤ K ^ 2 / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_nonneg hu0]
    have h2 : |u - 1| ≤ K := by rw [abs_le]; constructor <;> linarith
    have := mul_le_mul huK h2 (abs_nonneg _) (by linarith)
    nlinarith
  have hc : ∀ c : ℝ, 1 ≤ c → |c ^ (-lam * u) - 1| ≤ 1 := by
    intro c hc
    have hnn : 0 ≤ c ^ (-lam * u) := Real.rpow_nonneg (by linarith) _
    have hle : c ^ (-lam * u) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc (by nlinarith)
    rw [abs_le]; constructor <;> linarith
  have h2 : |E.galoisDensity 1 * ((1 : ℝ) ^ (-lam * u) - 1) +
      E.galoisDensity 2 * ((2 : ℝ) ^ (-lam * u) - 1) +
      E.galoisDensity 4 * ((4 : ℝ) ^ (-lam * u) - 1)| ≤ 1 := by
    have t1 := abs_add_le
      (E.galoisDensity 1 * ((1 : ℝ) ^ (-lam * u) - 1) + E.galoisDensity 2 * ((2 : ℝ) ^ (-lam * u) - 1))
      (E.galoisDensity 4 * ((4 : ℝ) ^ (-lam * u) - 1))
    have t2 := abs_add_le
      (E.galoisDensity 1 * ((1 : ℝ) ^ (-lam * u) - 1))
      (E.galoisDensity 2 * ((2 : ℝ) ^ (-lam * u) - 1))
    rw [abs_mul, abs_of_pos hd4] at t1
    rw [abs_mul, abs_mul, abs_of_nonneg hd1, abs_of_nonneg hd2] at t2
    have m1 := mul_le_mul_of_nonneg_left (hc 1 le_rfl) hd1
    have m2 := mul_le_mul_of_nonneg_left (hc 2 (by norm_num)) hd2
    have m4 := mul_le_mul_of_nonneg_left (hc 4 (by norm_num)) hd4.le
    linarith
  have htri := abs_add_le (u * (u - 1) / 2)
    (E.galoisDensity 1 * ((1 : ℝ) ^ (-lam * u) - 1) +
     E.galoisDensity 2 * ((2 : ℝ) ^ (-lam * u) - 1) +
     E.galoisDensity 4 * ((4 : ℝ) ^ (-lam * u) - 1))
  have hassoc :
      u * (u - 1) / 2 + E.galoisDensity 1 * ((1 : ℝ) ^ (-lam * u) - 1) +
        E.galoisDensity 2 * ((2 : ℝ) ^ (-lam * u) - 1) +
        E.galoisDensity 4 * ((4 : ℝ) ^ (-lam * u) - 1) =
      u * (u - 1) / 2 +
        (E.galoisDensity 1 * ((1 : ℝ) ^ (-lam * u) - 1) +
         E.galoisDensity 2 * ((2 : ℝ) ^ (-lam * u) - 1) +
         E.galoisDensity 4 * ((4 : ℝ) ^ (-lam * u) - 1)) := by ring
  rw [hassoc]
  nlinarith

/-- Lower bound on a single block's `blockZExp_i`:
- for `i > 1`: `exp(-2 C_norm - (K² + 1) log 2) ≤ blockZExp_i`;
- for `i = 1`: `exp(-C_norm - (K² + 1) H) ≤ blockZExp_1`. -/
lemma blockZExp_lower (E : ShortEllipticCurve) (B : Finset ℕ) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    {C_norm K : ℝ} (hCn : 0 < C_norm) (hK : 1 ≤ K)
    (hasymp : ∀ x_n x_j u lam : ℝ, 3 ≤ x_n → x_n ≤ x_j → 0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
      ∀ r : Fin 2, |Real.log (∏ p ∈ Nat.primesLE ⌊x_n⌋₊ \ B, expFactorSingle E lam x_j u r p) -
        Real.log (Real.log x_n) * Psi E lam u| ≤ C_norm)
    {X u lam : ℝ} (hX : 16 ≤ X) (hH : 240 ≤ logLog X)
    (hu0 : 0 ≤ u) (huK : u ≤ K) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (r : Fin 2) {j i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hthj : blockTheta (logLog X) j ≤ 1) :
    (if i = 1 then Real.exp (-(C_norm + (K ^ 2 + 1) * logLog X))
     else Real.exp (-(2 * C_norm + (K ^ 2 + 1) * Real.log 2))) ≤ blockZExp E B X u lam r j i := by
  have hPsi := abs_Psi_le E hK hu0 huK hlam0 hlam1
  have hxi : 3 ≤ blockX X i := blockX_ge_three hX hH hi
  have hxi_le : blockX X i ≤ blockX X j := blockX_mono hX hij
  have hai := hasymp (blockX X i) (blockX X j) u lam hxi hxi_le hu0 huK hlam0 hlam1 r
  rw [← prod_blockZExp_eq_prefix E B hX hH u lam r j i] at hai
  have hprod_pos : ∀ m : ℕ, 0 < ∏ k ∈ Finset.Icc 1 m, blockZExp E B X u lam r j k := fun m =>
    Finset.prod_pos fun k _ => blockZExp_pos E B h2B hhasse X u lam r j k
  by_cases hi1 : i = 1
  · subst hi1
    rw [if_pos rfl]
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    rw [hIcc1, Finset.prod_singleton] at hai
    have hH1_nn : 0 ≤ blockH X 1 := by
      unfold blockH logLog; exact Real.log_nonneg (by
        have h3 : (3 : ℝ) ≤ blockX X 1 := hxi
        have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have := Real.log_le_log (Real.exp_pos 1) (le_trans he h3)
        simpa using this)
    have hH1_le : blockH X 1 ≤ logLog X :=
      blockH_le_logLog hX hH le_rfl (le_trans (blockTheta_mono (by linarith) hij) hthj)
    have hPsi_mul : -(K ^ 2 + 1) * logLog X ≤ blockH X 1 * Psi E lam u := by
      have h1 := (abs_le.mp hPsi).1
      have h2 : -(K ^ 2 + 1) * blockH X 1 ≤ blockH X 1 * Psi E lam u := by
        nlinarith [mul_le_mul_of_nonneg_left h1 hH1_nn]
      nlinarith
    have hlo : -(C_norm + (K ^ 2 + 1) * logLog X) ≤ Real.log (blockZExp E B X u lam r j 1) := by
      have := (abs_le.mp hai).1
      unfold blockH at hPsi_mul
      unfold logLog at hPsi_mul ⊢
      linarith
    calc Real.exp (-(C_norm + (K ^ 2 + 1) * logLog X))
        ≤ Real.exp (Real.log (blockZExp E B X u lam r j 1)) := Real.exp_le_exp.mpr hlo
      _ = blockZExp E B X u lam r j 1 := Real.exp_log (blockZExp_pos E B h2B hhasse X u lam r j 1)
  · rw [if_neg hi1]
    have hp1 : 1 ≤ i - 1 := by omega
    have hxp : 3 ≤ blockX X (i - 1) := blockX_ge_three hX hH hp1
    have hxp_le : blockX X (i - 1) ≤ blockX X j :=
      blockX_mono hX (by omega)
    have hap := hasymp (blockX X (i - 1)) (blockX X j) u lam hxp hxp_le hu0 huK hlam0 hlam1 r
    rw [← prod_blockZExp_eq_prefix E B hX hH u lam r j (i - 1)] at hap
    have hsplit : ∏ k ∈ Finset.Icc 1 i, blockZExp E B X u lam r j k =
        (∏ k ∈ Finset.Icc 1 (i - 1), blockZExp E B X u lam r j k) * blockZExp E B X u lam r j i := by
      have hIcc : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp; omega), mul_comm]
    rw [hsplit, Real.log_mul (hprod_pos (i - 1)).ne' (blockZExp_pos E B h2B hhasse X u lam r j i).ne'] at hai
    have hHdiff : blockH X i - blockH X (i - 1) = Real.log 2 := by
      have := blockH_succ hX hH hp1
      have heq : i - 1 + 1 = i := by omega
      rw [heq] at this; linarith
    have hlog_ge : -(2 * C_norm + (K ^ 2 + 1) * Real.log 2) ≤
        Real.log (blockZExp E B X u lam r j i) := by
      have h1 := (abs_le.mp hai).1
      have h2 := (abs_le.mp hap).2
      have h3 := (abs_le.mp hPsi).1
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hmul : -(K ^ 2 + 1) * Real.log 2 ≤ Real.log 2 * Psi E lam u := by nlinarith
      unfold blockH logLog at hHdiff
      have hsub : Real.log (Real.log (blockX X i)) * Psi E lam u -
          Real.log (Real.log (blockX X (i - 1))) * Psi E lam u = Real.log 2 * Psi E lam u := by
        linear_combination hHdiff * Psi E lam u
      linarith
    calc Real.exp (-(2 * C_norm + (K ^ 2 + 1) * Real.log 2))
        ≤ Real.exp (Real.log (blockZExp E B X u lam r j i)) := Real.exp_le_exp.mpr hlog_ge
      _ = blockZExp E B X u lam r j i := Real.exp_log (blockZExp_pos E B h2B hhasse X u lam r j i)

/-! ## 3. Core L¹ comparison: `blockW` vs `exp(u S_i - r P_i)` -/

/-- `blockW` is strictly positive on every assignment since `blockM` is even. -/
lemma blockW_pos (E : ShortEllipticCurve) (B : Finset ℕ) (X u lam : ℝ)
    (r : Fin 2) (j i : ℕ) (χ : ℕ → ℤ) :
    0 < blockW E B X u lam r j i χ := by
  unfold blockW
  exact mul_pos (taylorPoly_even_pos (blockM_even (logLog X) i) _)
    (taylorPoly_even_pos (blockM_even (logLog X) i) _)

lemma blockZ_pos (E : ShortEllipticCurve) (B : Finset ℕ) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (X u lam : ℝ) (r : Fin 2) (j i : ℕ) :
    0 < blockZ E B X u lam r j i := by
  unfold blockZ indepExp
  let S := primeBlock B X i
  have hS_gd : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp => primeBlock_good h2B hhasse hp
  -- Since ∑_a prob(a) = 1 and blockW(a) > 0 everywhere, the sum is strictly positive
  have hsum1 : ∑ a : S → Fin 3, ∏ p : S, probR E r p.1 (val3 (a p)) = 1 := by
    have := indepExp_one E r S hS_gd
    unfold indepExp at this; simpa using this
  by_contra hle; push Not at hle
  have hall : ∀ a ∈ (Finset.univ : Finset (S → Fin 3)),
      0 ≤ (∏ p : S, probR E r p.1 (val3 (a p))) * blockW E B X u lam r j i (extAssign S a) :=
    fun a _ => mul_nonneg
      (Finset.prod_nonneg fun p _ => probR_nonneg E r (hS_gd p.1 p.2).1 (hS_gd p.1 p.2).2 _)
      (blockW_pos E B X u lam r j i _).le
  have hsum0 : ∑ a : S → Fin 3,
      (∏ p : S, probR E r p.1 (val3 (a p))) * blockW E B X u lam r j i (extAssign S a) = 0 :=
    le_antisymm hle (Finset.sum_nonneg hall)
  have hzero : ∀ a : S → Fin 3, ∏ p : S, probR E r p.1 (val3 (a p)) = 0 := fun a =>
    (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hall).mp hsum0 a (Finset.mem_univ a))).resolve_right
      (blockW_pos E B X u lam r j i _).ne'
  have : ∑ a : S → Fin 3, ∏ p : S, probR E r p.1 (val3 (a p)) = 0 :=
    Finset.sum_eq_zero fun a _ => hzero a
  linarith

/-- Pointwise crude upper bound `blockW_i ≤ exp((K + 1) (|P_i| + D_i))`. -/
lemma blockW_le_exp_abs (E : ShortEllipticCurve) (B : Finset ℕ)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    {X K u lam : ℝ} (hK : 1 ≤ K) (hu0 : 0 ≤ u) (huK : u ≤ K) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (r : Fin 2) (j i : ℕ) (χ : ℕ → ℤ) (hχ : ∀ p : ℕ, χ p = 0 ∨ χ p = 1 ∨ χ p = -1) :
    blockW E B X u lam r j i χ ≤
      Real.exp ((K + 1) * (|blockP E B X j i χ| + blockD E B X i χ)) := by
  have hDnn := blockD_nonneg E B hcp X i χ hχ
  have h1 := le_trans (le_abs_self _) (abs_taylorPoly_le_exp_abs (blockM (logLog X) i)
    ((u - (r.1 : ℝ)) * blockP E B X j i χ))
  have h2 := le_trans (le_abs_self _) (abs_taylorPoly_le_exp_abs (blockM (logLog X) i)
    (-u * lam * blockD E B X i χ))
  have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := by fin_cases r <;> norm_num
  have hr1 : (r.1 : ℝ) ≤ 1 := by fin_cases r <;> norm_num
  have hur : |u - (r.1 : ℝ)| ≤ K + 1 := by rw [abs_le]; constructor <;> linarith
  have hul : |-u * lam| ≤ K + 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hu0, abs_of_nonneg hlam0]; nlinarith
  unfold blockW
  calc _ ≤ Real.exp |(u - (r.1 : ℝ)) * blockP E B X j i χ| *
           Real.exp |-u * lam * blockD E B X i χ| :=
        mul_le_mul h1 h2 (taylorPoly_even_pos (blockM_even _ _) _).le (Real.exp_pos _).le
    _ = Real.exp (|(u - (r.1 : ℝ)) * blockP E B X j i χ| + |-u * lam * blockD E B X i χ|) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp ((K + 1) * (|blockP E B X j i χ| + blockD E B X i χ)) := by
        apply Real.exp_le_exp.mpr
        rw [abs_mul, abs_mul, abs_of_nonneg hDnn]
        have m1 := mul_le_mul_of_nonneg_right hur (abs_nonneg (blockP E B X j i χ))
        have m2 := mul_le_mul_of_nonneg_right hul hDnn
        linarith

/-- Pointwise L¹ approximation on `|P_i|, D_i ≤ m_i / C₀` (`C₀ = 2 (K + 1) e²`):
`|blockW_i - exp(u S_i - r P_i)| ≤ 3 exp(-m_i) exp(u S_i - r P_i)`. -/
lemma abs_blockW_sub_exp_of_good (E : ShortEllipticCurve) (B : Finset ℕ)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    {X K u lam : ℝ} (hH : 0 < logLog X) (hK : 1 ≤ K) (hu0 : 0 ≤ u) (huK : u ≤ K)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (r : Fin 2) (j i : ℕ) (χ : ℕ → ℤ) (hχ : ∀ p : ℕ, χ p = 0 ∨ χ p = 1 ∨ χ p = -1)
    (hP : |blockP E B X j i χ| ≤ (blockM (logLog X) i : ℝ) / (2 * (K + 1) * Real.exp 2))
    (hD : blockD E B X i χ ≤ (blockM (logLog X) i : ℝ) / (2 * (K + 1) * Real.exp 2)) :
    |blockW E B X u lam r j i χ -
        Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ)| ≤
      3 * Real.exp (-(blockM (logLog X) i : ℝ)) *
        Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ) := by
  let m := blockM (logLog X) i
  have hm2 : 2 ≤ m := blockM_ge_two hH i
  have hm1 : 1 ≤ m := by omega
  have hDnn := blockD_nonneg E B hcp X i χ hχ
  have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := by fin_cases r <;> norm_num
  have hr1 : (r.1 : ℝ) ≤ 1 := by fin_cases r <;> norm_num
  have hur : |u - (r.1 : ℝ)| ≤ K + 1 := by rw [abs_le]; constructor <;> linarith
  have hul : |-u * lam| ≤ K + 1 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hu0, abs_of_nonneg hlam0]; nlinarith
  have hz1 : |(u - (r.1 : ℝ)) * blockP E B X j i χ| ≤ (m : ℝ) / (2 * Real.exp 2) := by
    rw [abs_mul]
    calc |u - (r.1 : ℝ)| * |blockP E B X j i χ|
        ≤ (K + 1) * ((m : ℝ) / (2 * (K + 1) * Real.exp 2)) :=
          mul_le_mul hur hP (abs_nonneg _) (by linarith)
      _ = (m : ℝ) / (2 * Real.exp 2) := by
          have hK1 : K + 1 ≠ 0 := by linarith
          field_simp [hK1]
  have hz2 : |-u * lam * blockD E B X i χ| ≤ (m : ℝ) / (2 * Real.exp 2) := by
    rw [abs_mul, abs_of_nonneg hDnn]
    calc |-u * lam| * blockD E B X i χ
        ≤ (K + 1) * ((m : ℝ) / (2 * (K + 1) * Real.exp 2)) :=
          mul_le_mul hul hD hDnn (by linarith)
      _ = (m : ℝ) / (2 * Real.exp 2) := by
          have hK1 : K + 1 ≠ 0 := by linarith
          field_simp [hK1]
  have ha := taylorPoly_rel_approx hm1 hz1
  have hb := taylorPoly_rel_approx hm1 hz2
  set a := taylorPoly m ((u - (r.1 : ℝ)) * blockP E B X j i χ)
  set a' := Real.exp ((u - (r.1 : ℝ)) * blockP E B X j i χ)
  set b := taylorPoly m (-u * lam * blockD E B X i χ)
  set b' := Real.exp (-u * lam * blockD E B X i χ)
  have hab_eq : a' * b' = Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ) := by
    dsimp only [a', b']; rw [← Real.exp_add]; congr 1; unfold blockS; ring
  have hW_eq : blockW E B X u lam r j i χ = a * b := rfl
  rw [hW_eq, ← hab_eq]
  have hsplit : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [hsplit]
  have hb_le : |b| ≤ 2 * b' := by
    have htri := abs_sub_abs_le_abs_sub b b'
    have hb'_pos : 0 < b' := Real.exp_pos _
    have hem : Real.exp (-(m : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))
    rw [abs_of_pos hb'_pos] at htri
    nlinarith
  have ha'_pos : 0 < a' := Real.exp_pos _
  have hb'_pos : 0 < b' := Real.exp_pos _
  calc |(a - a') * b + a' * (b - b')|
      ≤ |(a - a') * b| + |a' * (b - b')| := abs_add_le _ _
    _ = |a - a'| * |b| + a' * |b - b'| := by rw [abs_mul, abs_mul, abs_of_pos ha'_pos]
    _ ≤ (Real.exp (-(m : ℝ)) * a') * (2 * b') + a' * (Real.exp (-(m : ℝ)) * b') :=
        add_le_add (mul_le_mul ha hb_le (abs_nonneg b) (by positivity))
          (mul_le_mul_of_nonneg_left hb ha'_pos.le)
    _ = 3 * Real.exp (-(m : ℝ)) * (a' * b') := by ring

/-- Core L¹ approximation between `blockW_i` and `exp(u S_i - r P_i)` for all `1 ≤ i ≤ j ≤ J`:
for `δ ≤ δ₀(E, B, K)` and `X ≥ X₀(δ)`,
`E_r[|W_i - exp(u S_i - r P_i)|] ≤ 6 exp(-m_i) blockZExp_i`. -/
theorem blockW_L1_approx (E : ShortEllipticCurve) (B : Finset ℕ) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    (primes : PrimeSumCitedInput E B) {K : ℝ} (hK : 1 ≤ K) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
          ∀ u lam : ℝ, 0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
          ∀ r : Fin 2,
          let J := blockJ (logLog X) δ
          ∀ j i : ℕ, 1 ≤ i → i ≤ j → j ≤ J →
            let S := primeBlock B X i
            indepExp E r S (fun assign =>
              let χ := extAssign S assign
              |blockW E B X u lam r j i χ -
                Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ)|) ≤
              6 * Real.exp (-(blockM (logLog X) i : ℝ)) * blockZExp E B X u lam r j i := by
  obtain ⟨C_norm, hCn_pos, hasymp⟩ := prefix_expNorm_asymptotic E B h2B hhasse hcp primes hK
  let C₀ : ℝ := 2 * (K + 1) * Real.exp 2
  have hC0_pos : 0 < C₀ := by positivity
  let A_tail : ℝ := 3 * C₀ + (K + 1)
  have hAt_nn : 0 ≤ A_tail := by positivity
  obtain ⟨C_gt, C_1, hCgt_pos, hC1_pos, hexp_mom⟩ :=
    block_unweighted_abs_exp_moment E B h2B hhasse hcp primes hAt_nn
  let c_blk : ℝ := Real.exp (-(2 * C_norm + (K ^ 2 + 1) * Real.log 2))
  have hcblk_pos : 0 < c_blk := Real.exp_pos _
  -- Choose M_min large enough that 2 * C_gt * exp(-2 * M_min) ≤ 3 * c_blk AND 6 * exp(-M_min) ≤ 1/8
  let M_min : ℝ := max 10 (Real.log (1 + 2 * C_gt / c_blk) + 1)
  have hMmin_pos : 0 < M_min := by positivity
  -- Choose δ₀ so that δ₀^(-3/4) ≥ M_min and δ₀ ≤ 1/4
  let δ₀ : ℝ := min (1 / 4) (M_min ^ (-(4 / 3 : ℝ)))
  have hδ0_pos : 0 < δ₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos hMmin_pos _)
  refine ⟨δ₀, hδ0_pos, min_le_left _ _, ?_⟩
  intro δ hδ_pos hδ_le
  -- Choose X₀(δ) large enough that H = logLog X ≥ 240, H^4 ≥ 1/δ (so J ≥ 1), and
  -- 2 * H^3 ≥ (C_1 + K^2 + 1) * H + C_norm + 2
  let H_req : ℝ := max 240 (max (δ ^ (-(1 / 4 : ℝ)) + 1) (C_1 + K ^ 2 + C_norm + 10))
  let X₀ : ℝ := max 16 (Real.exp (Real.exp H_req))
  refine ⟨X₀, le_max_left _ _, ?_⟩
  intro X hX u lam hu0 huK hlam0 hlam1 r J j i hi hij hjJ
  have hX16 : 16 ≤ X := le_trans (le_max_left _ _) hX
  have hH_ge : H_req ≤ logLog X := by
    have h1 : Real.exp (Real.exp H_req) ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp H_req ≤ Real.log X := by
      have := Real.log_le_log (Real.exp_pos _) h1; simpa using this
    have h3 : H_req ≤ Real.log (Real.log X) := by
      have := Real.log_le_log (Real.exp_pos _) h2; simpa using this
    exact h3
  have hH240 : 240 ≤ logLog X := le_trans (le_max_left _ _) hH_ge
  have hH_big : C_1 + K ^ 2 + C_norm + 10 ≤ logLog X :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hH_ge)
  have hthj : blockTheta (logLog X) j ≤ δ := by
    have hJ : blockTheta (logLog X) J ≤ δ := blockTheta_blockJ_le (by linarith) hδ_pos (by omega)
    exact le_trans (blockTheta_mono (by linarith) hjJ) hJ
  have hthi : blockTheta (logLog X) i ≤ δ := le_trans (blockTheta_mono (by linarith) hij) hthj
  have hthj1 : blockTheta (logLog X) j ≤ 1 :=
    le_trans hthj (le_trans hδ_le (le_trans (min_le_left _ _) (by norm_num)))
  -- Lower bound on m_i = blockM H i:
  let m := blockM (logLog X) i
  have hm_ge_th : (blockTheta (logLog X) i) ^ (-(3 / 4 : ℝ)) ≤ (m : ℝ) :=
    blockM_ge_theta_rpow (by linarith) i
  have hm_ge_Mmin : M_min ≤ (m : ℝ) := by
    have h1 : δ₀ ^ (-(3 / 4 : ℝ)) ≤ (blockTheta (logLog X) i) ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (blockTheta_pos (by linarith) i) (le_trans hthi hδ_le) (by norm_num)
    have h2 : M_min ≤ δ₀ ^ (-(3 / 4 : ℝ)) := by
      have hle : δ₀ ≤ M_min ^ (-(4 / 3 : ℝ)) := min_le_right _ _
      have h3 := Real.rpow_le_rpow_of_nonpos hδ0_pos hle (by norm_num : (-(3 / 4 : ℝ)) ≤ 0)
      rw [← Real.rpow_mul hMmin_pos.le] at h3
      have hexp : (-(4 / 3 : ℝ)) * (-(3 / 4 : ℝ)) = 1 := by norm_num
      rw [hexp, Real.rpow_one] at h3; exact h3
    linarith
  -- Pointwise bound on S = primeBlock B X i
  let S := primeBlock B X i
  have hS_gd : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp => primeBlock_good h2B hhasse hp
  have hpt : ∀ assign : S → Fin 3,
      let χ := extAssign S assign
      |blockW E B X u lam r j i χ -
        Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ)| ≤
      3 * Real.exp (-(m : ℝ)) *
        Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ) +
      2 * Real.exp (-(3 * (m : ℝ))) *
        Real.exp (A_tail * (|blockP E B X j i χ| + blockD E B X i χ)) := by
    intro assign
    dsimp only
    let χ := extAssign S assign
    have hχ : ∀ p : ℕ, χ p = 0 ∨ χ p = 1 ∨ χ p = -1 := extAssign_values S assign
    by_cases hgd : |blockP E B X j i χ| ≤ (m : ℝ) / C₀ ∧ blockD E B X i χ ≤ (m : ℝ) / C₀
    · have h1 := abs_blockW_sub_exp_of_good E B hcp (by linarith : 0 < logLog X) hK hu0 huK hlam0 hlam1 r j i χ hχ hgd.1 hgd.2
      linarith [show 0 ≤ 2 * Real.exp (-(3 * (m : ℝ))) *
        Real.exp (A_tail * (|blockP E B X j i χ| + blockD E B X i χ)) by positivity]
    · have hDnn := blockD_nonneg E B hcp X i χ hχ
      have hbad : (m : ℝ) / C₀ < |blockP E B X j i χ| + blockD E B X i χ := by
        rw [not_and_or] at hgd
        rcases hgd with h | h
        · push Not at h; linarith
        · push Not at h; linarith [abs_nonneg (blockP E B X j i χ)]
      have hW_le := blockW_le_exp_abs E B hcp (X := X) hK hu0 huK hlam0 hlam1 r j i χ hχ
      have hexp_le : Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ) ≤
          Real.exp ((K + 1) * (|blockP E B X j i χ| + blockD E B X i χ)) := by
        apply Real.exp_le_exp.mpr
        have heq : u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ =
            (u - (r.1 : ℝ)) * blockP E B X j i χ - u * lam * blockD E B X i χ := by
          unfold blockS; ring
        rw [heq]
        have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := by fin_cases r <;> norm_num
        have hr1 : (r.1 : ℝ) ≤ 1 := by fin_cases r <;> norm_num
        have hur : |u - (r.1 : ℝ)| ≤ K + 1 := by rw [abs_le]; constructor <;> linarith
        have h1 : (u - (r.1 : ℝ)) * blockP E B X j i χ ≤ (K + 1) * |blockP E B X j i χ| :=
          le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hur (abs_nonneg _))
        have h2 : 0 ≤ u * lam * blockD E B X i χ := mul_nonneg (mul_nonneg hu0 hlam0) hDnn
        nlinarith
      have h1_le_exp : 1 ≤ Real.exp (3 * C₀ * (|blockP E B X j i χ| + blockD E B X i χ) - 3 * (m : ℝ)) := by
        apply Real.one_le_exp
        have hmul := mul_le_mul_of_nonneg_left hbad.le (by positivity : 0 ≤ 3 * C₀)
        have hsimp : 3 * C₀ * ((m : ℝ) / C₀) = 3 * (m : ℝ) := by field_simp [hC0_pos.ne']
        linarith
      have hdiff_le :
          |blockW E B X u lam r j i χ -
            Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ)| ≤
          2 * Real.exp ((K + 1) * (|blockP E B X j i χ| + blockD E B X i χ)) := by
        have htri := abs_sub (blockW E B X u lam r j i χ)
          (Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ))
        rw [abs_of_pos (blockW_pos E B X u lam r j i χ), abs_of_pos (Real.exp_pos _)] at htri
        linarith
      have hcomb :
          2 * Real.exp ((K + 1) * (|blockP E B X j i χ| + blockD E B X i χ)) ≤
          2 * Real.exp (-(3 * (m : ℝ))) *
            Real.exp (A_tail * (|blockP E B X j i χ| + blockD E B X i χ)) := by
        calc 2 * Real.exp ((K + 1) * (|blockP E B X j i χ| + blockD E B X i χ))
            ≤ 2 * Real.exp ((K + 1) * (|blockP E B X j i χ| + blockD E B X i χ)) *
                Real.exp (3 * C₀ * (|blockP E B X j i χ| + blockD E B X i χ) - 3 * (m : ℝ)) :=
              le_mul_of_one_le_right (by positivity) h1_le_exp
          _ = 2 * Real.exp (-(3 * (m : ℝ))) *
                Real.exp (A_tail * (|blockP E B X j i χ| + blockD E B X i χ)) := by
              rw [mul_assoc (2 : ℝ), ← Real.exp_add, mul_assoc (2 : ℝ), ← Real.exp_add]
              congr 2; dsimp only [A_tail]; ring
      linarith [show 0 ≤ 3 * Real.exp (-(m : ℝ)) *
        Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ) by positivity]
  have hmono := indepExp_mono E r S hS_gd hpt
  rw [indepExp_add, indepExp_const_mul, indepExp_const_mul, ← blockZExp_eq_indepExp] at hmono
  have hZlo := blockZExp_lower E B h2B hhasse hCn_pos hK hasymp hX16 hH240 hu0 huK hlam0 hlam1 r hi hij hthj1
  have hmom := hexp_mom X hX16 hH240 r j i hi hij hthj1
  -- Show the tail term ≤ 3 * exp(-m) * blockZExp_i for both i = 1 and i > 1
  have htail :
      2 * Real.exp (-(3 * (m : ℝ))) *
        indepExp E r S (fun assign =>
          Real.exp (A_tail * (|blockP E B X j i (extAssign S assign)| + blockD E B X i (extAssign S assign)))) ≤
      3 * Real.exp (-(m : ℝ)) * blockZExp E B X u lam r j i := by
    by_cases hi1 : i = 1
    · rw [if_pos hi1] at hZlo hmom
      have hm1_ge : (logLog X) ^ 3 ≤ (m : ℝ) := by
        subst hi1; exact blockM_one_ge (by linarith)
      have hH_sq : (C_1 + K ^ 2 + C_norm + 10) * logLog X ≤ (logLog X) ^ 2 := by
        nlinarith [hH_big]
      have hH_cube : (C_1 + (K ^ 2 + 1)) * logLog X + C_norm ≤ 2 * (m : ℝ) := by
        have h1 : (logLog X) ^ 2 ≤ (logLog X) ^ 3 := by nlinarith [hH240]
        nlinarith [hH240, hH_big, hCn_pos, hC1_pos]
      calc 2 * Real.exp (-(3 * (m : ℝ))) * _
          ≤ 2 * Real.exp (-(3 * (m : ℝ))) * Real.exp (C_1 * logLog X) :=
            mul_le_mul_of_nonneg_left hmom (by positivity)
        _ = 2 * Real.exp (-(m : ℝ)) * Real.exp (C_1 * logLog X - 2 * (m : ℝ)) := by
            rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ ≤ 3 * Real.exp (-(m : ℝ)) * Real.exp (-(C_norm + (K ^ 2 + 1) * logLog X)) := by
            apply mul_le_mul (by linarith [Real.exp_pos (-(m : ℝ))])
              (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
        _ ≤ 3 * Real.exp (-(m : ℝ)) * blockZExp E B X u lam r j i :=
            mul_le_mul_of_nonneg_left hZlo (by positivity)
    · rw [if_neg hi1] at hZlo hmom
      have h2C_le : 2 * C_gt / c_blk ≤ Real.exp (2 * (m : ℝ)) := by
        have h1 : Real.log (1 + 2 * C_gt / c_blk) ≤ 2 * (m : ℝ) := by
          have := le_trans (le_max_right _ _) hm_ge_Mmin; linarith
        calc 2 * C_gt / c_blk ≤ 1 + 2 * C_gt / c_blk := by linarith
          _ = Real.exp (Real.log (1 + 2 * C_gt / c_blk)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (2 * (m : ℝ)) := Real.exp_le_exp.mpr h1
      have hmul_le : 2 * C_gt * Real.exp (-(2 * (m : ℝ))) ≤ c_blk := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have := (div_le_iff₀ hcblk_pos).mp h2C_le
        linarith
      calc 2 * Real.exp (-(3 * (m : ℝ))) * _
          ≤ 2 * Real.exp (-(3 * (m : ℝ))) * C_gt := mul_le_mul_of_nonneg_left hmom (by positivity)
        _ = Real.exp (-(m : ℝ)) * (2 * C_gt * Real.exp (-(2 * (m : ℝ)))) := by
            have heq : Real.exp (-(3 * (m : ℝ))) = Real.exp (-(m : ℝ)) * Real.exp (-(2 * (m : ℝ))) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [heq]; ring
        _ ≤ Real.exp (-(m : ℝ)) * c_blk := mul_le_mul_of_nonneg_left hmul_le (Real.exp_pos _).le
        _ ≤ 3 * Real.exp (-(m : ℝ)) * blockZExp E B X u lam r j i := by
            have h1 : Real.exp (-(m : ℝ)) * c_blk ≤ Real.exp (-(m : ℝ)) * blockZExp E B X u lam r j i :=
              mul_le_mul_of_nonneg_left hZlo (Real.exp_pos _).le
            linarith [mul_pos (Real.exp_pos (-(m : ℝ))) (blockZExp_pos E B h2B hhasse X u lam r j i)]
  linarith

/-! ## 4. Direct consequences: `blockZ` comparison, Part 1, Part 2, and L¹ weight distance -/

/-- From `E_r[|W_i - E_i|] ≤ ε Z_i^{exp}` with `ε ≤ 1/2`:
1. `|Z_i - Z_i^{exp}| ≤ ε Z_i^{exp}`;
2. `E_r[|W_i / Z_i - E_i / Z_i^{exp}|] ≤ 4 ε`. -/
lemma blockZ_and_norm_L1_of_L1 (E : ShortEllipticCurve) (B : Finset ℕ) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    {X u lam ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (r : Fin 2) (j i : ℕ)
    (hL1 : indepExp E r (primeBlock B X i) (fun assign =>
        let χ := extAssign (primeBlock B X i) assign
        |blockW E B X u lam r j i χ -
          Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ)|) ≤
        ε * blockZExp E B X u lam r j i) :
    |blockZ E B X u lam r j i - blockZExp E B X u lam r j i| ≤
        ε * blockZExp E B X u lam r j i ∧
    indepExp E r (primeBlock B X i) (fun assign =>
        let χ := extAssign (primeBlock B X i) assign
        |blockWNorm E B X u lam r j i χ -
          Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ) /
            blockZExp E B X u lam r j i|) ≤ 4 * ε := by
  let S := primeBlock B X i
  have hS_gd : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp => primeBlock_good h2B hhasse hp
  have hZe_pos : 0 < blockZExp E B X u lam r j i := blockZExp_pos E B h2B hhasse X u lam r j i
  have hZ_pos : 0 < blockZ E B X u lam r j i := blockZ_pos E B h2B hhasse X u lam r j i
  -- Part 1: |Z - Z^exp| ≤ E_r[|W - E|] ≤ ε Z^exp
  have hZdiff : |blockZ E B X u lam r j i - blockZExp E B X u lam r j i| ≤
      ε * blockZExp E B X u lam r j i := by
    have heq : blockZ E B X u lam r j i - blockZExp E B X u lam r j i =
        indepExp E r S (fun assign =>
          let χ := extAssign S assign
          blockW E B X u lam r j i χ -
            Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ)) := by
      rw [blockZExp_eq_indepExp]; unfold blockZ indepExp
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a _; ring
    rw [heq]
    have habs_le : |indepExp E r S (fun assign =>
        let χ := extAssign S assign
        blockW E B X u lam r j i χ -
          Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ))| ≤
        indepExp E r S (fun assign =>
          let χ := extAssign S assign
          |blockW E B X u lam r j i χ -
            Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ)|) :=
      abs_indepExp_le E r S hS_gd _
    exact le_trans habs_le hL1
  -- Part 2: |W/Z - E/Z^exp| ≤ |W - E| / Z + E * |Z^exp - Z| / (Z * Z^exp)
  have hZ_ge : (1 / 2 : ℝ) * blockZExp E B X u lam r j i ≤ blockZ E B X u lam r j i := by
    have := (abs_le.mp hZdiff).1; nlinarith
  have hpt : ∀ assign : S → Fin 3,
      let χ := extAssign S assign
      |blockWNorm E B X u lam r j i χ -
        Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ) /
          blockZExp E B X u lam r j i| ≤
      (blockZ E B X u lam r j i)⁻¹ *
        |blockW E B X u lam r j i χ -
          Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ)| +
      (|blockZ E B X u lam r j i - blockZExp E B X u lam r j i| /
        (blockZ E B X u lam r j i * blockZExp E B X u lam r j i)) *
        Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ) := by
    intro assign; dsimp only
    unfold blockWNorm
    set W := blockW E B X u lam r j i (extAssign S assign)
    set Ep := Real.exp (u * blockS E B X lam j i (extAssign S assign) -
      (r.1 : ℝ) * blockP E B X j i (extAssign S assign))
    set Z := blockZ E B X u lam r j i
    set Ze := blockZExp E B X u lam r j i
    have hsplit : W / Z - Ep / Ze = (W - Ep) / Z + ((Ze - Z) / (Z * Ze)) * Ep := by
      field_simp [hZ_pos.ne', hZe_pos.ne']; ring
    rw [hsplit]
    calc |(W - Ep) / Z + ((Ze - Z) / (Z * Ze)) * Ep|
        ≤ |(W - Ep) / Z| + |((Ze - Z) / (Z * Ze)) * Ep| := abs_add_le _ _
      _ = Z⁻¹ * |W - Ep| + (|Z - Ze| / (Z * Ze)) * Ep := by
          rw [abs_div, abs_mul, abs_div, abs_sub_comm Ze Z, abs_of_pos hZ_pos,
            abs_of_pos (mul_pos hZ_pos hZe_pos), abs_of_pos (Real.exp_pos _), div_eq_inv_mul]
  have hmono := indepExp_mono E r S hS_gd hpt
  rw [indepExp_add, indepExp_const_mul, indepExp_const_mul, ← blockZExp_eq_indepExp] at hmono
  have hinv_le : (blockZ E B X u lam r j i)⁻¹ ≤ 2 / blockZExp E B X u lam r j i := by
    rw [le_div_iff₀ hZe_pos, inv_mul_le_iff₀ hZ_pos]; linarith
  have ht1 : (blockZ E B X u lam r j i)⁻¹ *
      indepExp E r S (fun assign =>
        let χ := extAssign S assign
        |blockW E B X u lam r j i χ -
          Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ)|) ≤ 2 * ε := by
    calc _ ≤ (2 / blockZExp E B X u lam r j i) * (ε * blockZExp E B X u lam r j i) :=
          mul_le_mul hinv_le hL1 (indepExp_nonneg E r S hS_gd fun _ => abs_nonneg _) (by positivity)
      _ = 2 * ε := by field_simp [hZe_pos.ne']
  have ht2 : (|blockZ E B X u lam r j i - blockZExp E B X u lam r j i| /
      (blockZ E B X u lam r j i * blockZExp E B X u lam r j i)) * blockZExp E B X u lam r j i ≤
      2 * ε := by
    have hsimp : (|blockZ E B X u lam r j i - blockZExp E B X u lam r j i| /
        (blockZ E B X u lam r j i * blockZExp E B X u lam r j i)) * blockZExp E B X u lam r j i =
        |blockZ E B X u lam r j i - blockZExp E B X u lam r j i| / blockZ E B X u lam r j i := by
      field_simp [hZ_pos.ne', hZe_pos.ne']
    rw [hsimp, div_le_iff₀ hZ_pos]
    calc |blockZ E B X u lam r j i - blockZExp E B X u lam r j i|
        ≤ ε * blockZExp E B X u lam r j i := hZdiff
      _ = (2 * ε) * ((1 / 2 : ℝ) * blockZExp E B X u lam r j i) := by ring
      _ ≤ (2 * ε) * blockZ E B X u lam r j i := mul_le_mul_of_nonneg_left hZ_ge (by positivity)
  exact ⟨hZdiff, by linarith⟩

/-- Geometric sum bound `∑_{i=1}^n exp(-m_i) ≤ 2 exp(-δ^{-3/4})` for `n ≤ J(H, δ)` and `δ ≤ 1/4`. -/
lemma sum_exp_neg_blockM_le {H δ : ℝ} (hH : 1 ≤ H) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {n : ℕ} (hnJ : n ≤ blockJ H δ) :
    ∑ i ∈ Finset.Icc 1 n, Real.exp (-(blockM H i : ℝ)) ≤ 2 * Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp; positivity
  let J := blockJ H δ
  have hJ1 : 1 ≤ J := by omega
  have h1 : ∀ i ∈ Finset.Icc 1 n,
      Real.exp (-(blockM H i : ℝ)) ≤
        Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) * (Real.exp (-1)) ^ (J - i) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hiJ : i ≤ J := le_trans (Finset.mem_Icc.mp hi).2 hnJ
    have hthJ : blockTheta H J ≤ δ := blockTheta_blockJ_le (by linarith) hδ0 hJ1
    have hth_eq : blockTheta H i = blockTheta H J / (2 : ℝ) ^ (J - i) := by
      unfold blockTheta
      have hsub : J - 1 = (i - 1) + (J - i) := by omega
      rw [hsub, pow_add]
      have h2ne : (2 : ℝ) ^ (J - i) ≠ 0 := by positivity
      field_simp [h2ne]
    have hth_le : blockTheta H i ≤ δ / (2 : ℝ) ^ (J - i) := by
      rw [hth_eq]; exact div_le_div_of_nonneg_right hthJ (by positivity)
    have hrpow : (δ / (2 : ℝ) ^ (J - i)) ^ (-(3 / 4 : ℝ)) ≤ (blockM H i : ℝ) :=
      le_trans (Real.rpow_le_rpow_of_nonpos (blockTheta_pos (by linarith) i) hth_le (by norm_num))
        (blockM_ge_theta_rpow (by linarith) i)
    have hsplit : (δ / (2 : ℝ) ^ (J - i)) ^ (-(3 / 4 : ℝ)) =
        δ ^ (-(3 / 4 : ℝ)) * ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (J - i) := by
      rw [Real.div_rpow hδ0.le (by positivity), ← Real.rpow_natCast (2 : ℝ) (J - i),
        ← Real.rpow_mul (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) (J - i), ← Real.rpow_mul (by norm_num)]
      congr 2; ring
    have h2_34_ge : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by
      have h4 : ((3 / 2 : ℝ)) ^ 4 ≤ ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hpos : 0 ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by positivity
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt hpos (by norm_num : 4 ≠ 0)
      linarith
    -- By Bernoulli: (3/2)^k ≥ 1 + k / 2, and δ^(-3/4) ≥ 4^(3/4) ≥ 2!
    have hδ_ge2 : 2 ≤ δ ^ (-(3 / 4 : ℝ)) := by
      have h1 : (1 / 4 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ δ ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hδ0 hδ1 (by norm_num)
      have h4 : (2 : ℝ) ≤ (1 / 4 : ℝ) ^ (-(3 / 4 : ℝ)) := by
        have hsq : (1 / 4 : ℝ) ^ (-(3 / 4 : ℝ)) = (2 : ℝ) ^ (3 / 2 : ℝ) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
            show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
            ← Real.rpow_mul (by norm_num)]; norm_num
        rw [hsq]
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 3 / 2)
        simpa using this
      linarith
    have hbern : ∀ k : ℕ, 1 + (k : ℝ) / 2 ≤ ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ]
          have hstep : (1 + (k : ℝ) / 2) * (3 / 2 : ℝ) ≤ ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ k * (2 : ℝ) ^ (3 / 4 : ℝ) :=
            mul_le_mul ih h2_34_ge (by norm_num) (by positivity)
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hm_lin : δ ^ (-(3 / 4 : ℝ)) + ((J - i : ℕ) : ℝ) ≤ (blockM H i : ℝ) := by
      have hb := hbern (J - i)
      have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ δ ^ (-(3 / 4 : ℝ)))
      rw [hsplit] at hrpow
      nlinarith [Nat.cast_nonneg (α := ℝ) (J - i)]
    calc Real.exp (-(blockM H i : ℝ))
        ≤ Real.exp (-(δ ^ (-(3 / 4 : ℝ)) + ((J - i : ℕ) : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) * Real.exp (((J - i : ℕ) : ℝ) * (-1)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) * (Real.exp (-1)) ^ (J - i) := by
          rw [Real.exp_nat_mul]
  -- Sum the geometric series!
  calc ∑ i ∈ Finset.Icc 1 n, Real.exp (-(blockM H i : ℝ))
      ≤ ∑ i ∈ Finset.Icc 1 n, Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) * (Real.exp (-1)) ^ (J - i) :=
        Finset.sum_le_sum h1
    _ = Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) * ∑ i ∈ Finset.Icc 1 n, (Real.exp (-1)) ^ (J - i) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        -- Map i ↦ J - i injectively into range (J + 1)
        have hinj : Set.InjOn (fun i : ℕ => J - i) (Finset.Icc 1 n : Set ℕ) := by
          intro a ha b hb hab
          dsimp only at hab
          have haJ : a ≤ J := le_trans (Finset.mem_Icc.mp ha).2 hnJ
          have hbJ : b ≤ J := le_trans (Finset.mem_Icc.mp hb).2 hnJ
          omega
        have himg : (Finset.Icc 1 n).image (fun i => J - i) ⊆ Finset.range (J + 1) := by
          intro k hk; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
          have hiJ : i ≤ J := le_trans (Finset.mem_Icc.mp hi).2 hnJ
          exact Finset.mem_range.mpr (by omega)
        have hsum_img : ∑ i ∈ Finset.Icc 1 n, (Real.exp (-1)) ^ (J - i) =
            ∑ k ∈ (Finset.Icc 1 n).image (fun i => J - i), (Real.exp (-1)) ^ k :=
          (Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)).symm
        rw [hsum_img]
        calc ∑ k ∈ (Finset.Icc 1 n).image (fun i => J - i), (Real.exp (-1)) ^ k
            ≤ ∑ k ∈ Finset.range (J + 1), (Real.exp (-1)) ^ k :=
              Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
          _ = ((Real.exp (-1)) ^ (J + 1) - 1) / (Real.exp (-1) - 1) :=
              geom_sum_eq (ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))) (J + 1)
          _ = (1 - (Real.exp (-1)) ^ (J + 1)) / (1 - Real.exp (-1)) := by
              rw [← neg_div_neg_eq]; ring_nf
          _ ≤ 1 / (1 - Real.exp (-1)) :=
              div_le_div_of_nonneg_right
                (by linarith [pow_nonneg (Real.exp_pos (-1)).le (J + 1)])
                (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)])
          _ ≤ 2 := by
              have he1 : Real.exp (-1) ≤ 1 / 2 := by
                rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
                linarith [Real.add_one_le_exp (1 : ℝ)]
              rw [div_le_iff₀ (by linarith)]; linarith
    _ = 2 * Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) := by ring

/-- **Lemma 4.1 Part 1 (prefix normalizer bounds)** and **Part 2 (unweighted and tilted exponential moment bounds)**,
bundled with the L¹ weight approximation L¹ normalized weight approximation for Parts 3–4. -/
theorem lem_4_1_parts_1_2 (E : ShortEllipticCurve) (B : Finset ℕ) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    (primes : PrimeSumCitedInput E B) {K : ℝ} (hK : 1 ≤ K) :
    ∃ (δ₀ cZ CZ : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧ 0 < cZ ∧ cZ ≤ CZ ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
          ∀ u lam : ℝ, 0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
          ∀ r : Fin 2,
          let J := blockJ (logLog X) δ
          (∀ j n : ℕ, 1 ≤ n → n ≤ j → j ≤ J →
            cZ * Real.exp (blockH X n * Psi E lam u) ≤
              ∏ i ∈ Finset.Icc 1 n, blockZ E B X u lam r j i ∧
            ∏ i ∈ Finset.Icc 1 n, blockZ E B X u lam r j i ≤
              CZ * Real.exp (blockH X n * Psi E lam u)) ∧
          (∀ j i : ℕ, 1 ≤ i → i ≤ j → j ≤ J →
            indepExp E r (primeBlock B X i) (fun assign =>
              let χ := extAssign (primeBlock B X i) assign
              |blockWNorm E B X u lam r j i χ -
                Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ) /
                  blockZExp E B X u lam r j i|) ≤
              24 * Real.exp (-(blockM (logLog X) i : ℝ)))) ∧
      (∀ A : ℝ, 0 < A → ∃ C_A : ℝ, 0 < C_A ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
          ∀ u lam : ℝ, 0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
          ∀ r : Fin 2,
          let J := blockJ (logLog X) δ
          ∀ j i : ℕ, 1 ≤ i → i ≤ j → j ≤ J →
            let S := primeBlock B X i
            let expMom : ℝ := indepExp E r S (fun assign =>
              let χ := extAssign S assign
              Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)))
            let tiltMom : ℝ := indepExp E r S (fun assign =>
              let χ := extAssign S assign
              blockWNorm E B X u lam r j i χ *
                Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)))
            if i = 1 then
              expMom ≤ Real.exp (C_A * logLog X) ∧ tiltMom ≤ Real.exp (C_A * logLog X)
            else
              expMom ≤ C_A ∧ tiltMom ≤ C_A) := by
  obtain ⟨C_norm, hCn_pos, hasymp⟩ := prefix_expNorm_asymptotic E B h2B hhasse hcp primes hK
  obtain ⟨δ₁, hδ1_pos, hδ1_le, hL1_all⟩ := blockW_L1_approx E B h2B hhasse hcp primes hK
  -- Ensure δ₀ ≤ δ₁ and 24 * exp(-δ₀^(-3/4)) ≤ 1/2 (e.g., δ₀^(-3/4) ≥ 6, i.e., δ₀ ≤ 6^(-4/3))
  let δ₀ : ℝ := min δ₁ ((6 : ℝ) ^ (-(4 / 3 : ℝ)))
  have hδ0_pos : 0 < δ₀ := lt_min hδ1_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hδ0_le14 : δ₀ ≤ 1 / 4 := le_trans (min_le_left _ _) hδ1_le
  let cZ : ℝ := Real.exp (-(C_norm + 1))
  let CZ : ℝ := Real.exp (C_norm + 1)
  have hcZ_pos : 0 < cZ := Real.exp_pos _
  have hcZ_le : cZ ≤ CZ := Real.exp_le_exp.mpr (by linarith)
  -- Helper: for δ ≤ δ₀, 6 * exp(-δ^(-3/4)) ≤ 1/24
  have hδ_exp : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → 24 * Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) ≤ 1 := by
    intro δ hδ_pos hδ_le
    have h6 : 6 ≤ δ ^ (-(3 / 4 : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hδ_pos (le_trans hδ_le (min_le_right _ _)) (by norm_num : (-(3 / 4 : ℝ)) ≤ 0)
      rw [← Real.rpow_mul (by norm_num)] at h1
      have : (-(4 / 3 : ℝ)) * (-(3 / 4 : ℝ)) = 1 := by norm_num
      rw [this, Real.rpow_one] at h1; exact h1
    have h24 : (24 : ℝ) ≤ Real.exp 6 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact le_trans h24 (Real.exp_le_exp.mpr h6)
  refine ⟨δ₀, cZ, CZ, hδ0_pos, hδ0_le14, hcZ_pos, hcZ_le, ?_, ?_⟩
  · -- Part 1 + L¹ weight distance
    intro δ hδ_pos hδ_le
    obtain ⟨X₁, hX1_16, hL1⟩ := hL1_all δ hδ_pos (le_trans hδ_le (min_le_left _ _))
    let X₀ : ℝ := max X₁ (Real.exp (Real.exp 240))
    refine ⟨X₀, le_trans hX1_16 (le_max_left _ _), ?_⟩
    intro X hX u lam hu0 huK hlam0 hlam1 r J
    have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
    have hX16 : 16 ≤ X := le_trans hX1_16 hX1
    have hH240 : 240 ≤ logLog X := by
      have h1 : Real.exp (Real.exp 240) ≤ X := le_trans (le_max_right _ _) hX
      have h2 : Real.exp 240 ≤ Real.log X := by
        have := Real.log_le_log (Real.exp_pos _) h1; simpa using this
      have := Real.log_le_log (Real.exp_pos _) h2; simpa [logLog] using this
    have hstep : ∀ j i : ℕ, 1 ≤ i → i ≤ j → j ≤ J →
        |blockZ E B X u lam r j i - blockZExp E B X u lam r j i| ≤
          6 * Real.exp (-(blockM (logLog X) i : ℝ)) * blockZExp E B X u lam r j i ∧
        indepExp E r (primeBlock B X i) (fun assign =>
          let χ := extAssign (primeBlock B X i) assign
          |blockWNorm E B X u lam r j i χ -
            Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ) /
              blockZExp E B X u lam r j i|) ≤
          24 * Real.exp (-(blockM (logLog X) i : ℝ)) := by
      intro j i hi hij hjJ
      have h6_le : 6 * Real.exp (-(blockM (logLog X) i : ℝ)) ≤ 1 / 2 := by
        have hth : blockTheta (logLog X) i ≤ δ :=
          le_trans (blockTheta_mono (by linarith) (le_trans hij hjJ))
            (blockTheta_blockJ_le (by linarith) hδ_pos (by omega))
        have hm : δ ^ (-(3 / 4 : ℝ)) ≤ (blockM (logLog X) i : ℝ) :=
          le_trans (Real.rpow_le_rpow_of_nonpos (blockTheta_pos (by linarith) i) hth (by norm_num))
            (blockM_ge_theta_rpow (by linarith) i)
        have h24 := hδ_exp δ hδ_pos hδ_le
        have hexp := Real.exp_le_exp.mpr (neg_le_neg hm)
        linarith
      have hres := blockZ_and_norm_L1_of_L1 E B h2B hhasse (by positivity) h6_le r j i
        (hL1 X hX1 u lam hu0 huK hlam0 hlam1 r j i hi hij hjJ)
      exact ⟨hres.1, by linarith [hres.2]⟩
    refine ⟨?_, fun j i hi hij hjJ => (hstep j i hi hij hjJ).2⟩
    intro j n hn hnj hjJ
    -- Compare ∏_{i=1}^n blockZ_i with ∏_{i=1}^n blockZExp_i via log
    have hlog_ratio :
        |Real.log (∏ i ∈ Finset.Icc 1 n, blockZ E B X u lam r j i) -
         Real.log (∏ i ∈ Finset.Icc 1 n, blockZExp E B X u lam r j i)| ≤ 1 := by
      rw [Real.log_prod (fun i _ => (blockZ_pos E B h2B hhasse X u lam r j i).ne'),
          Real.log_prod (fun i _ => (blockZExp_pos E B h2B hhasse X u lam r j i).ne'),
          ← Finset.sum_sub_distrib]
      have hterm : ∀ i ∈ Finset.Icc 1 n,
          |Real.log (blockZ E B X u lam r j i) - Real.log (blockZExp E B X u lam r j i)| ≤
            12 * Real.exp (-(blockM (logLog X) i : ℝ)) := by
        intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hij : i ≤ j := le_trans (Finset.mem_Icc.mp hi).2 hnj
        have hZe_pos := blockZExp_pos E B h2B hhasse X u lam r j i
        have hZ_pos := blockZ_pos E B h2B hhasse X u lam r j i
        have hdiff := (hstep j i hi1 hij hjJ).1
        let y : ℝ := blockZ E B X u lam r j i / blockZExp E B X u lam r j i - 1
        have hy_abs : |y| ≤ 6 * Real.exp (-(blockM (logLog X) i : ℝ)) := by
          have heq : y = (blockZ E B X u lam r j i - blockZExp E B X u lam r j i) /
              blockZExp E B X u lam r j i := by dsimp only [y]; field_simp [hZe_pos.ne']
          rw [heq, abs_div, abs_of_pos hZe_pos, div_le_iff₀ hZe_pos]; exact hdiff
        have hy_half : |y| ≤ 1 / 2 := by
          have hth : blockTheta (logLog X) i ≤ δ :=
            le_trans (blockTheta_mono (by linarith) (le_trans hij hjJ))
              (blockTheta_blockJ_le (by linarith) hδ_pos (by omega))
          have hm : δ ^ (-(3 / 4 : ℝ)) ≤ (blockM (logLog X) i : ℝ) :=
            le_trans (Real.rpow_le_rpow_of_nonpos (blockTheta_pos (by linarith) i) hth (by norm_num))
              (blockM_ge_theta_rpow (by linarith) i)
          have h24 := hδ_exp δ hδ_pos hδ_le
          have hexp := Real.exp_le_exp.mpr (neg_le_neg hm)
          linarith
        have hlog_eq : Real.log (blockZ E B X u lam r j i) - Real.log (blockZExp E B X u lam r j i) =
            Real.log (1 + y) := by
          rw [← Real.log_div hZ_pos.ne' hZe_pos.ne']; congr 1; dsimp only [y]; ring
        rw [hlog_eq]
        have hly := abs_log_one_add_sub_le hy_half
        have htri := abs_sub_abs_le_abs_sub (Real.log (1 + y)) y
        have hy2 : 2 * y ^ 2 ≤ |y| := by
          rw [← sq_abs y]; nlinarith [abs_nonneg y]
        linarith
      calc |∑ i ∈ Finset.Icc 1 n, (Real.log (blockZ E B X u lam r j i) - Real.log (blockZExp E B X u lam r j i))|
          ≤ ∑ i ∈ Finset.Icc 1 n, |Real.log (blockZ E B X u lam r j i) - Real.log (blockZExp E B X u lam r j i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.Icc 1 n, 12 * Real.exp (-(blockM (logLog X) i : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = 12 * ∑ i ∈ Finset.Icc 1 n, Real.exp (-(blockM (logLog X) i : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ 12 * (2 * Real.exp (-(δ ^ (-(3 / 4 : ℝ))))) :=
            mul_le_mul_of_nonneg_left
              (sum_exp_neg_blockM_le (by linarith) hδ_pos (le_trans hδ_le hδ0_le14) (le_trans hnj hjJ))
              (by norm_num)
        _ = 24 * Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) := by ring
        _ ≤ 1 := hδ_exp δ hδ_pos hδ_le
    -- Combine with prefix_expNorm_asymptotic!
    have hxn : 3 ≤ blockX X n := blockX_ge_three hX16 hH240 hn
    have hxn_le : blockX X n ≤ blockX X j := blockX_mono hX16 hnj
    have has := hasymp (blockX X n) (blockX X j) u lam hxn hxn_le hu0 huK hlam0 hlam1 r
    rw [← prod_blockZExp_eq_prefix E B hX16 hH240 u lam r j n] at has
    have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 n, blockZ E B X u lam r j i :=
      Finset.prod_pos fun i _ => blockZ_pos E B h2B hhasse X u lam r j i
    have hlog_tot :
        |Real.log (∏ i ∈ Finset.Icc 1 n, blockZ E B X u lam r j i) - blockH X n * Psi E lam u| ≤
          C_norm + 1 := by
      have htri := abs_add_le
        (Real.log (∏ i ∈ Finset.Icc 1 n, blockZ E B X u lam r j i) -
         Real.log (∏ i ∈ Finset.Icc 1 n, blockZExp E B X u lam r j i))
        (Real.log (∏ i ∈ Finset.Icc 1 n, blockZExp E B X u lam r j i) - blockH X n * Psi E lam u)
      have heq :
          (Real.log (∏ i ∈ Finset.Icc 1 n, blockZ E B X u lam r j i) -
           Real.log (∏ i ∈ Finset.Icc 1 n, blockZExp E B X u lam r j i)) +
          (Real.log (∏ i ∈ Finset.Icc 1 n, blockZExp E B X u lam r j i) - blockH X n * Psi E lam u) =
          Real.log (∏ i ∈ Finset.Icc 1 n, blockZ E B X u lam r j i) - blockH X n * Psi E lam u := by ring
      rw [heq] at htri
      unfold blockH logLog at htri ⊢; linarith
    constructor
    · have h1 := (abs_le.mp hlog_tot).1
      calc cZ * Real.exp (blockH X n * Psi E lam u)
          = Real.exp (-(C_norm + 1) + blockH X n * Psi E lam u) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (Real.log (∏ i ∈ Finset.Icc 1 n, blockZ E B X u lam r j i)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = ∏ i ∈ Finset.Icc 1 n, blockZ E B X u lam r j i := Real.exp_log hprod_pos
    · have h2 := (abs_le.mp hlog_tot).2
      calc ∏ i ∈ Finset.Icc 1 n, blockZ E B X u lam r j i
          = Real.exp (Real.log (∏ i ∈ Finset.Icc 1 n, blockZ E B X u lam r j i)) :=
            (Real.exp_log hprod_pos).symm
        _ ≤ Real.exp ((C_norm + 1) + blockH X n * Psi E lam u) := Real.exp_le_exp.mpr (by linarith)
        _ = CZ * Real.exp (blockH X n * Psi E lam u) := Real.exp_add _ _
  · -- Part 2: unweighted & tilted exponential moments
    intro A hA
    obtain ⟨C_gt1, C_1a, hCgt1_pos, hC1a_pos, hmom1⟩ :=
      block_unweighted_abs_exp_moment E B h2B hhasse hcp primes hA.le
    obtain ⟨C_gt2, C_1b, hCgt2_pos, hC1b_pos, hmom2⟩ :=
      block_unweighted_abs_exp_moment E B h2B hhasse hcp primes (show 0 ≤ A + (K + 1) by linarith)
    let c_blk : ℝ := Real.exp (-(2 * C_norm + (K ^ 2 + 1) * Real.log 2))
    have hcblk_pos : 0 < c_blk := Real.exp_pos _
    let C_A : ℝ := max (max C_gt1 (2 * C_gt2 / c_blk)) (max C_1a (C_1b + C_norm + (K ^ 2 + 1) + 2))
    refine ⟨C_A, by positivity, ?_⟩
    intro δ hδ_pos hδ_le
    obtain ⟨X₁, hX1_16, hL1⟩ := hL1_all δ hδ_pos (le_trans hδ_le (min_le_left _ _))
    let X₀ : ℝ := max X₁ (Real.exp (Real.exp 240))
    refine ⟨X₀, le_trans hX1_16 (le_max_left _ _), ?_⟩
    intro X hX u lam hu0 huK hlam0 hlam1 r J j i hi hij hjJ
    have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
    have hX16 : 16 ≤ X := le_trans hX1_16 hX1
    have hH240 : 240 ≤ logLog X := by
      have h1 : Real.exp (Real.exp 240) ≤ X := le_trans (le_max_right _ _) hX
      have h2 : Real.exp 240 ≤ Real.log X := by
        have := Real.log_le_log (Real.exp_pos _) h1; simpa using this
      have := Real.log_le_log (Real.exp_pos _) h2; simpa [logLog] using this
    have hthj1 : blockTheta (logLog X) j ≤ 1 :=
      le_trans (blockTheta_mono (by linarith) hjJ)
        (le_trans (blockTheta_blockJ_le (by linarith) hδ_pos (by omega))
          (le_trans hδ_le (le_trans hδ0_le14 (by norm_num))))
    -- Lower bound Z_i ≥ (1/2) Z_i^exp
    have h6_le : 6 * Real.exp (-(blockM (logLog X) i : ℝ)) ≤ 1 / 2 := by
      have hth : blockTheta (logLog X) i ≤ δ :=
        le_trans (blockTheta_mono (by linarith) (le_trans hij hjJ))
          (blockTheta_blockJ_le (by linarith) hδ_pos (by omega))
      have hm : δ ^ (-(3 / 4 : ℝ)) ≤ (blockM (logLog X) i : ℝ) :=
        le_trans (Real.rpow_le_rpow_of_nonpos (blockTheta_pos (by linarith) i) hth (by norm_num))
          (blockM_ge_theta_rpow (by linarith) i)
      have h24 := hδ_exp δ hδ_pos hδ_le
      have hexp := Real.exp_le_exp.mpr (neg_le_neg hm)
      linarith
    have hZdiff := (blockZ_and_norm_L1_of_L1 E B h2B hhasse (by positivity) h6_le r j i
      (hL1 X hX1 u lam hu0 huK hlam0 hlam1 r j i hi hij hjJ)).1
    have hZ_ge : (1 / 2 : ℝ) * blockZExp E B X u lam r j i ≤ blockZ E B X u lam r j i := by
      have := (abs_le.mp hZdiff).1; nlinarith [blockZExp_pos E B h2B hhasse X u lam r j i]
    have hZlo := blockZExp_lower E B h2B hhasse hCn_pos hK hasymp hX16 hH240 hu0 huK hlam0 hlam1 r hi hij hthj1
    -- Bound E_r[W_i * exp(A(|P_i|+D_i))] ≤ E_r[exp((A + K + 1)(|P_i|+D_i))]
    let S := primeBlock B X i
    have hS_gd : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp => primeBlock_good h2B hhasse hp
    have htilt_num :
        indepExp E r S (fun assign =>
          let χ := extAssign S assign
          blockWNorm E B X u lam r j i χ *
            Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ))) ≤
        (blockZ E B X u lam r j i)⁻¹ *
          indepExp E r S (fun assign =>
            let χ := extAssign S assign
            Real.exp ((A + (K + 1)) * (|blockP E B X j i χ| + blockD E B X i χ))) := by
      have hZ_pos := blockZ_pos E B h2B hhasse X u lam r j i
      rw [← indepExp_const_mul]
      apply indepExp_mono E r S hS_gd
      intro assign; dsimp only
      let χ := extAssign S assign
      have hχ : ∀ p : ℕ, χ p = 0 ∨ χ p = 1 ∨ χ p = -1 := extAssign_values S assign
      unfold blockWNorm
      rw [div_eq_inv_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hZ_pos.le)
      calc blockW E B X u lam r j i χ * Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ))
          ≤ Real.exp ((K + 1) * (|blockP E B X j i χ| + blockD E B X i χ)) *
              Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)) :=
            mul_le_mul_of_nonneg_right (blockW_le_exp_abs E B hcp hK hu0 huK hlam0 hlam1 r j i χ hχ)
              (Real.exp_pos _).le
        _ = Real.exp ((A + (K + 1)) * (|blockP E B X j i χ| + blockD E B X i χ)) := by
            rw [← Real.exp_add]; congr 1; ring
    have hm1 := hmom1 X hX16 hH240 r j i hi hij hthj1
    have hm2 := hmom2 X hX16 hH240 r j i hi hij hthj1
    by_cases hi1 : i = 1
    · rw [if_pos hi1] at hZlo hm1 hm2 ⊢
      have hC1a_le : C_1a ≤ C_A := le_trans (le_max_left _ _) (le_max_right _ _)
      have hC1b_le : C_1b + C_norm + (K ^ 2 + 1) + 2 ≤ C_A :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      refine ⟨le_trans hm1 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC1a_le (by linarith))), ?_⟩
      have hZ_ge1 : (1 / 2 : ℝ) * Real.exp (-(C_norm + (K ^ 2 + 1) * logLog X)) ≤
          blockZ E B X u lam r j i := by linarith
      have hinv : (blockZ E B X u lam r j i)⁻¹ ≤ 2 * Real.exp (C_norm + (K ^ 2 + 1) * logLog X) := by
        rw [inv_le_comm₀ (blockZ_pos E B h2B hhasse X u lam r j i) (by positivity)]
        rw [mul_inv, ← Real.exp_neg]; linarith
      have h2_le_e : (2 : ℝ) ≤ Real.exp (logLog X) := by linarith [Real.add_one_le_exp (logLog X)]
      calc _ ≤ (2 * Real.exp (C_norm + (K ^ 2 + 1) * logLog X)) * Real.exp (C_1b * logLog X) :=
            le_trans htilt_num (mul_le_mul hinv hm2
              (indepExp_nonneg E r S hS_gd fun _ => (Real.exp_pos _).le)
              (by positivity))
        _ ≤ Real.exp (logLog X) * Real.exp (C_norm + (K ^ 2 + 1) * logLog X) * Real.exp (C_1b * logLog X) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2_le_e (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (logLog X + (C_norm + (K ^ 2 + 1) * logLog X) + C_1b * logLog X) := by
            rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp (C_A * logLog X) := by
            apply Real.exp_le_exp.mpr
            have hCn_mul : C_norm * 1 ≤ C_norm * logLog X := mul_le_mul_of_nonneg_left (by linarith) hCn_pos.le
            nlinarith
    · rw [if_neg hi1] at hZlo hm1 hm2 ⊢
      have hCgt1_le : C_gt1 ≤ C_A := le_trans (le_max_left _ _) (le_max_left _ _)
      have hCgt2_le : 2 * C_gt2 / c_blk ≤ C_A := le_trans (le_max_right _ _) (le_max_left _ _)
      refine ⟨le_trans hm1 hCgt1_le, ?_⟩
      have hZ_ge2 : (1 / 2 : ℝ) * c_blk ≤ blockZ E B X u lam r j i := by linarith
      have hinv : (blockZ E B X u lam r j i)⁻¹ ≤ 2 / c_blk := by
        rw [inv_le_comm₀ (blockZ_pos E B h2B hhasse X u lam r j i) (by positivity)]
        rw [inv_div]; linarith
      calc _ ≤ (2 / c_blk) * C_gt2 :=
            le_trans htilt_num (mul_le_mul hinv hm2
              (indepExp_nonneg E r S hS_gd fun _ => (Real.exp_pos _).le)
              (by positivity))
        _ = 2 * C_gt2 / c_blk := by ring
        _ ≤ C_A := hCgt2_le

end ShaTwistTails.Proofs
