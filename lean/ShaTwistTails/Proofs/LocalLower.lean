/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.BlockWeights
public import ShaTwistTails.Proofs.Blocks
public import ShaTwistTails.Proofs.LocalCut
public import ShaTwistTails.Proofs.LocalizedTransfer
public import ShaTwistTails.Proofs.Prop31
public import ShaTwistTails.Proofs.PsiCalculus
public import ShaTwistTails.Proofs.TaylorBlock

/-!
# Section 6.2: Lower local moment and upper-tail estimates

Proves:
1. `window_good_lower`: the Paley–Zygmund / two-measure window lower bound on
   `G_J ∩ {|S_J - z| ≤ W}` with `R = L_d e^{-P_J} ≥ c'` (hence `L_d > 0` and `Y ≥ T - C_6`);
2. `local_tail_lower`: the lower bound in `\eqref{eq:localtail}` uniformly for
   `c₀ / √H ≤ u ≤ K` and `|q| ≤ Q_bd`;
3. `local_moment_lower`: the lower bound in `\eqref{eq:localmom}` for `0 ≤ u ≤ K`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace ShaTwistTails.Proofs

/-! ## 1. Elementary helper: covering `[-W, W]` by unit intervals & `|PsiDeriv|` bound -/

lemma abs_PsiDeriv_le (E : ShortEllipticCurve) {K u lam : ℝ} (hK : 1 ≤ K)
    (hu0 : 0 ≤ u) (huK : u ≤ K) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    |PsiDeriv E lam u| ≤ K + 4 := by
  obtain ⟨hd1, hd2, hd4, hdsum⟩ := galoisDensity_props_proof E
  unfold PsiDeriv
  have h1 : |u - 1 / 2| ≤ K + 1 := by rw [abs_le]; constructor <;> linarith
  have hlog2 : 0 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 :=
    ⟨Real.log_nonneg (by norm_num), by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa using Real.log_le_log (by norm_num) this⟩
  have hlog4 : 0 ≤ Real.log 4 ∧ Real.log 4 ≤ 2 :=
    ⟨Real.log_nonneg (by norm_num), by
      have : (4 : ℝ) ≤ Real.exp 2 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
      simpa using Real.log_le_log (by norm_num) this⟩
  have hr2 : (2 : ℝ) ^ (-lam * u) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
  have hr4 : (4 : ℝ) ^ (-lam * u) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
  have hr2_nn : 0 ≤ (2 : ℝ) ^ (-lam * u) := Real.rpow_nonneg (by norm_num) _
  have hr4_nn : 0 ≤ (4 : ℝ) ^ (-lam * u) := Real.rpow_nonneg (by norm_num) _
  have hsum_nn : 0 ≤ E.galoisDensity 1 * Real.log 1 * (1 : ℝ) ^ (-lam * u) +
      E.galoisDensity 2 * Real.log 2 * (2 : ℝ) ^ (-lam * u) +
      E.galoisDensity 4 * Real.log 4 * (4 : ℝ) ^ (-lam * u) := by
    rw [Real.log_one]; positivity
  have hsum_le : E.galoisDensity 1 * Real.log 1 * (1 : ℝ) ^ (-lam * u) +
      E.galoisDensity 2 * Real.log 2 * (2 : ℝ) ^ (-lam * u) +
      E.galoisDensity 4 * Real.log 4 * (4 : ℝ) ^ (-lam * u) ≤ 2 := by
    rw [Real.log_one, mul_zero, zero_mul, zero_add]
    have m2 : E.galoisDensity 2 * Real.log 2 * (2 : ℝ) ^ (-lam * u) ≤ E.galoisDensity 2 * 2 := by
      calc _ ≤ E.galoisDensity 2 * 1 * 1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hlog2.2 hd2) hr2 hr2_nn (by linarith)
        _ ≤ E.galoisDensity 2 * 2 := by linarith
    have m4 : E.galoisDensity 4 * Real.log 4 * (4 : ℝ) ^ (-lam * u) ≤ E.galoisDensity 4 * 2 := by
      calc _ ≤ E.galoisDensity 4 * 2 * 1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hlog4.2 hd4.le) hr4 hr4_nn (by linarith)
        _ = E.galoisDensity 4 * 2 := by ring
    linarith
  have hlam_sum : |lam * (E.galoisDensity 1 * Real.log 1 * (1 : ℝ) ^ (-lam * u) +
      E.galoisDensity 2 * Real.log 2 * (2 : ℝ) ^ (-lam * u) +
      E.galoisDensity 4 * Real.log 4 * (4 : ℝ) ^ (-lam * u))| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg hlam0, abs_of_nonneg hsum_nn]
    nlinarith
  have htri := abs_sub (u - 1 / 2)
    (lam * (E.galoisDensity 1 * Real.log 1 * (1 : ℝ) ^ (-lam * u) +
      E.galoisDensity 2 * Real.log 2 * (2 : ℝ) ^ (-lam * u) +
      E.galoisDensity 4 * Real.log 4 * (4 : ℝ) ^ (-lam * u)))
  linarith

/-- Any `t` with `|t - z| ≤ W` (`W ≥ 1`) lies in at least one unit interval
`|t - (z - W + 2 k + 1)| ≤ 1` for `k ∈ Finset.range (⌈W⌉₊ + 1)`. -/
lemma mem_unit_cover_of_abs_sub_le {t z W : ℝ} (hW : 1 ≤ W) (ht : |t - z| ≤ W) :
    ∃ k ∈ Finset.range (⌈W⌉₊ + 1), |t - (z - W + 2 * (k : ℝ) + 1)| ≤ 1 := by
  have hlo : z - W ≤ t := by linarith [(abs_le.mp ht).1]
  have hhi : t ≤ z + W := by linarith [(abs_le.mp ht).2]
  let k : ℕ := ⌊(t - (z - W)) / 2⌋₊
  have hk_nn : 0 ≤ (t - (z - W)) / 2 := by linarith
  have hk_le_W : (t - (z - W)) / 2 ≤ W := by linarith
  have hk_mem : k ∈ Finset.range (⌈W⌉₊ + 1) := by
    rw [Finset.mem_range]
    have h1 : k ≤ ⌊W⌋₊ := Nat.floor_mono hk_le_W
    have h2 : ⌊W⌋₊ ≤ ⌈W⌉₊ := Nat.floor_le_ceil W
    omega
  refine ⟨k, hk_mem, ?_⟩
  have hfl1 : (k : ℝ) ≤ (t - (z - W)) / 2 := Nat.floor_le hk_nn
  have hfl2 : (t - (z - W)) / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [abs_le]; constructor <;> linarith

/-! ## 2. Core Paley–Zygmund window lower bound (`window_good_lower`) -/

set_option maxHeartbeats 800000 in
/-- Core Section 6.2 window lemma: for fixed `K ≥ 1` and `C₁ > 0`, there exist `δ ∈ (0, 1/4]`,
`W ≥ 1`, `c'' > 0`, `C_6 ≥ 1`, and `X₀ ≥ 16` such that for all `X ≥ X₀`, `0 ≤ u ≤ K`,
`0 ≤ lam ≤ 1`, and any window center `z` with `|z - H_J Ψ_λ'(u)| ≤ C₁ √H`:
`progAvg 0 (if 0 < Lval d ∧ |T d - z| ≤ W ∧ T d - C_6 ≤ Y d then exp(u T d) else 0) ≥ c'' exp(H_J Ψ_λ(u)) / √H`. -/
theorem window_good_lower (E : ShortEllipticCurve) (B : Finset ℕ)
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
    {K C₁ : ℝ} (hK : 1 ≤ K) (hC1 : 0 < C₁) :
    ∃ (δ W c'' C_6 X₀ : ℝ),
      0 < δ ∧ δ ≤ 1 / 4 ∧ 1 ≤ W ∧ 0 < c'' ∧ 1 ≤ C_6 ∧ 16 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        let H := logLog X
        let J := blockJ H δ
        240 ≤ H ∧ 1 ≤ J ∧ H ^ (-4 : ℤ) ≤ δ ∧
        ∀ u lam : ℝ, 0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
        ∀ z : ℝ, |z - blockH X J * PsiDeriv E lam u| ≤ C₁ * Real.sqrt H →
          progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
            let T := prefixS E B X lam J J (chiQuad d)
            let Y := Real.log (Lval d) - lam * D_sum E B d
            if 0 < Lval d ∧ |T - z| ≤ W ∧ T - C_6 ≤ Y then
              Real.exp (u * T)
            else 0) ≥
          c'' * Real.exp (blockH X J * Psi E lam u) / Real.sqrt H := by
  -- Extract Lemma 5.1, Lemma 4.1 Part 1, and Proposition 3.1
  obtain ⟨C_unit, C₀, C₃, δ₅, hCu_pos, hC0_ge, hC3_ge1, hδ5_pos, hlem5_1, hlem5_2⟩ :=
    lem_5_1_localized_transfer_proof E B hhasse hcp primes N₀ κ a Φ Lval hL_nonneg rs hK
  obtain ⟨δ₁, hδ1_pos, hδ1_le, hlem5_2_C1⟩ := hlem5_2 C₁ hC1
  obtain ⟨δ₄, cZ, CZ, hδ4_pos, hδ4_le14, hcZ_pos, hcZ_le, hlem4_1, _⟩ :=
    lem_4_1_parts_1_2 E B rs.h2B hhasse hcp primes hK
  obtain ⟨C_E, hCE_pos, hrh_maj⟩ := prop_3_1_rh_majorant_proof E B N hN dom Lval rh
  -- Choose a single fixed small δ satisfying all constraints
  let δ : ℝ := min (min δ₁ δ₄) (min (1 / 4) ((6 : ℝ) ^ (-(4 / 3 : ℝ))))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ1_pos hδ4_pos) (lt_min (by norm_num) (by positivity))
  have hδ_le_δ1 : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_le_δ5 : δ ≤ δ₅ := le_trans hδ_le_δ1 hδ1_le
  have hδ_le_δ4 : δ ≤ δ₄ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_le_14 : δ ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_exp : 8 * Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) ≤ 1 := by
    have h6 : 6 ≤ δ ^ (-(3 / 4 : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hδ_pos
        (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num : (-(3 / 4 : ℝ)) ≤ 0)
      rw [← Real.rpow_mul (by norm_num)] at h1
      have : (-(4 / 3 : ℝ)) * (-(3 / 4 : ℝ)) = 1 := by norm_num
      rw [this, Real.rpow_one] at h1; exact h1
    have h8 : (8 : ℝ) ≤ Real.exp 6 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact le_trans h8 (Real.exp_le_exp.mpr h6)
  -- Instantiate Lemma 5.1 Part 1, Lemma 5.1 Part 2, and Lemma 4.1 Part 1 at this fixed δ
  obtain ⟨X₁, hX1_16, hunit⟩ := hlem5_1 δ hδ_pos hδ_le_δ5
  obtain ⟨W, c_low, X₂, hW_ge1, hclow_pos, hX2_16, hlow⟩ := hlem5_2_C1 δ hδ_pos hδ_le_δ1
  obtain ⟨X₃, hX3_16, hZ_bds⟩ := hlem4_1 δ hδ_pos hδ_le_δ4
  -- Define Paley–Zygmund constants
  have hCZ_pos : 0 < CZ := lt_of_lt_of_le hcZ_pos hcZ_le
  let C_up : ℝ := 2 * CZ * C_unit * ((⌈W⌉₊ : ℝ) + 1)
  have hCup_pos : 0 < C_up := by positivity
  let c_lo : ℝ := (rs.c1 / rs.c0) * c_low
  have hclo_pos : 0 < c_lo := by have := rs.hc0; have := rs.hc1; positivity
  let R_max : ℝ := Real.exp (2 * C_E / δ)
  have hRmax_pos : 0 < R_max := Real.exp_pos _
  let c' : ℝ := c_lo / (2 * C_up)
  have hc'_pos : 0 < c' := by positivity
  let c'' : ℝ := c_lo / (2 * R_max)
  have hc''_pos : 0 < c'' := by positivity
  let C_6 : ℝ := 8 / δ + |Real.log c'| + 1
  have hC6_ge1 : 1 ≤ C_6 := by
    have : 0 ≤ 8 / δ := by positivity
    have := abs_nonneg (Real.log c')
    linarith
  let H_req : ℝ := max 240 (δ ^ (-(1 / 4 : ℝ)) + 1)
  let X₀ : ℝ := max (max X₁ (max X₂ X₃)) (Real.exp (Real.exp H_req))
  have hX0_16 : 16 ≤ X₀ := le_trans hX1_16 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨δ, W, c'', C_6, X₀, hδ_pos, hδ_le_14, hW_ge1, hc''_pos, hC6_ge1, hX0_16, ?_⟩
  intro X hX H J
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hX)
  have hX3 : X₃ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hX)
  have hX16 : 16 ≤ X := le_trans hX0_16 hX
  have hX_pos : 0 < X := by linarith
  have hH_ge : H_req ≤ H := by
    have h1 : Real.exp (Real.exp H_req) ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp H_req ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos _) h1
    simpa [H, logLog] using Real.log_le_log (Real.exp_pos _) h2
  have hH240 : 240 ≤ H := le_trans (le_max_left _ _) hH_ge
  have hH_pos : 0 < H := by linarith
  have hHδ : H ^ (-4 : ℤ) ≤ δ := by
    have h1 : δ ^ (-(1 / 4 : ℝ)) ≤ H := by
      have := le_trans (le_max_right _ _) hH_ge; linarith
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num : (-4 : ℝ) ≤ 0)
    rw [← Real.rpow_mul hδ_pos.le] at h2
    have hexp : (-(1 / 4 : ℝ)) * (-4 : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at h2
    simpa [Real.rpow_intCast] using h2
  have hJ1 : 1 ≤ J := by
    dsimp only [J, blockJ]; rw [if_pos hHδ]; omega
  have hthJ_gt : δ / 2 < blockTheta H J := blockTheta_J_gt_half_delta hH_pos hδ_pos hHδ
  have hthJ_le : blockTheta H J ≤ δ := blockTheta_le_delta hH_pos hδ_pos hHδ le_rfl
  refine ⟨hH240, hJ1, hHδ, ?_⟩
  intro u lam hu0 huK hlam0 hlam1 z hz
  have hL_nn : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 → 0 ≤ Lval d :=
    hL_nonneg X (by linarith)
  have hM0_pos : 0 < rs.c0 * X := mul_pos rs.hc0 hX_pos
  -- Event A(d): G_J(d) ∧ |T(d) - z| ≤ W
  let G : ℤ → Prop := fun d =>
    ∀ i ∈ Finset.Icc 1 J,
      |blockP E B X J i (chiQuad d)| ≤ (blockM H i : ℝ) / C₀ ∧
      blockD E B X i (chiQuad d) ≤ (blockM H i : ℝ) / C₀
  let T : ℤ → ℝ := fun d => prefixS E B X lam J J (chiQuad d)
  let P : ℤ → ℝ := fun d => ∑ i ∈ Finset.Icc 1 J, blockP E B X J i (chiQuad d)
  let R : ℤ → ℝ := fun d => Lval d * Real.exp (-P d)
  let M : ℝ := Real.exp (blockH X J * Psi E lam u) / Real.sqrt H
  have hM_pos : 0 < M := by positivity
  -- Step 1: Upper bound on η(1) = progAvg 0 (if G d ∧ |T d - z| ≤ W then exp(u T d) else 0) ≤ C_up * M
  have hZ_upper : ∏ i ∈ Finset.Icc 1 J, blockZ E B X u lam 0 J i ≤
      CZ * Real.exp (blockH X J * Psi E lam u) :=
    ((hZ_bds X hX3 u lam hu0 huK hlam0 hlam1 0).1 J J hJ1 le_rfl le_rfl).2
  have hη1_upper :
      progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
        if G d ∧ |T d - z| ≤ W then Real.exp (u * T d) else 0) ≤ C_up * M := by
    have hpt : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
        (if G d ∧ |T d - z| ≤ W then Real.exp (u * T d) else 0) ≤
        2 * CZ * Real.exp (blockH X J * Psi E lam u) *
          ∑ k ∈ Finset.range (⌈W⌉₊ + 1),
            (if |T d - (z - W + 2 * (k : ℝ) + 1)| ≤ 1 then
              prefixWNorm E B X u lam 0 J J (chiQuad d) * (charPolyOne rs.hB_prime).eval (chiQuad d)
            else 0) := by
      intro d _ _
      have hW_nn : 0 ≤ prefixWNorm E B X u lam 0 J J (chiQuad d) :=
        Finset.prod_nonneg fun i _ =>
          div_nonneg (blockW_pos E B X u lam 0 J i _).le (blockZ_pos E B rs.h2B hhasse X u lam 0 J i).le
      split_ifs with hA
      · obtain ⟨k, hk, htk⟩ := mem_unit_cover_of_abs_sub_le hW_ge1 hA.2
        have hexp_le := exp_u_prefixS_le_prefixWNorm E B rs.h2B hhasse hcp hH240 hK hC0_ge hu0 huK
          hlam0 hδ_pos hδ_le_14 hδ_exp le_rfl (chiQuad d) (chiQuad_values d) (fun h hh => (hA.1 h hh).1)
        have hsingle :
            prefixWNorm E B X u lam 0 J J (chiQuad d) * (charPolyOne rs.hB_prime).eval (chiQuad d) ≤
            ∑ k' ∈ Finset.range (⌈W⌉₊ + 1),
              (if |T d - (z - W + 2 * (k' : ℝ) + 1)| ≤ 1 then
                prefixWNorm E B X u lam 0 J J (chiQuad d) * (charPolyOne rs.hB_prime).eval (chiQuad d)
              else 0) := by
          have h := Finset.single_le_sum
            (f := fun k' : ℕ => if |T d - (z - W + 2 * (k' : ℝ) + 1)| ≤ 1 then
              prefixWNorm E B X u lam 0 J J (chiQuad d) * (charPolyOne rs.hB_prime).eval (chiQuad d)
              else 0)
            (fun k' _ => by split_ifs <;> simp [charPolyOne_eval, hW_nn]) hk
          simpa [htk] using h
        conv_lhs at hsingle => rw [charPolyOne_eval, mul_one]
        calc Real.exp (u * T d)
            ≤ 2 * (∏ h ∈ Finset.Icc 1 J, blockZ E B X u lam 0 J h) *
                prefixWNorm E B X u lam 0 J J (chiQuad d) := hexp_le
          _ ≤ 2 * (CZ * Real.exp (blockH X J * Psi E lam u)) *
                prefixWNorm E B X u lam 0 J J (chiQuad d) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ_upper (by norm_num)) hW_nn
          _ = 2 * CZ * Real.exp (blockH X J * Psi E lam u) *
                prefixWNorm E B X u lam 0 J J (chiQuad d) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (by positivity)
      · apply mul_nonneg (by positivity)
        exact Finset.sum_nonneg fun k _ => by split_ifs <;> simp [charPolyOne_eval, hW_nn]
    calc progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
            if G d ∧ |T d - z| ≤ W then Real.exp (u * T d) else 0)
        ≤ 2 * CZ * Real.exp (blockH X J * Psi E lam u) *
            ∑ k ∈ Finset.range (⌈W⌉₊ + 1),
              progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
                if |T d - (z - W + 2 * (k : ℝ) + 1)| ≤ 1 then
                  prefixWNorm E B X u lam 0 J J (chiQuad d) * (charPolyOne rs.hB_prime).eval (chiQuad d)
                else 0) := by
          have hm := progAvg_mono N₀ κ a Φ hM0_pos Lval 0 hL_nn hpt
          rw [progAvg_const_mul, progAvg_sum] at hm; exact hm
      _ ≤ 2 * CZ * Real.exp (blockH X J * Psi E lam u) *
            ∑ _k ∈ Finset.range (⌈W⌉₊ + 1), (C_unit / Real.sqrt H) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro k _
          have h1_le_Xb : (1 : ℝ) ≤ X ^ ((1 / 1000 : ℝ) +
              C₃ * ∑ i ∈ Finset.Ioc J J, blockTheta H i * (blockM H i : ℝ)) := by
            simp only [Finset.Ioc_eq_empty (lt_irrefl J), Finset.sum_empty, mul_zero, add_zero]
            exact Real.one_le_rpow (by linarith) (by norm_num)
          have hu := hunit X hX1 u lam hu0 huK hlam0 hlam1 0 J J hJ1 le_rfl le_rfl
            (charPolyOne rs.hB_prime) (charPolyOne_supportedAbove rs.hB_prime _)
            (fun _ _ => by simp [charPolyOne_eval])
            (by simp [CharPoly.indepMean, charPolyOne, indepMonomialExp])
            (by rw [charPolyOne_length]; exact_mod_cast h1_le_Xb)
            (by rw [charPolyOne_coeffNorm]; exact h1_le_Xb)
            (z - W + 2 * (k : ℝ) + 1)
          simpa only [↓reduceIte] using hu
      _ = C_up * M := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp only [C_up, M]; push_cast; ring
  -- Step 2: Lower bound on η(R) ≥ c_lo * M via progAvg_zero_mul_Lval_eq + Lemma 5.1 Part 2 (r = 1)
  have hηR_lower :
      c_lo * M ≤ progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
        if G d ∧ |T d - z| ≤ W then Real.exp (u * T d) * R d else 0) := by
    have hfun_eq : (fun d => if G d ∧ |T d - z| ≤ W then Real.exp (u * T d) * R d else 0) =
        (fun d => Lval d * (if G d ∧ |T d - z| ≤ W then Real.exp (u * T d - P d) else 0)) := by
      funext d; split_ifs
      · dsimp only [R]; rw [sub_eq_add_neg, Real.exp_add]; ring
      · ring
    rw [hfun_eq, progAvg_zero_mul_Lval_eq N₀ κ a Φ rs.hc0.ne' rs.hc1.ne' hX_pos.ne']
    have hlow1 := hlow X hX2 u lam hu0 huK hlam0 hlam1 1 J hJ1 le_rfl z hz
    simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, Fin.val_one, Nat.cast_one, one_mul] at hlow1
    calc c_lo * M = (rs.c1 / rs.c0) * (c_low * Real.exp (blockH X J * Psi E lam u) / Real.sqrt H) := by
          dsimp only [c_lo, M]; ring
      _ ≤ (rs.c1 / rs.c0) * progAvg N₀ κ a Φ (rs.c1 * X) X Lval 1 (fun d =>
            if G d ∧ |T d - z| ≤ W then Real.exp (u * T d - P d) else 0) :=
          mul_le_mul_of_nonneg_left hlow1 (div_nonneg rs.hc1.le rs.hc0.le)
  -- Step 3: Reverse Markov using R d ≤ R_max on coprimeProgFinset
  have hR_le : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
      R d ≤ R_max := by
    intro d hd hΦ
    have hLnn := hL_nn d hd hΦ
    rcases eq_or_lt_of_le hLnn with h0 | hpos
    · dsimp only [R]; rw [← h0, zero_mul]; exact hRmax_pos.le
    · obtain ⟨hfund, hdom⟩ := hprog_fund X (by linarith) d hd hΦ
      have hd_le : (|d| : ℝ) ≤ 3 * X := by
        have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
        have h1 : (|d| : ℤ) ≤ ⌊3 * X⌋ := abs_le.mpr hIcc
        exact le_trans (by exact_mod_cast h1) (Int.floor_le (3 * X))
      have hxj_ge2 : 2 ≤ blockX X J := by linarith [blockX_ge_three hX16 hH240 hJ1]
      have hxj_leX : blockX X J ≤ X := by
        unfold blockX; rw [if_neg (by omega : J ≠ 0)]
        calc X ^ blockTheta H J ≤ X ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = X := Real.rpow_one X
      have hmaj := hrh_maj X (by linarith) d hfund hdom hd_le hpos (blockX X J) hxj_ge2 hxj_leX
      have hlog_xJ : Real.log (blockX X J) = blockTheta H J * Real.log X := by
        unfold blockX; rw [if_neg (by omega : J ≠ 0), Real.log_rpow hX_pos]
      have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
      have hth_pos : 0 < blockTheta H J := blockTheta_pos hH_pos J
      have hratio : Real.log X / Real.log (blockX X J) = 1 / blockTheta H J := by
        rw [hlog_xJ]; field_simp [hlogX_pos.ne', hth_pos.ne']
      rw [hratio, ← prefixP_eq_P_sum E B hX16 J d] at hmaj
      have hCE_bd : C_E * (1 / blockTheta H J) ≤ 2 * C_E / δ := by
        have hinv : 1 / blockTheta H J ≤ 2 / δ := by
          rw [div_le_div_iff₀ hth_pos hδ_pos]; linarith
        calc C_E * (1 / blockTheta H J) ≤ C_E * (2 / δ) := mul_le_mul_of_nonneg_left hinv hCE_pos.le
          _ = 2 * C_E / δ := by ring
      have hL_le : Lval d ≤ Real.exp (P d) * R_max := by
        calc Lval d = Real.exp (Real.log (Lval d)) := (Real.exp_log hpos).symm
          _ ≤ Real.exp (P d + 2 * C_E / δ) := Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (P d) * R_max := Real.exp_add _ _
      dsimp only [R]
      calc Lval d * Real.exp (-P d) ≤ (Real.exp (P d) * R_max) * Real.exp (-P d) :=
            mul_le_mul_of_nonneg_right hL_le (Real.exp_pos _).le
        _ = R_max := by rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hPZ_pt : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
      (if G d ∧ |T d - z| ≤ W then Real.exp (u * T d) * R d else 0) ≤
      c' * (if G d ∧ |T d - z| ≤ W then Real.exp (u * T d) else 0) +
      R_max * (if (G d ∧ |T d - z| ≤ W) ∧ c' ≤ R d then Real.exp (u * T d) else 0) := by
    intro d hd hΦ
    have hRm := hR_le d hd hΦ
    split_ifs with h1 h2 h3
    · have : R d ≤ c' + R_max := by linarith
      nlinarith [Real.exp_pos (u * T d)]
    · push Not at h2
      have hlt : R d < c' := h2 h1
      nlinarith [Real.exp_pos (u * T d)]
    · exact absurd h3.1 h1
    · norm_num
  have hPZ := progAvg_mono N₀ κ a Φ hM0_pos Lval 0 hL_nn hPZ_pt
  rw [progAvg_add, progAvg_const_mul, progAvg_const_mul] at hPZ
  have hc'_mul : c' * (C_up * M) = c_lo / 2 * M := by
    dsimp only [c']; field_simp [hCup_pos.ne']
  have hgood_lower :
      c'' * M ≤ progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
        if (G d ∧ |T d - z| ≤ W) ∧ c' ≤ R d then Real.exp (u * T d) else 0) := by
    have h1 : c_lo * M ≤ c_lo / 2 * M + R_max * progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
        if (G d ∧ |T d - z| ≤ W) ∧ c' ≤ R d then Real.exp (u * T d) else 0) := by
      have h2 := mul_le_mul_of_nonneg_left hη1_upper hc'_pos.le
      linarith
    have h3 : c_lo / 2 * M ≤ R_max * progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
        if (G d ∧ |T d - z| ≤ W) ∧ c' ≤ R d then Real.exp (u * T d) else 0) := by linarith
    have h4 : c'' * M = (c_lo / 2 * M) / R_max := by dsimp only [c'']; ring
    rw [h4, div_le_iff₀' hRmax_pos]; exact h3
  -- Step 4: On (G d ∧ |T d - z| ≤ W) ∧ c' ≤ R d, deduce 0 < Lval d ∧ |T d - z| ≤ W ∧ T d - C_6 ≤ Y d
  have hfinal_pt : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
      (if (G d ∧ |T d - z| ≤ W) ∧ c' ≤ R d then Real.exp (u * T d) else 0) ≤
      (if 0 < Lval d ∧ |T d - z| ≤ W ∧ T d - C_6 ≤ Real.log (Lval d) - lam * D_sum E B d then
        Real.exp (u * T d) else 0) := by
    intro d hd hΦ
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      have hR_pos : 0 < R d := lt_of_lt_of_le hc'_pos h1.2
      have hL_pos : 0 < Lval d := by
        dsimp only [R] at hR_pos
        exact pos_of_mul_pos_left hR_pos (Real.exp_pos _).le
      have hlog_R : Real.log c' ≤ Real.log (Lval d) - P d := by
        have h := Real.log_le_log hc'_pos h1.2
        dsimp only [R] at h
        rw [Real.log_mul hL_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
        linarith
      have hd0 : d ≠ 0 := by
        have hpos := (Finset.mem_filter.mp hd).2.1
        intro h; rw [h, mul_zero] at hpos; exact lt_irrefl 0 hpos
      have hd_le : (|d| : ℝ) ≤ 3 * X := by
        have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
        exact le_trans (by exact_mod_cast abs_le.mpr hIcc) (Int.floor_le (3 * X))
      have hD_up := (D_sum_sub_prefixD_bounds E B hcp hX16 hH240 hJ1 hd0 hd_le).2
      have h4_le : 4 / blockTheta H J ≤ 8 / δ := by
        rw [div_le_div_iff₀ (blockTheta_pos hH_pos J) hδ_pos]; linarith
      have hD_le : D_sum E B d ≤ (∑ i ∈ Finset.Icc 1 J, blockD E B X i (chiQuad d)) + 8 / δ := by
        linarith
      have hS_eq : T d = P d - lam * (∑ i ∈ Finset.Icc 1 J, blockD E B X i (chiQuad d)) := by
        dsimp only [T, P]; unfold prefixS blockS
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hlamD : lam * D_sum E B d ≤ lam * (∑ i ∈ Finset.Icc 1 J, blockD E B X i (chiQuad d)) + 8 / δ := by
        have h1 := mul_le_mul_of_nonneg_left hD_le hlam0
        have h2 : lam * (8 / δ) ≤ 1 * (8 / δ) := mul_le_mul_of_nonneg_right hlam1 (by positivity)
        linarith
      have hlogc' : -|Real.log c'| ≤ Real.log c' := neg_abs_le _
      exact ⟨hL_pos, h1.1.2, by dsimp only [C_6]; linarith⟩
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hgood' : c'' * Real.exp (blockH X J * Psi E lam u) / Real.sqrt H ≤
      progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
        if (G d ∧ |T d - z| ≤ W) ∧ c' ≤ R d then Real.exp (u * T d) else 0) := by
    simpa [M, mul_div_assoc] using hgood_lower
  exact le_trans hgood' (progAvg_mono N₀ κ a Φ hM0_pos Lval 0 hL_nn hfinal_pt)

/-! ## 3. Lower bound in `\eqref{eq:localtail}` and `\eqref{eq:localmom}` -/

/-- Disjointness of windows centered at `z₀ + (2 W + 1) * m` of radius `W`. -/
lemma disjoint_window_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * W < |f i - f j|)
    (t : ℝ) (g : ℝ) (hg : 0 ≤ g) :
    (∑ i ∈ s, if |t - f i| ≤ W then g else 0) ≤ g := by
  by_cases hex : ∃ i ∈ s, |t - f i| ≤ W
  · obtain ⟨i₀, hi₀, ht₀⟩ := hex
    have hother : ∀ i ∈ s, i ≠ i₀ → ¬ |t - f i| ≤ W := by
      intro i hi hne hti
      have htri : |f i - f i₀| ≤ |t - f i| + |t - f i₀| := by
        have : f i - f i₀ = -(t - f i) + (t - f i₀) := by ring
        rw [this]; exact (abs_add_le _ _).trans (by rw [abs_neg])
      linarith [hsep i hi i₀ hi₀ hne]
    rw [Finset.sum_eq_single i₀]
    · rw [if_pos ht₀]
    · intro i hi hne; rw [if_neg (hother i hi hne)]
    · intro h; exact absurd hi₀ h
  · push Not at hex
    have h0 : ∑ i ∈ s, (if |t - f i| ≤ W then g else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => if_neg (not_le.mpr (hex i hi))
    rw [h0]; exact hg

/-- Lower bound in `\eqref{eq:localtail}` uniformly for `c₀ / √H ≤ u ≤ K` and `|q| ≤ Q_bd`. -/
theorem local_tail_lower (E : ShortEllipticCurve) (B : Finset ℕ)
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
    ∃ (c X₀ : ℝ), 0 < c ∧ 16 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        let H := logLog X
        ∀ u lam q : ℝ, c₀ / Real.sqrt H ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 → |q| ≤ Q_bd →
          let y := H * PsiDeriv E lam u + q
          c * (Real.exp (H * Psi E lam u - u * y) / (1 + u * Real.sqrt H)) ≤
            progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
              if 0 < Lval d ∧ y ≤ Real.log (Lval d) - lam * D_sum E B d then (1 : ℝ) else 0) := by
  let C₁ : ℝ := 4 + 2 / c₀
  have hC1_pos : 0 < C₁ := by positivity
  obtain ⟨δ, W, c'', C_6, X₁, hδ_pos, hδ_le14, hW_ge1, hc''_pos, hC6_ge1, hX1_16, hwin⟩ :=
    window_good_lower E B hhasse hcp primes N₀ κ a Φ dom Lval hL_nonneg hprog_fund rs N hN rh hK hC1_pos
  -- Bound H - H_J ≤ log(2 / δ)
  let ΔH : ℝ := Real.log (2 / δ)
  have hΔH_nn : 0 ≤ ΔH := Real.log_nonneg (by rw [le_div_iff₀ hδ_pos]; linarith)
  -- Require √H ≥ Q_bd + ΔH * (K + 4) + C_6 + W + 1
  let B_shift : ℝ := Q_bd + ΔH * (K + 4) + C_6 + W + 1
  have hBshift_pos : 0 < B_shift := by positivity
  let X₀ : ℝ := max X₁ (Real.exp (Real.exp (B_shift ^ 2 + 1)))
  have hX0_16 : 16 ≤ X₀ := le_trans hX1_16 (le_max_left _ _)
  let c : ℝ := c'' * Real.exp (-(ΔH * (K ^ 2 + 1) + K * (C_6 + 2 * W + 1) + 1)) / (2 * W + 1)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, X₀, hc_pos, hX0_16, ?_⟩
  intro X hX H u lam q hu_lo huK hlam0 hlam1 hq y
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX16 : 16 ≤ X := le_trans hX0_16 hX
  have hX_pos : 0 < X := by linarith
  have hH_big : B_shift ^ 2 + 1 ≤ H := by
    have h1 : Real.exp (Real.exp (B_shift ^ 2 + 1)) ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp (B_shift ^ 2 + 1) ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos _) h1
    simpa [H, logLog] using Real.log_le_log (Real.exp_pos _) h2
  have hsqH_ge : B_shift ≤ Real.sqrt H := by
    have h1 : B_shift ^ 2 ≤ H := by linarith
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hBshift_pos.le] at this
  obtain ⟨hH240, hJ1, hHδ, hwin_X⟩ := hwin X hX1
  let J := blockJ H δ
  have hH_pos : 0 < H := by linarith
  have hsqH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
  have hu_pos : 0 < u := lt_of_lt_of_le (div_pos hc0 hsqH_pos) hu_lo
  -- Compare H_J with H
  have hHJ_diff : 0 ≤ H - blockH X J ∧ H - blockH X J ≤ ΔH := by
    have heq := blockH_eq hX16 hJ1
    have hth_gt := blockTheta_J_gt_half_delta hH_pos hδ_pos hHδ
    have hth_le := blockTheta_le_delta hH_pos hδ_pos hHδ le_rfl
    have hth_pos := blockTheta_pos hH_pos J
    have hlog_le0 : Real.log (blockTheta H J) ≤ 0 := Real.log_nonpos hth_pos.le (by linarith)
    have hlog_ge : -ΔH ≤ Real.log (blockTheta H J) := by
      dsimp only [ΔH]
      rw [← Real.log_inv, inv_div]
      exact Real.log_le_log (by positivity) hth_gt.le
    change blockH X J = H + Real.log (blockTheta H J) at heq
    constructor <;> linarith
  have hPsi_diff : Real.exp (-(ΔH * (K ^ 2 + 1))) * Real.exp (H * Psi E lam u) ≤
      Real.exp (blockH X J * Psi E lam u) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hPsi := abs_Psi_le E hK hu_pos.le huK hlam0 hlam1
    have h1 := (abs_le.mp hPsi).2
    have hmul : (H - blockH X J) * Psi E lam u ≤ ΔH * (K ^ 2 + 1) := by
      calc (H - blockH X J) * Psi E lam u
          ≤ (H - blockH X J) * (K ^ 2 + 1) := mul_le_mul_of_nonneg_left h1 hHJ_diff.1
        _ ≤ ΔH * (K ^ 2 + 1) := mul_le_mul_of_nonneg_right hHJ_diff.2 (by positivity)
    linarith
  -- Disjoint windows z_m = y + C_6 + W + 1 + (2 W + 1) * m for m ∈ range N_win
  let N_win : ℕ := ⌊1 / ((2 * W + 1) * u)⌋₊ + 1
  let zm : ℕ → ℝ := fun m => y + C_6 + W + 1 + (2 * W + 1) * (m : ℝ)
  have hzm_range : ∀ m ∈ Finset.range N_win,
      |zm m - blockH X J * PsiDeriv E lam u| ≤ C₁ * Real.sqrt H := by
    intro m hm
    have hm_le : (m : ℝ) ≤ 1 / ((2 * W + 1) * u) := by
      have hm_lt : m ≤ ⌊1 / ((2 * W + 1) * u)⌋₊ := by
        have := Finset.mem_range.mp hm; dsimp only [N_win] at this; omega
      exact le_trans (by exact_mod_cast hm_lt) (Nat.floor_le (by positivity))
    have hm_term : (2 * W + 1) * (m : ℝ) ≤ Real.sqrt H / c₀ := by
      have h1 : (2 * W + 1) * (m : ℝ) ≤ 1 / u := by
        have := mul_le_mul_of_nonneg_left hm_le (by linarith : 0 ≤ 2 * W + 1)
        have hsimp : (2 * W + 1) * (1 / ((2 * W + 1) * u)) = 1 / u := by
          field_simp [(show (2 * W + 1 : ℝ) ≠ 0 by linarith), hu_pos.ne']
        linarith
      have h2 : 1 / u ≤ Real.sqrt H / c₀ := by
        rw [div_le_div_iff₀ hu_pos hc0]
        have := (div_le_iff₀ hsqH_pos).mp hu_lo
        linarith
      linarith
    have hsplit : zm m - blockH X J * PsiDeriv E lam u =
        q + (H - blockH X J) * PsiDeriv E lam u + (C_6 + W + 1) + (2 * W + 1) * (m : ℝ) := by
      dsimp only [zm, y]; ring
    rw [hsplit]
    have hpd := abs_PsiDeriv_le E hK hu_pos.le huK hlam0 hlam1
    have h2 : |(H - blockH X J) * PsiDeriv E lam u| ≤ ΔH * (K + 4) := by
      rw [abs_mul, abs_of_nonneg hHJ_diff.1]
      exact mul_le_mul hHJ_diff.2 hpd (abs_nonneg _) hΔH_nn
    have ht1 := abs_add_le (q + (H - blockH X J) * PsiDeriv E lam u + (C_6 + W + 1)) ((2 * W + 1) * (m : ℝ))
    have ht2 := abs_add_le (q + (H - blockH X J) * PsiDeriv E lam u) (C_6 + W + 1)
    have ht3 := abs_add_le q ((H - blockH X J) * PsiDeriv E lam u)
    rw [abs_of_nonneg (by positivity : 0 ≤ (2 * W + 1) * (m : ℝ))] at ht1
    rw [abs_of_nonneg (by linarith : 0 ≤ C_6 + W + 1)] at ht2
    have h4 : B_shift + Real.sqrt H / c₀ ≤ C₁ * Real.sqrt H := by
      dsimp only [C₁]
      have hrew : (4 + 2 / c₀) * Real.sqrt H = 4 * Real.sqrt H + 2 * (Real.sqrt H / c₀) := by ring
      linarith [hsqH_ge, hrew, div_nonneg hsqH_pos.le hc0.le]
    dsimp only [B_shift] at h4
    linarith
  -- Pointwise lower bound: sum over m ∈ range N_win of scaled window indicators ≤ 1_{0 < Lval ∧ y ≤ Y}
  let T : ℤ → ℝ := fun d => prefixS E B X lam J J (chiQuad d)
  let Y : ℤ → ℝ := fun d => Real.log (Lval d) - lam * D_sum E B d
  let scale : ℝ := Real.exp (-(u * y + K * (C_6 + 2 * W + 1) + 1))
  have hpt : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
      (∑ m ∈ Finset.range N_win,
        scale * (if 0 < Lval d ∧ |T d - zm m| ≤ W ∧ T d - C_6 ≤ Y d then Real.exp (u * T d) else 0)) ≤
      (if 0 < Lval d ∧ y ≤ Y d then (1 : ℝ) else 0) := by
    intro d _ _
    have hterm_le : ∀ m ∈ Finset.range N_win,
        scale * (if 0 < Lval d ∧ |T d - zm m| ≤ W ∧ T d - C_6 ≤ Y d then Real.exp (u * T d) else 0) ≤
        if |T d - zm m| ≤ W then (if 0 < Lval d ∧ y ≤ Y d then (1 : ℝ) else 0) else 0 := by
      intro m hm
      have hm_le : (2 * W + 1) * (m : ℝ) ≤ 1 / u := by
        have hm1 : (m : ℝ) ≤ 1 / ((2 * W + 1) * u) := by
          have := Finset.mem_range.mp hm; dsimp only [N_win] at this
          exact le_trans (by exact_mod_cast (by omega : m ≤ ⌊1 / ((2 * W + 1) * u)⌋₊))
            (Nat.floor_le (by positivity))
        have := mul_le_mul_of_nonneg_left hm1 (by linarith : 0 ≤ 2 * W + 1)
        have hsimp : (2 * W + 1) * (1 / ((2 * W + 1) * u)) = 1 / u := by
          field_simp [(show (2 * W + 1 : ℝ) ≠ 0 by linarith), hu_pos.ne']
        linarith
      split_ifs with h1 h2 h3
      · -- scale * exp(u * T d) ≤ 1 since T d ≤ zm m + W = y + C_6 + 2 W + 1 + (2 W + 1) m
        have hT_up : T d ≤ y + (C_6 + 2 * W + 1) + (2 * W + 1) * (m : ℝ) := by
          have := (abs_le.mp h1.2.1).2; dsimp only [zm] at this; linarith
        have huT : u * T d ≤ u * y + K * (C_6 + 2 * W + 1) + 1 := by
          have hm1 : u * ((2 * W + 1) * (m : ℝ)) ≤ 1 := by
            have := mul_le_mul_of_nonneg_left hm_le hu_pos.le
            rwa [mul_one_div_cancel hu_pos.ne'] at this
          have hm2 : u * (C_6 + 2 * W + 1) ≤ K * (C_6 + 2 * W + 1) :=
            mul_le_mul_of_nonneg_right huK (by linarith)
          have hm3 := mul_le_mul_of_nonneg_left hT_up hu_pos.le
          linarith
        dsimp only [scale]
        rw [← Real.exp_add]
        exact Real.exp_le_one_iff.mpr (by linarith)
      · -- Contradiction: h1 gives 0 < Lval d and Y d ≥ T d - C_6 ≥ zm m - W - C_6 ≥ y!
        exfalso; apply h3
        have hT_lo : y + C_6 ≤ T d := by
          have := (abs_le.mp h1.2.1).1; dsimp only [zm] at this
          have : 0 ≤ (2 * W + 1) * (m : ℝ) := by positivity
          linarith
        exact ⟨h1.1, by linarith [h1.2.2]⟩
      · exact absurd h1.2.1 h2
      · rw [mul_zero]; norm_num
      · rw [mul_zero]
      · rw [mul_zero]
    have hsep : ∀ m₁ ∈ Finset.range N_win, ∀ m₂ ∈ Finset.range N_win,
        m₁ ≠ m₂ → 2 * W < |zm m₁ - zm m₂| := by
      intro m₁ _ m₂ _ hne
      have hdiff : zm m₁ - zm m₂ = (2 * W + 1) * ((m₁ : ℝ) - (m₂ : ℝ)) := by dsimp only [zm]; ring
      rw [hdiff, abs_mul, abs_of_pos (by linarith : 0 < 2 * W + 1)]
      have h1 : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
        rcases lt_or_gt_of_ne hne with h | h
        · have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast h
          rw [abs_of_neg (by linarith)]; linarith
        · have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]; linarith
      nlinarith
    have hsum1 := Finset.sum_le_sum hterm_le
    have hsum2 := disjoint_window_sum_le (Finset.range N_win) zm W (by linarith) hsep (T d)
      (if 0 < Lval d ∧ y ≤ Y d then (1 : ℝ) else 0) (by split_ifs <;> norm_num)
    exact le_trans hsum1 hsum2
  -- Integrate hpt and apply hwin_X to each m ∈ range N_win!
  have hM0_pos : 0 < rs.c0 * X := mul_pos rs.hc0 hX_pos
  have hL_nn := hL_nonneg X (by linarith)
  have hmono := progAvg_mono N₀ κ a Φ hM0_pos Lval 0 hL_nn hpt
  rw [progAvg_sum] at hmono
  have hsum_lower :
      (N_win : ℝ) * (scale * (c'' * Real.exp (blockH X J * Psi E lam u) / Real.sqrt H)) ≤
      ∑ m ∈ Finset.range N_win, progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
        scale * (if 0 < Lval d ∧ |T d - zm m| ≤ W ∧ T d - C_6 ≤ Y d then Real.exp (u * T d) else 0)) := by
    calc (N_win : ℝ) * (scale * (c'' * Real.exp (blockH X J * Psi E lam u) / Real.sqrt H))
        = ∑ _m ∈ Finset.range N_win,
            (scale * (c'' * Real.exp (blockH X J * Psi E lam u) / Real.sqrt H)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.range N_win, progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
            scale * (if 0 < Lval d ∧ |T d - zm m| ≤ W ∧ T d - C_6 ≤ Y d then Real.exp (u * T d) else 0)) := by
          apply Finset.sum_le_sum; intro m hm
          rw [progAvg_const_mul]
          exact mul_le_mul_of_nonneg_left (hwin_X u lam hu_pos.le huK hlam0 hlam1 (zm m) (hzm_range m hm))
            (Real.exp_pos _).le
  -- Combine N_win / √H ≥ 1 / ((2 W + 1) (1 + u √H))!
  have hNwin_ge : 1 / ((2 * W + 1) * (1 + u * Real.sqrt H)) ≤ (N_win : ℝ) / Real.sqrt H := by
    have hN1 : 1 / ((2 * W + 1) * u) ≤ (N_win : ℝ) := by
      dsimp only [N_win]; push_cast
      exact (Nat.lt_floor_add_one _).le
    rw [div_le_div_iff₀ (by positivity) hsqH_pos]
    have h1 : 1 ≤ (2 * W + 1) * (N_win : ℝ) * u := by
      have := mul_le_mul_of_nonneg_left hN1 (by positivity : 0 ≤ (2 * W + 1) * u)
      rw [mul_one_div_cancel (by positivity)] at this
      linarith
    have h2 : Real.sqrt H ≤ (2 * W + 1) * (N_win : ℝ) * (u * Real.sqrt H) := by
      have := mul_le_mul_of_nonneg_right h1 hsqH_pos.le; linarith
    have h3 : (2 * W + 1) * (N_win : ℝ) * (u * Real.sqrt H) ≤
        (N_win : ℝ) * ((2 * W + 1) * (1 + u * Real.sqrt H)) := by
      have : 0 ≤ (2 * W + 1) * (N_win : ℝ) := by positivity
      linarith
    linarith
  have hexp_comb :
      c * (Real.exp (H * Psi E lam u - u * y) / (1 + u * Real.sqrt H)) ≤
      (N_win : ℝ) * (scale * (c'' * Real.exp (blockH X J * Psi E lam u) / Real.sqrt H)) := by
    have hscale_exp :
        Real.exp (-(ΔH * (K ^ 2 + 1) + K * (C_6 + 2 * W + 1) + 1)) *
          Real.exp (H * Psi E lam u - u * y) ≤
        scale * Real.exp (blockH X J * Psi E lam u) := by
      have h1 : Real.exp (-(ΔH * (K ^ 2 + 1) + K * (C_6 + 2 * W + 1) + 1)) *
          Real.exp (H * Psi E lam u - u * y) =
          scale * (Real.exp (-(ΔH * (K ^ 2 + 1))) * Real.exp (H * Psi E lam u)) := by
        dsimp only [scale]
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hPsi_diff (Real.exp_pos _).le
    have hrearr :
        c * (Real.exp (H * Psi E lam u - u * y) / (1 + u * Real.sqrt H)) =
        (1 / ((2 * W + 1) * (1 + u * Real.sqrt H))) *
          (c'' * (Real.exp (-(ΔH * (K ^ 2 + 1) + K * (C_6 + 2 * W + 1) + 1)) *
            Real.exp (H * Psi E lam u - u * y))) := by
      dsimp only [c]; field_simp
    have hrearr2 :
        (N_win : ℝ) * (scale * (c'' * Real.exp (blockH X J * Psi E lam u) / Real.sqrt H)) =
        ((N_win : ℝ) / Real.sqrt H) * (c'' * (scale * Real.exp (blockH X J * Psi E lam u))) := by ring
    rw [hrearr, hrearr2]
    exact mul_le_mul hNwin_ge (mul_le_mul_of_nonneg_left hscale_exp hc''_pos.le)
      (by positivity) (by positivity)
  exact le_trans hexp_comb (le_trans hsum_lower hmono)

/-- Lower bound in `\eqref{eq:localmom}` for fixed `0 ≤ u ≤ K`, `0 ≤ lam ≤ 1`. -/
theorem local_moment_lower (E : ShortEllipticCurve) (B : Finset ℕ)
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
    ∃ (c X₀ : ℝ), 0 < c ∧ 16 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        ∀ u lam : ℝ, 0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
          c * Real.exp (logLog X * Psi E lam u) ≤
            progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
              if 0 < Lval d then (Lval d) ^ u * Real.exp (-u * lam * D_sum E B d) else 0) := by
  obtain ⟨δ, W, c'', C_6, X₁, hδ_pos, hδ_le14, hW_ge1, hc''_pos, hC6_ge1, hX1_16, hwin⟩ :=
    window_good_lower E B hhasse hcp primes N₀ κ a Φ dom Lval hL_nonneg hprog_fund rs N hN rh hK
      (by norm_num : (0 : ℝ) < 4)
  let ΔH : ℝ := Real.log (2 / δ)
  have hΔH_nn : 0 ≤ ΔH := Real.log_nonneg (by rw [le_div_iff₀ hδ_pos]; linarith)
  let X₀ : ℝ := max X₁ (Real.exp (Real.exp ((4 * W + 2) ^ 2 + 1)))
  have hX0_16 : 16 ≤ X₀ := le_trans hX1_16 (le_max_left _ _)
  let c : ℝ := c'' * Real.exp (-(K * C_6 + ΔH * (K ^ 2 + 1))) / (4 * W + 2)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, X₀, hc_pos, hX0_16, ?_⟩
  intro X hX u lam hu0 huK hlam0 hlam1
  let H := logLog X
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX16 : 16 ≤ X := le_trans hX0_16 hX
  have hX_pos : 0 < X := by linarith
  have hH_big : (4 * W + 2) ^ 2 + 1 ≤ H := by
    have h1 : Real.exp (Real.exp ((4 * W + 2) ^ 2 + 1)) ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp ((4 * W + 2) ^ 2 + 1) ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos _) h1
    simpa [H, logLog] using Real.log_le_log (Real.exp_pos _) h2
  have hsqH_ge : 4 * W + 2 ≤ Real.sqrt H := by
    have := Real.sqrt_le_sqrt (show (4 * W + 2) ^ 2 ≤ H by linarith)
    rwa [Real.sqrt_sq (by linarith)] at this
  obtain ⟨hH240, hJ1, hHδ, hwin_X⟩ := hwin X hX1
  let J := blockJ H δ
  have hH_pos : 0 < H := by linarith
  have hsqH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
  -- Compare H_J with H
  have hPsi_diff : Real.exp (-(ΔH * (K ^ 2 + 1))) * Real.exp (H * Psi E lam u) ≤
      Real.exp (blockH X J * Psi E lam u) := by
    have heq := blockH_eq hX16 hJ1
    have hth_gt := blockTheta_J_gt_half_delta hH_pos hδ_pos hHδ
    have hth_le := blockTheta_le_delta hH_pos hδ_pos hHδ le_rfl
    have hth_pos := blockTheta_pos hH_pos J
    have hlog_le0 : Real.log (blockTheta H J) ≤ 0 := Real.log_nonpos hth_pos.le (by linarith)
    have hlog_ge : -ΔH ≤ Real.log (blockTheta H J) := by
      dsimp only [ΔH]; rw [← Real.log_inv, inv_div]
      exact Real.log_le_log (by positivity) hth_gt.le
    change blockH X J = H + Real.log (blockTheta H J) at heq
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hPsi := abs_Psi_le E hK hu0 huK hlam0 hlam1
    have h1 := (abs_le.mp hPsi).2
    have hmul : (H - blockH X J) * Psi E lam u ≤ ΔH * (K ^ 2 + 1) := by
      calc (H - blockH X J) * Psi E lam u
          ≤ (H - blockH X J) * (K ^ 2 + 1) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ ≤ ΔH * (K ^ 2 + 1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  -- Disjoint windows z_m = H_J * PsiDeriv + (2 W + 1) * m for m ∈ range N_win
  let N_win : ℕ := ⌊Real.sqrt H / (2 * W + 1)⌋₊
  let zm : ℕ → ℝ := fun m => blockH X J * PsiDeriv E lam u + (2 * W + 1) * (m : ℝ)
  have hNwin_ge : Real.sqrt H / (4 * W + 2) ≤ (N_win : ℝ) := by
    have hfl : Real.sqrt H / (2 * W + 1) - 1 ≤ (N_win : ℝ) := by
      have := Nat.lt_floor_add_one (Real.sqrt H / (2 * W + 1)); linarith
    have h1 : 1 ≤ Real.sqrt H / (4 * W + 2) := by
      rw [one_le_div (by linarith)]; exact hsqH_ge
    have hhalf : Real.sqrt H / (2 * W + 1) = 2 * (Real.sqrt H / (4 * W + 2)) := by field_simp; ring
    linarith
  have hzm_range : ∀ m ∈ Finset.range N_win,
      |zm m - blockH X J * PsiDeriv E lam u| ≤ 4 * Real.sqrt H := by
    intro m hm
    have hdiff : zm m - blockH X J * PsiDeriv E lam u = (2 * W + 1) * (m : ℝ) := by dsimp only [zm]; ring
    rw [hdiff, abs_of_nonneg (by positivity)]
    have hm_le : (m : ℝ) ≤ Real.sqrt H / (2 * W + 1) :=
      le_trans (by exact_mod_cast (Finset.mem_range.mp hm).le) (Nat.floor_le (by positivity))
    have h1 : (2 * W + 1) * (m : ℝ) ≤ Real.sqrt H := by
      have := mul_le_mul_of_nonneg_left hm_le (by linarith : 0 ≤ 2 * W + 1)
      rwa [mul_div_cancel₀ _ (by linarith : (2 * W + 1 : ℝ) ≠ 0)] at this
    linarith
  let T : ℤ → ℝ := fun d => prefixS E B X lam J J (chiQuad d)
  let Y : ℤ → ℝ := fun d => Real.log (Lval d) - lam * D_sum E B d
  have hpt : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
      (∑ m ∈ Finset.range N_win,
        Real.exp (-(K * C_6)) *
          (if 0 < Lval d ∧ |T d - zm m| ≤ W ∧ T d - C_6 ≤ Y d then Real.exp (u * T d) else 0)) ≤
      (if 0 < Lval d then (Lval d) ^ u * Real.exp (-u * lam * D_sum E B d) else 0) := by
    intro d _ _
    have hterm_le : ∀ m ∈ Finset.range N_win,
        Real.exp (-(K * C_6)) *
          (if 0 < Lval d ∧ |T d - zm m| ≤ W ∧ T d - C_6 ≤ Y d then Real.exp (u * T d) else 0) ≤
        if |T d - zm m| ≤ W then
          (if 0 < Lval d then (Lval d) ^ u * Real.exp (-u * lam * D_sum E B d) else 0)
        else 0 := by
      intro m _
      split_ifs with h1 h2 h3
      · rw [Real.rpow_def_of_pos h1.1, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hY_eq : Real.log (Lval d) * u + -u * lam * D_sum E B d = u * Y d := by
          dsimp only [Y]; ring
        rw [hY_eq]
        have hm1 : u * (T d - C_6) ≤ u * Y d := mul_le_mul_of_nonneg_left h1.2.2 hu0
        have hm2 : u * C_6 ≤ K * C_6 := mul_le_mul_of_nonneg_right huK (by linarith)
        linarith
      · exact absurd h1.1 h3
      · exact absurd h1.2.1 h2
      · rw [mul_zero]; positivity
      · rw [mul_zero]
      · rw [mul_zero]
    have hsep : ∀ m₁ ∈ Finset.range N_win, ∀ m₂ ∈ Finset.range N_win,
        m₁ ≠ m₂ → 2 * W < |zm m₁ - zm m₂| := by
      intro m₁ _ m₂ _ hne
      have hdiff : zm m₁ - zm m₂ = (2 * W + 1) * ((m₁ : ℝ) - (m₂ : ℝ)) := by dsimp only [zm]; ring
      rw [hdiff, abs_mul, abs_of_pos (by linarith : 0 < 2 * W + 1)]
      have h1 : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
        rcases lt_or_gt_of_ne hne with h | h
        · have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast h
          rw [abs_of_neg (by linarith)]; linarith
        · have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]; linarith
      nlinarith
    exact le_trans (Finset.sum_le_sum hterm_le)
      (disjoint_window_sum_le (Finset.range N_win) zm W (by linarith) hsep (T d)
        (if 0 < Lval d then (Lval d) ^ u * Real.exp (-u * lam * D_sum E B d) else 0)
        (by split_ifs <;> positivity))
  have hM0_pos : 0 < rs.c0 * X := mul_pos rs.hc0 hX_pos
  have hmono := progAvg_mono N₀ κ a Φ hM0_pos Lval 0 (hL_nonneg X (by linarith)) hpt
  rw [progAvg_sum] at hmono
  have hsum_lower :
      (N_win : ℝ) * (Real.exp (-(K * C_6)) * (c'' * Real.exp (blockH X J * Psi E lam u) / Real.sqrt H)) ≤
      ∑ m ∈ Finset.range N_win, progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
        Real.exp (-(K * C_6)) *
          (if 0 < Lval d ∧ |T d - zm m| ≤ W ∧ T d - C_6 ≤ Y d then Real.exp (u * T d) else 0)) := by
    calc _ = ∑ _m ∈ Finset.range N_win,
            (Real.exp (-(K * C_6)) * (c'' * Real.exp (blockH X J * Psi E lam u) / Real.sqrt H)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := by
          apply Finset.sum_le_sum; intro m hm
          rw [progAvg_const_mul]
          exact mul_le_mul_of_nonneg_left (hwin_X u lam hu0 huK hlam0 hlam1 (zm m) (hzm_range m hm))
            (Real.exp_pos _).le
  have hcomb :
      c * Real.exp (H * Psi E lam u) ≤
      (N_win : ℝ) * (Real.exp (-(K * C_6)) * (c'' * Real.exp (blockH X J * Psi E lam u) / Real.sqrt H)) := by
    have h1 : Real.exp (-(K * C_6 + ΔH * (K ^ 2 + 1))) * Real.exp (H * Psi E lam u) ≤
        Real.exp (-(K * C_6)) * Real.exp (blockH X J * Psi E lam u) := by
      have heq : Real.exp (-(K * C_6 + ΔH * (K ^ 2 + 1))) * Real.exp (H * Psi E lam u) =
          Real.exp (-(K * C_6)) * (Real.exp (-(ΔH * (K ^ 2 + 1))) * Real.exp (H * Psi E lam u)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hPsi_diff (Real.exp_pos _).le
    have h2 : 1 / (4 * W + 2) ≤ (N_win : ℝ) / Real.sqrt H := by
      rw [div_le_div_iff₀ (by linarith) hsqH_pos]
      have := (div_le_iff₀ (by linarith : 0 < 4 * W + 2)).mp hNwin_ge
      linarith
    have hrearr :
        c * Real.exp (H * Psi E lam u) =
        (1 / (4 * W + 2)) * (c'' * (Real.exp (-(K * C_6 + ΔH * (K ^ 2 + 1))) * Real.exp (H * Psi E lam u))) := by
      dsimp only [c]; ring
    have hrearr2 :
        (N_win : ℝ) * (Real.exp (-(K * C_6)) * (c'' * Real.exp (blockH X J * Psi E lam u) / Real.sqrt H)) =
        ((N_win : ℝ) / Real.sqrt H) * (c'' * (Real.exp (-(K * C_6)) * Real.exp (blockH X J * Psi E lam u))) := by
      ring
    rw [hrearr, hrearr2]
    exact mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 hc''_pos.le) (by positivity) (by positivity)
  exact le_trans hcomb (le_trans hsum_lower hmono)

end ShaTwistTails.Proofs
