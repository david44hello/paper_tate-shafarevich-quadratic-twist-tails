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
public import ShaTwistTails.Proofs.BlockWeights
public import ShaTwistTails.Proofs.CharPolyAlg
public import ShaTwistTails.Proofs.PsiCalculus
public import ShaTwistTails.Proofs.TaylorBlock

/-!
# Tilted single-prime characteristic function, frequency decay, and Block-1 Local CLT

Proves (without complex logarithms):
1. `tiltProb`: single-prime exponentially tilted probability distribution on `{0, 1, -1}`
   (`tiltProb_nonneg`, `tiltProb_sum_one`, `tiltProb_asymptotics`);
2. `tiltCF_single` and `block1_expCF_decay`:
   `‖∏_{p ∈ B_1} tiltCF_single ... τ‖ ≤ C_cf(K, T) * exp(-H_1 τ² / 2)` for `|τ| ≤ T`;
3. `tiltMeanSingle`, `tiltVarSingle`:
   `∑_{p ∈ B_1} μ_p = H_1 Ψ_λ'(u) + O_K(1)` and `∑_{p ∈ B_1} v_p = H_1 Ψ_λ''(u) + O_K(1)`;
4. `block1_expCF_clt`: uniform convergence of
   `exp(-i (t/√H) H_n Ψ_λ'(u)) * ∏_{p ∈ B_1} tiltCF_single ... (t/√H)` to
   `exp(-Ψ_λ''(u) t² / 2)` on `|t| ≤ M` with rate `O_K((M³ + M⁴ + M log H + 1) / √H)`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace ShaTwistTails.Proofs

lemma sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
  nlinarith only [h1, hsq, hx]

lemma inv_sq_le_inv_mul_sqrt {x : ℝ} (hx : 1 ≤ x) : 1 / x ^ 2 ≤ 1 / (x * Real.sqrt x) := by
  have hx_pos : 0 < x := by linarith
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  exact one_div_le_one_div_of_le (mul_pos hx_pos hsq_pos)
    (by rw [sq]; exact mul_le_mul_of_nonneg_left (sqrt_le_self_of_one_le hx) hx_pos.le)

/-! ## 1. Tilted single-prime probability law `tiltProb` -/

/-- Single-prime tilted probability mass function on `{0, 1, -1}`. -/
noncomputable def tiltProb (E : ShortEllipticCurve) (lam x_j u : ℝ) (r : Fin 2)
    (p : ℕ) (x : ℤ) : ℝ :=
  probR E r p x * Real.exp (u * sTerm E lam x_j p x - (r.1 : ℝ) * pTerm E x_j p x) /
    expFactorSingle E lam x_j u r p

/-- Single-prime tilted characteristic function `E_{tilt}[exp(i τ S_p)]`. -/
noncomputable def tiltCF_single (E : ShortEllipticCurve) (lam x_j u : ℝ) (r : Fin 2)
    (p : ℕ) (τ : ℝ) : ℂ :=
  ∑ i : Fin 3, (tiltProb E lam x_j u r p (val3 i) : ℂ) *
    Complex.exp (Complex.I * (τ : ℂ) * (sTerm E lam x_j p (val3 i) : ℂ))

/-- Single-prime tilted mean `μ_p = E_{tilt}[S_p]`. -/
noncomputable def tiltMeanSingle (E : ShortEllipticCurve) (lam x_j u : ℝ) (r : Fin 2)
    (p : ℕ) : ℝ :=
  ∑ i : Fin 3, tiltProb E lam x_j u r p (val3 i) * sTerm E lam x_j p (val3 i)

/-- Single-prime tilted variance `v_p = E_{tilt}[(S_p - μ_p)²]`. -/
noncomputable def tiltVarSingle (E : ShortEllipticCurve) (lam x_j u : ℝ) (r : Fin 2)
    (p : ℕ) : ℝ :=
  ∑ i : Fin 3, tiltProb E lam x_j u r p (val3 i) *
    (sTerm E lam x_j p (val3 i) - tiltMeanSingle E lam x_j u r p) ^ 2

lemma tiltProb_nonneg (E : ShortEllipticCurve) (lam x_j u : ℝ) (r : Fin 2)
    {p : ℕ} (hp : 3 ≤ p) (hap : |E.ap p| ≤ 2) (x : ℤ) :
    0 ≤ tiltProb E lam x_j u r p x := by
  unfold tiltProb
  exact div_nonneg (mul_nonneg (probR_nonneg E r hp hap x) (Real.exp_pos _).le)
    (expFactorSingle_pos E lam x_j u r hp hap).le

lemma tiltProb_sum_one (E : ShortEllipticCurve) (lam x_j u : ℝ) (r : Fin 2)
    {p : ℕ} (hp : 3 ≤ p) (hap : |E.ap p| ≤ 2) :
    ∑ i : Fin 3, tiltProb E lam x_j u r p (val3 i) = 1 := by
  unfold tiltProb
  rw [← Finset.sum_div]
  exact div_self (expFactorSingle_pos E lam x_j u r hp hap).ne'

lemma norm_tiltCF_single_le_one (E : ShortEllipticCurve) (lam x_j u : ℝ) (r : Fin 2)
    {p : ℕ} (hp : 3 ≤ p) (hap : |E.ap p| ≤ 2) (τ : ℝ) :
    ‖tiltCF_single E lam x_j u r p τ‖ ≤ 1 := by
  unfold tiltCF_single
  calc ‖∑ i : Fin 3, (tiltProb E lam x_j u r p (val3 i) : ℂ) *
          Complex.exp (Complex.I * (τ : ℂ) * (sTerm E lam x_j p (val3 i) : ℂ))‖
      ≤ ∑ i : Fin 3, ‖(tiltProb E lam x_j u r p (val3 i) : ℂ) *
          Complex.exp (Complex.I * (τ : ℂ) * (sTerm E lam x_j p (val3 i) : ℂ))‖ :=
        norm_sum_le _ _
    _ = ∑ i : Fin 3, tiltProb E lam x_j u r p (val3 i) := by
        apply Finset.sum_congr rfl; intro i _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (tiltProb_nonneg E lam x_j u r hp hap _)]
        have hexp : ‖Complex.exp (Complex.I * (τ : ℂ) * (sTerm E lam x_j p (val3 i) : ℂ))‖ = 1 := by
          have hrew : Complex.I * (τ : ℂ) * (sTerm E lam x_j p (val3 i) : ℂ) =
              ((τ * sTerm E lam x_j p (val3 i) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [hrew, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, mul_one]
    _ = 1 := tiltProb_sum_one E lam x_j u r hp hap

/-- Complex product factorization for a block's exponentially tilted characteristic function:
`∑_a prob(a) * (exp(u S_i - r P_i) / Z_i^{exp}) * exp(i τ S_i) = ∏_{p ∈ B_i} tiltCF_single p τ`. -/
lemma blockExpCF_eq_prod (E : ShortEllipticCurve) (B : Finset ℕ) (X u lam : ℝ)
    (r : Fin 2) (j i : ℕ) (τ : ℝ) :
    let S := primeBlock B X i
    (∑ a : S → Fin 3,
      ((∏ p : S, probR E r p.1 (val3 (a p))) *
        (Real.exp (u * blockS E B X lam j i (extAssign S a) -
            (r.1 : ℝ) * blockP E B X j i (extAssign S a)) /
          blockZExp E B X u lam r j i) : ℂ) *
        Complex.exp (Complex.I * (τ : ℂ) * (blockS E B X lam j i (extAssign S a) : ℂ))) =
      ∏ p ∈ S, tiltCF_single E lam (blockX X j) u r p τ := by
  intro S
  have hterm : ∀ a : S → Fin 3,
      ((∏ p : S, probR E r p.1 (val3 (a p))) *
        (Real.exp (u * blockS E B X lam j i (extAssign S a) -
            (r.1 : ℝ) * blockP E B X j i (extAssign S a)) /
          blockZExp E B X u lam r j i) : ℂ) *
        Complex.exp (Complex.I * (τ : ℂ) * (blockS E B X lam j i (extAssign S a) : ℂ)) =
      ∏ p : S, ((tiltProb E lam (blockX X j) u r p.1 (val3 (a p)) : ℂ) *
        Complex.exp (Complex.I * (τ : ℂ) * (sTerm E lam (blockX X j) p.1 (val3 (a p)) : ℂ))) := by
    intro a
    have hS_sum : blockS E B X lam j i (extAssign S a) =
        ∑ p : S, sTerm E lam (blockX X j) p.1 (val3 (a p)) := by
      unfold blockS blockP blockD sTerm pTerm dTerm
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_attach S]
      apply Finset.sum_congr rfl; intro ⟨p, hp⟩ _; simp [extAssign, hp]
    have hexp_real :
        Real.exp (u * blockS E B X lam j i (extAssign S a) -
            (r.1 : ℝ) * blockP E B X j i (extAssign S a)) =
        ∏ p : S, Real.exp (u * sTerm E lam (blockX X j) p.1 (val3 (a p)) -
            (r.1 : ℝ) * pTerm E (blockX X j) p.1 (val3 (a p))) := by
      rw [← Real.exp_sum]
      congr 1
      unfold blockS blockP blockD sTerm pTerm dTerm
      dsimp only
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_attach S]
      apply Finset.sum_congr rfl; intro ⟨p, hp⟩ _; simp [extAssign, hp]; ring
    have hZ_prod : blockZExp E B X u lam r j i =
        ∏ p : S, expFactorSingle E lam (blockX X j) u r p.1 := by
      unfold blockZExp; exact (Finset.prod_attach S _).symm
    have hreal_prod :
        (∏ p : S, probR E r p.1 (val3 (a p))) *
          (Real.exp (u * blockS E B X lam j i (extAssign S a) -
              (r.1 : ℝ) * blockP E B X j i (extAssign S a)) /
            blockZExp E B X u lam r j i) =
        ∏ p : S, tiltProb E lam (blockX X j) u r p.1 (val3 (a p)) := by
      rw [hexp_real, hZ_prod, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro p _; unfold tiltProb; ring
    have hcexp_prod :
        Complex.exp (Complex.I * (τ : ℂ) * (blockS E B X lam j i (extAssign S a) : ℂ)) =
        ∏ p : S, Complex.exp (Complex.I * (τ : ℂ) * (sTerm E lam (blockX X j) p.1 (val3 (a p)) : ℂ)) := by
      rw [hS_sum, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    have hreal_c :
        (∏ p : S, (probR E r p.1 (val3 (a p)) : ℂ)) *
          ((Real.exp (u * blockS E B X lam j i (extAssign S a) -
              (r.1 : ℝ) * blockP E B X j i (extAssign S a)) : ℂ) /
            (blockZExp E B X u lam r j i : ℂ)) =
        ∏ p : S, (tiltProb E lam (blockX X j) u r p.1 (val3 (a p)) : ℂ) := by
      rw [← Complex.ofReal_prod, ← Complex.ofReal_div, ← Complex.ofReal_mul, hreal_prod, Complex.ofReal_prod]
    rw [Complex.ofReal_prod, hreal_c, hcexp_prod, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Finset.prod_attach S (fun p => tiltCF_single E lam (blockX X j) u r p τ)]
  unfold tiltCF_single
  exact (Fintype.prod_sum (fun (p : S) (i : Fin 3) =>
    (tiltProb E lam (blockX X j) u r p.1 (val3 i) : ℂ) *
      Complex.exp (Complex.I * (τ : ℂ) * (sTerm E lam (blockX X j) p.1 (val3 i) : ℂ)))).symm

/-! ## 2. Quantitative asymptotics for `tiltProb` at large primes `p ≥ P₀(K)` -/

set_option maxHeartbeats 800000 in
/-- Explicit threshold `P₀(K)` and uniform asymptotics for `tiltProb` at `p ≥ P₀(K)`:
- `|expFactorSingle - 1| ≤ C_e / p ≤ 1 / 2`;
- `|tiltProb 0 - c_p^{-u λ} / p| ≤ C_t / (p √p)`;
- `|tiltProb 1 + tiltProb (-1) - 1| ≤ C_t / p`;
- `|tiltProb 1 - tiltProb (-1) - ((r + (u - r) w(p)) a_p / √p)| ≤ C_t / p`;
- `|2 * tiltProb 1 * tiltProb (-1) - 1/2| ≤ C_t / √p`. -/
lemma tiltProb_asymptotics (E : ShortEllipticCurve) {K : ℝ} (hK : 1 ≤ K) :
    ∃ (P₀ : ℕ) (C_t : ℝ), 40 ≤ P₀ ∧ 0 < C_t ∧
      ∀ x_j u lam : ℝ, 2 ≤ x_j → 0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
      ∀ r : Fin 2, ∀ p : ℕ, P₀ ≤ p → |E.ap p| ≤ 2 →
        (E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4) →
        |tiltProb E lam x_j u r p 0 - (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ)| ≤
          C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) ∧
        |tiltProb E lam x_j u r p 1 + tiltProb E lam x_j u r p (-1) - 1| ≤ C_t / (p : ℝ) ∧
        |tiltProb E lam x_j u r p 1 - tiltProb E lam x_j u r p (-1) -
          ((r.1 : ℝ) + (u - (r.1 : ℝ)) * wSmooth x_j p) * E.ap p / Real.sqrt (p : ℝ)| ≤
          C_t / (p : ℝ) ∧
        |2 * tiltProb E lam x_j u r p 1 * tiltProb E lam x_j u r p (-1) - 1 / 2| ≤
          C_t / Real.sqrt (p : ℝ) := by
  let C_ef : ℝ := 1000 * Real.exp (6 * (K + 1)) + 32 * (K + 1) ^ 2
  let P₀ : ℕ := max 40 (⌈4 * C_ef⌉₊)
  let C_t : ℝ := 200 * C_ef + 200 * Real.exp (6 * (K + 1)) + 500
  refine ⟨P₀, C_t, le_max_left _ _, by positivity, ?_⟩
  intro x_j u lam hxj hu0 huK hlam0 hlam1 r p hp hap hcp
  have hp40 : 40 ≤ p := le_trans (le_max_left _ _) hp
  have hpR : (40 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp40
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsqp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqp_ge6 : 6 ≤ Real.sqrt (p : ℝ) := by
    have : Real.sqrt 36 ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have h36 : Real.sqrt 36 = 6 := by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hp_big : 4 * C_ef ≤ (p : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hp)
  obtain ⟨hp0, hpm_sum, hpm_diff⟩ := probR_asymptotics E r hp40 hap
  have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := by fin_cases r <;> norm_num
  have hr1 : (r.1 : ℝ) ≤ 1 := by fin_cases r <;> norm_num
  let α : ℝ := u - (r.1 : ℝ)
  have hα_abs : |α| ≤ K + 1 := by rw [abs_le]; constructor <;> dsimp only [α] <;> linarith
  have hcp_pos : (0 : ℝ) < (E.cp p : ℝ) := by rcases hcp with h | h | h <;> rw [h] <;> norm_num
  have hcp1 : (1 : ℝ) ≤ (E.cp p : ℝ) := by rcases hcp with h | h | h <;> rw [h] <;> norm_num
  have hcp_le1 : (E.cp p : ℝ) ^ (-(u * lam)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hcp1 (neg_nonpos.mpr (mul_nonneg hu0 hlam0))
  have hcp_nn : 0 ≤ (E.cp p : ℝ) ^ (-(u * lam)) := Real.rpow_nonneg hcp_pos.le _
  -- Step 1: |expFactorSingle - 1| ≤ C_ef / p ≤ 1/4, so expFactorSingle ≥ 3/4
  have hEF_sub1 : |expFactorSingle E lam x_j u r p - 1| ≤ C_ef / (p : ℝ) := by
    have h1 := expFactorSingle_approx E r hxj hK hu0 huK hlam0 hlam1 hp40 hap hcp
    have hmu_le : |muTermSmooth E lam x_j u r p| ≤ 32 * (K + 1) ^ 2 / (p : ℝ) := by
      have hap2 : (E.ap p) ^ 2 ≤ 4 := by
        have := sq_le_sq.mpr (show |E.ap p| ≤ |(2 : ℝ)| by simpa using hap); linarith
      have hap2_sub : |(E.ap p) ^ 2 - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith [sq_nonneg (E.ap p)]
      have hw1_nn := wSmooth_nonneg x_j p
      have hw1_le := wSmooth_le_one (x := x_j) (by linarith) (by omega : 1 ≤ p)
      have hw2_nn := wSmooth_nonneg x_j (p ^ 2)
      have hw2_le := wSmooth_le_one (x := x_j) (by linarith) (Nat.one_le_pow 2 p (by omega))
      have hcp_abs : |(E.cp p : ℝ) ^ (-(u * lam)) - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      unfold muTermSmooth
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (p : ℝ)), one_div_mul_eq_div]
      apply div_le_div_of_nonneg_right _ hp_pos.le
      have b1 : |(r.1 : ℝ) * (u - (r.1 : ℝ)) * (E.ap p) ^ 2 * wSmooth x_j p| ≤ 4 * (K + 1) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr0,
          abs_of_nonneg (a := (E.ap p) ^ 2) (sq_nonneg _), abs_of_nonneg hw1_nn]
        calc (r.1 : ℝ) * |u - (r.1 : ℝ)| * (E.ap p) ^ 2 * wSmooth x_j p
            ≤ 1 * (K + 1) * 4 * 1 := by
              apply mul_le_mul _ hw1_le hw1_nn (by positivity)
              apply mul_le_mul _ hap2 (sq_nonneg _) (by positivity)
              exact mul_le_mul hr1 hα_abs (abs_nonneg _) (by norm_num)
          _ = 4 * (K + 1) := by ring
      have b2 : |((u - (r.1 : ℝ)) / 2) * ((E.ap p) ^ 2 - 2) * wSmooth x_j (p ^ 2)| ≤ K + 1 := by
        rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hw2_nn]
        calc |u - (r.1 : ℝ)| / 2 * |(E.ap p) ^ 2 - 2| * wSmooth x_j (p ^ 2)
            ≤ (K + 1) / 2 * 2 * 1 := by
              apply mul_le_mul _ hw2_le hw2_nn (by positivity)
              exact mul_le_mul (div_le_div_of_nonneg_right hα_abs (by norm_num)) hap2_sub
                (abs_nonneg _) (by positivity)
          _ = K + 1 := by ring
      have b3 : |((u - (r.1 : ℝ)) ^ 2 / 2) * (E.ap p) ^ 2 * (wSmooth x_j p) ^ 2| ≤ 2 * (K + 1) ^ 2 := by
        rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow,
          abs_of_nonneg (a := (E.ap p) ^ 2) (sq_nonneg _),
          abs_of_nonneg (a := (wSmooth x_j p) ^ 2) (sq_nonneg _)]
        calc |u - (r.1 : ℝ)| ^ 2 / 2 * (E.ap p) ^ 2 * (wSmooth x_j p) ^ 2
            ≤ (K + 1) ^ 2 / 2 * 4 * 1 := by
              apply mul_le_mul _ (by nlinarith) (sq_nonneg _) (by positivity)
              exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hα_abs 2)
                (by norm_num)) hap2 (sq_nonneg _) (by positivity)
          _ = 2 * (K + 1) ^ 2 := by ring
      have t1 := abs_add_le
        ((r.1 : ℝ) * (u - (r.1 : ℝ)) * (E.ap p) ^ 2 * wSmooth x_j p +
         ((u - (r.1 : ℝ)) / 2) * ((E.ap p) ^ 2 - 2) * wSmooth x_j (p ^ 2) +
         ((u - (r.1 : ℝ)) ^ 2 / 2) * (E.ap p) ^ 2 * (wSmooth x_j p) ^ 2)
        ((E.cp p : ℝ) ^ (-(u * lam)) - 1)
      have t2 := abs_add_le
        ((r.1 : ℝ) * (u - (r.1 : ℝ)) * (E.ap p) ^ 2 * wSmooth x_j p +
         ((u - (r.1 : ℝ)) / 2) * ((E.ap p) ^ 2 - 2) * wSmooth x_j (p ^ 2))
        (((u - (r.1 : ℝ)) ^ 2 / 2) * (E.ap p) ^ 2 * (wSmooth x_j p) ^ 2)
      have t3 := abs_add_le
        ((r.1 : ℝ) * (u - (r.1 : ℝ)) * (E.ap p) ^ 2 * wSmooth x_j p)
        (((u - (r.1 : ℝ)) / 2) * ((E.ap p) ^ 2 - 2) * wSmooth x_j (p ^ 2))
      nlinarith
    have hdiv_sq : 1000 * Real.exp (6 * (K + 1)) / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
        1000 * Real.exp (6 * (K + 1)) / (p : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hp_pos (by nlinarith)
    have htri : |expFactorSingle E lam x_j u r p - 1| ≤
        |expFactorSingle E lam x_j u r p - (1 + muTermSmooth E lam x_j u r p)| +
        |muTermSmooth E lam x_j u r p| := by
      have : expFactorSingle E lam x_j u r p - 1 =
          (expFactorSingle E lam x_j u r p - (1 + muTermSmooth E lam x_j u r p)) +
          muTermSmooth E lam x_j u r p := by ring
      rw [this]; exact abs_add_le _ _
    have hcomb : 1000 * Real.exp (6 * (K + 1)) / (p : ℝ) + 32 * (K + 1) ^ 2 / (p : ℝ) =
        C_ef / (p : ℝ) := by dsimp only [C_ef]; ring
    linarith
  have hEF_ge : 1 / 2 ≤ expFactorSingle E lam x_j u r p := by
    have h1 : C_ef / (p : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hp_pos]; linarith
    linarith [(abs_le.mp hEF_sub1).1]
  have hEF_pos : 0 < expFactorSingle E lam x_j u r p := by linarith
  -- Bound 1: |tiltProb 0 - c_p^{-u λ} / p| ≤ C_t / (p √p)
  have ht0 : |tiltProb E lam x_j u r p 0 - (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ)| ≤
      C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    have ht0_eq : tiltProb E lam x_j u r p 0 =
        probR E r p 0 * (E.cp p : ℝ) ^ (-(u * lam)) / expFactorSingle E lam x_j u r p := by
      unfold tiltProb sTerm
      rw [pTerm_zero, dTerm_zero]
      have hexp : Real.exp (u * (0 - lam * Real.log (E.cp p : ℝ)) - (r.1 : ℝ) * 0) =
          (E.cp p : ℝ) ^ (-(u * lam)) := by
        rw [Real.rpow_def_of_pos hcp_pos]; congr 1; ring
      rw [hexp]
    rw [ht0_eq]
    have hsplit :
        probR E r p 0 * (E.cp p : ℝ) ^ (-(u * lam)) / expFactorSingle E lam x_j u r p -
          (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ) =
        ((probR E r p 0 - 1 / (p : ℝ)) * (E.cp p : ℝ) ^ (-(u * lam))) / expFactorSingle E lam x_j u r p +
        ((1 - expFactorSingle E lam x_j u r p) * (E.cp p : ℝ) ^ (-(u * lam))) /
          ((p : ℝ) * expFactorSingle E lam x_j u r p) := by
      field_simp [hp_pos.ne', hEF_pos.ne']; ring
    rw [hsplit]
    have h1 : |((probR E r p 0 - 1 / (p : ℝ)) * (E.cp p : ℝ) ^ (-(u * lam))) /
        expFactorSingle E lam x_j u r p| ≤ 80 / (p : ℝ) ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos hEF_pos, abs_of_nonneg hcp_nn]
      calc |probR E r p 0 - 1 / (p : ℝ)| * (E.cp p : ℝ) ^ (-(u * lam)) / expFactorSingle E lam x_j u r p
          ≤ (40 / (p : ℝ) ^ 2 * 1) / (1 / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul hp0 hcp_le1 hcp_nn (by positivity))
              (by norm_num) hEF_ge
        _ = 80 / (p : ℝ) ^ 2 := by ring
    have h2 : |((1 - expFactorSingle E lam x_j u r p) * (E.cp p : ℝ) ^ (-(u * lam))) /
        ((p : ℝ) * expFactorSingle E lam x_j u r p)| ≤ 2 * C_ef / (p : ℝ) ^ 2 := by
      rw [abs_div, abs_mul, abs_sub_comm 1 _, abs_of_nonneg hcp_nn,
        abs_of_pos (mul_pos hp_pos hEF_pos)]
      calc |expFactorSingle E lam x_j u r p - 1| * (E.cp p : ℝ) ^ (-(u * lam)) /
            ((p : ℝ) * expFactorSingle E lam x_j u r p)
          ≤ (C_ef / (p : ℝ) * 1) / ((p : ℝ) * (1 / 2)) :=
            div_le_div₀ (by positivity) (mul_le_mul hEF_sub1 hcp_le1 hcp_nn (by positivity))
              (by positivity) (mul_le_mul_of_nonneg_left hEF_ge hp_pos.le)
        _ = 2 * C_ef / (p : ℝ) ^ 2 := by field_simp [hp_pos.ne']
    have hinv : (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) :=
      inv_sq_le_inv_mul_sqrt (by linarith)
    have htri := abs_add_le
      (((probR E r p 0 - 1 / (p : ℝ)) * (E.cp p : ℝ) ^ (-(u * lam))) / expFactorSingle E lam x_j u r p)
      (((1 - expFactorSingle E lam x_j u r p) * (E.cp p : ℝ) ^ (-(u * lam))) / ((p : ℝ) * expFactorSingle E lam x_j u r p))
    calc _ ≤ 80 / (p : ℝ) ^ 2 + 2 * C_ef / (p : ℝ) ^ 2 := by linarith
      _ = (80 + 2 * C_ef) * (1 / (p : ℝ) ^ 2) := by ring
      _ ≤ (80 + 2 * C_ef) * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (80 + 2 * C_ef) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
      _ ≤ C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) :=
          div_le_div_of_nonneg_right (by
            have hCef_pos : 0 < C_ef := by dsimp only [C_ef]; positivity
            dsimp only [C_t]; linarith [Real.exp_pos (6 * (K + 1))]) (by positivity)
  -- Bound 2: |tiltProb 1 + tiltProb (-1) - 1| = tiltProb 0 ≤ C_t / p
  have ht_sum1 : tiltProb E lam x_j u r p 0 + tiltProb E lam x_j u r p 1 +
      tiltProb E lam x_j u r p (-1) = 1 := by
    have h := tiltProb_sum_one E lam x_j u r (by omega) hap
    have hv0 : val3 0 = 0 := rfl; have hv1 : val3 1 = 1 := rfl; have hv2 : val3 2 = -1 := rfl
    rw [Fin.sum_univ_three, hv0, hv1, hv2] at h; exact h
  have ht0_le : tiltProb E lam x_j u r p 0 ≤ (1 + C_t / 6) / (p : ℝ) := by
    have h1 := (abs_le.mp ht0).2
    have h2 : (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ) ≤ 1 / (p : ℝ) :=
      div_le_div_of_nonneg_right hcp_le1 hp_pos.le
    have h3 : C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ (C_t / 6) / (p : ℝ) := by
      have heq : (C_t / 6) / (p : ℝ) = C_t / ((p : ℝ) * 6) := by ring
      rw [heq]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hsqp_ge6 hp_pos.le)
    have hadd : 1 / (p : ℝ) + (C_t / 6) / (p : ℝ) = (1 + C_t / 6) / (p : ℝ) := by ring
    linarith
  have htsum : |tiltProb E lam x_j u r p 1 + tiltProb E lam x_j u r p (-1) - 1| ≤ C_t / (p : ℝ) := by
    have heq : tiltProb E lam x_j u r p 1 + tiltProb E lam x_j u r p (-1) - 1 =
        -tiltProb E lam x_j u r p 0 := by linarith
    rw [heq, abs_neg, abs_of_nonneg (tiltProb_nonneg E lam x_j u r (by omega) hap 0)]
    exact le_trans ht0_le (div_le_div_of_nonneg_right (by
      have hCef_pos : 0 < C_ef := by dsimp only [C_ef]; positivity
      dsimp only [C_t]; linarith [Real.exp_pos (6 * (K + 1))]) hp_pos.le)
  -- Bound 3: |tiltProb 1 - tiltProb (-1) - (r + (u - r) w(p)) a_p / √p| ≤ C_t / p
  let A : ℝ := E.ap p / Real.sqrt (p : ℝ) * wSmooth x_j p
  let B2 : ℝ := ((E.ap p) ^ 2 - 2) / (2 * (p : ℝ)) * wSmooth x_j (p ^ 2)
  have hA_abs : |A| ≤ 2 / Real.sqrt (p : ℝ) := by
    dsimp only [A]
    have hwnn := wSmooth_nonneg x_j p
    have hwle := wSmooth_le_one (x := x_j) (by linarith) (by omega : 1 ≤ p)
    rw [abs_mul, abs_div, abs_of_pos hsqp_pos, abs_of_nonneg hwnn]
    calc |E.ap p| / Real.sqrt (p : ℝ) * wSmooth x_j p
        ≤ (2 / Real.sqrt (p : ℝ)) * 1 := mul_le_mul (div_le_div_of_nonneg_right hap hsqp_pos.le) hwle hwnn (by positivity)
      _ = 2 / Real.sqrt (p : ℝ) := mul_one _
  have hB2_abs : |B2| ≤ 1 / (p : ℝ) := by
    dsimp only [B2]
    have hwnn := wSmooth_nonneg x_j (p ^ 2)
    have hwle := wSmooth_le_one (x := x_j) (by linarith) (Nat.one_le_pow 2 p (by omega))
    have hapsq : |(E.ap p) ^ 2 - 2| ≤ 2 := by
      have h1 : (E.ap p) ^ 2 ≤ 4 := by
        have := sq_le_sq.mpr (show |E.ap p| ≤ |(2 : ℝ)| by simpa using hap); linarith
      rw [abs_le]; constructor <;> linarith [sq_nonneg (E.ap p)]
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ)), abs_of_nonneg hwnn]
    calc |(E.ap p) ^ 2 - 2| / (2 * (p : ℝ)) * wSmooth x_j (p ^ 2)
        ≤ (2 / (2 * (p : ℝ))) * 1 := mul_le_mul (div_le_div_of_nonneg_right hapsq (by positivity)) hwle hwnn (by positivity)
      _ = 1 / (p : ℝ) := by field_simp [hp_pos.ne']
  have hexp_lin : ∀ t : ℝ, |t| ≤ 3 * (K + 1) / Real.sqrt (p : ℝ) →
      |Real.exp t - (1 + t)| ≤ 5 * Real.exp (6 * (K + 1)) / (p : ℝ) := by
    intro t ht
    have h1 := abs_taylorPoly_sub_exp_le 1 t
    have ht1 : taylorPoly 1 t = 1 + t := by simp [taylorPoly, Finset.sum_range_succ, Nat.factorial]
    rw [ht1, abs_sub_comm] at h1
    have h2f : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rw [h2f] at h1
    have ht_le : |t| ≤ 3 * (K + 1) := by
      calc |t| ≤ 3 * (K + 1) / Real.sqrt (p : ℝ) := ht
        _ ≤ 3 * (K + 1) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        _ = 3 * (K + 1) := div_one _
    have ht2 : |t| ^ 2 ≤ 9 * (K + 1) ^ 2 / (p : ℝ) := by
      calc |t| ^ 2 ≤ (3 * (K + 1) / Real.sqrt (p : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
        _ = 9 * (K + 1) ^ 2 / (p : ℝ) := by rw [div_pow, mul_pow, Real.sq_sqrt hp_pos.le]; norm_num
    have hK2 : (K + 1) ^ 2 ≤ Real.exp (3 * (K + 1)) := by
      have hK1 : K + 1 ≤ Real.exp (K + 1) := by linarith [Real.add_one_le_exp (K + 1)]
      calc (K + 1) ^ 2 ≤ (Real.exp (K + 1)) ^ 2 := pow_le_pow_left₀ (by linarith) hK1 2
        _ = Real.exp (2 * (K + 1)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
        _ ≤ Real.exp (3 * (K + 1)) := Real.exp_le_exp.mpr (by linarith)
    calc |Real.exp t - (1 + t)| ≤ |t| ^ 2 / 2 * Real.exp |t| := h1
      _ ≤ (9 * (K + 1) ^ 2 / (p : ℝ) / 2) * Real.exp (3 * (K + 1)) :=
          mul_le_mul (div_le_div_of_nonneg_right ht2 (by norm_num))
            (Real.exp_le_exp.mpr ht_le) (Real.exp_pos _).le (by positivity)
      _ ≤ (5 * Real.exp (3 * (K + 1)) / (p : ℝ)) * Real.exp (3 * (K + 1)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have h95 : 9 * (K + 1) ^ 2 / 2 ≤ 5 * Real.exp (3 * (K + 1)) := by
            linarith [hK2, Real.exp_pos (3 * (K + 1))]
          calc 9 * (K + 1) ^ 2 / (p : ℝ) / 2 = (9 * (K + 1) ^ 2 / 2) / (p : ℝ) := by ring
            _ ≤ 5 * Real.exp (3 * (K + 1)) / (p : ℝ) := div_le_div_of_nonneg_right h95 hp_pos.le
      _ = 5 * Real.exp (6 * (K + 1)) / (p : ℝ) := by
          have : Real.exp (3 * (K + 1)) * Real.exp (3 * (K + 1)) = Real.exp (6 * (K + 1)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc _ = 5 * (Real.exp (3 * (K + 1)) * Real.exp (3 * (K + 1))) / (p : ℝ) := by ring
            _ = _ := by rw [this]
  have hAB1 : |α * (A + B2)| ≤ 3 * (K + 1) / Real.sqrt (p : ℝ) := by
    rw [abs_mul]
    have h1 : 1 / (p : ℝ) ≤ 1 / Real.sqrt (p : ℝ) :=
      one_div_le_one_div_of_le hsqp_pos (sqrt_le_self_of_one_le (by linarith))
    have h2 : |A + B2| ≤ 3 / Real.sqrt (p : ℝ) := by
      have := abs_add_le A B2
      have hadd : 2 / Real.sqrt (p : ℝ) + 1 / Real.sqrt (p : ℝ) = 3 / Real.sqrt (p : ℝ) := by ring
      linarith
    calc |α| * |A + B2| ≤ (K + 1) * (3 / Real.sqrt (p : ℝ)) := mul_le_mul hα_abs h2 (abs_nonneg _) (by linarith)
      _ = 3 * (K + 1) / Real.sqrt (p : ℝ) := by ring
  have hABm1 : |α * (-A + B2)| ≤ 3 * (K + 1) / Real.sqrt (p : ℝ) := by
    rw [abs_mul]
    have h1 : 1 / (p : ℝ) ≤ 1 / Real.sqrt (p : ℝ) :=
      one_div_le_one_div_of_le hsqp_pos (sqrt_le_self_of_one_le (by linarith))
    have h2 : |-A + B2| ≤ 3 / Real.sqrt (p : ℝ) := by
      have := abs_add_le (-A) B2; rw [abs_neg] at this
      have hadd : 2 / Real.sqrt (p : ℝ) + 1 / Real.sqrt (p : ℝ) = 3 / Real.sqrt (p : ℝ) := by ring
      linarith
    calc |α| * |-A + B2| ≤ (K + 1) * (3 / Real.sqrt (p : ℝ)) := mul_le_mul hα_abs h2 (abs_nonneg _) (by linarith)
      _ = 3 * (K + 1) / Real.sqrt (p : ℝ) := by ring
  have hnum_diff :
      |probR E r p 1 * Real.exp (α * (A + B2)) - probR E r p (-1) * Real.exp (α * (-A + B2)) -
        ((r.1 : ℝ) + α * wSmooth x_j p) * E.ap p / Real.sqrt (p : ℝ)| ≤
      (20 * Real.exp (6 * (K + 1)) + 30) / (p : ℝ) := by
    set P1 := probR E r p 1
    set Pm1 := probR E r p (-1)
    have hP1_nn := probR_nonneg E r (by omega : 3 ≤ p) hap 1
    have hPm1_nn := probR_nonneg E r (by omega : 3 ≤ p) hap (-1)
    have hPsum_le1 : P1 + Pm1 ≤ 1 := by
      have h0nn := probR_nonneg E r (by omega : 3 ≤ p) hap 0
      have hsum1 := probR_sum_one E r (by omega : 3 ≤ p) hap
      have hv0 : val3 0 = 0 := rfl; have hv1 : val3 1 = 1 := rfl; have hv2 : val3 2 = -1 := rfl
      rw [Fin.sum_univ_three, hv0, hv1, hv2] at hsum1; linarith
    have hPdiff_le1 : |P1 - Pm1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hPsum_sub1 : |P1 + Pm1 - 1| ≤ 2 / (p : ℝ) := by
      have heq : P1 + Pm1 - 1 = (P1 + Pm1 - (1 - 1 / (p : ℝ))) - 1 / (p : ℝ) := by ring
      rw [heq]
      have h1 : 40 / (p : ℝ) ^ 2 ≤ 1 / (p : ℝ) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hp_pos) hp_pos]; nlinarith
      have hadd : 1 / (p : ℝ) + 1 / (p : ℝ) = 2 / (p : ℝ) := by ring
      linarith [abs_sub (P1 + Pm1 - (1 - 1 / (p : ℝ))) (1 / (p : ℝ)),
        show |1 / (p : ℝ)| = 1 / (p : ℝ) from abs_of_pos (by positivity)]
    have hmain_eq : ((r.1 : ℝ) + α * wSmooth x_j p) * E.ap p / Real.sqrt (p : ℝ) =
        (r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ) + α * A := by dsimp only [A]; ring
    rw [hmain_eq]
    have hsplit :
        P1 * Real.exp (α * (A + B2)) - Pm1 * Real.exp (α * (-A + B2)) -
          ((r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ) + α * A) =
        (P1 * (Real.exp (α * (A + B2)) - (1 + α * (A + B2))) -
         Pm1 * (Real.exp (α * (-A + B2)) - (1 + α * (-A + B2)))) +
        (P1 - Pm1 - (r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ)) +
        (P1 + Pm1 - 1) * (α * A) + (P1 - Pm1) * (α * B2) := by ring
    rw [hsplit]
    have b1 : |P1 * (Real.exp (α * (A + B2)) - (1 + α * (A + B2))) -
        Pm1 * (Real.exp (α * (-A + B2)) - (1 + α * (-A + B2)))| ≤
        5 * Real.exp (6 * (K + 1)) / (p : ℝ) := by
      calc _ ≤ |P1 * (Real.exp (α * (A + B2)) - (1 + α * (A + B2)))| +
               |Pm1 * (Real.exp (α * (-A + B2)) - (1 + α * (-A + B2)))| := abs_sub _ _
        _ = P1 * |Real.exp (α * (A + B2)) - (1 + α * (A + B2))| +
            Pm1 * |Real.exp (α * (-A + B2)) - (1 + α * (-A + B2))| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hP1_nn, abs_of_nonneg hPm1_nn]
        _ ≤ (P1 + Pm1) * (5 * Real.exp (6 * (K + 1)) / (p : ℝ)) := by
            have := hexp_lin _ hAB1; have := hexp_lin _ hABm1; nlinarith
        _ ≤ 1 * (5 * Real.exp (6 * (K + 1)) / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hPsum_le1 (by positivity)
        _ = 5 * Real.exp (6 * (K + 1)) / (p : ℝ) := one_mul _
    have b2 : |P1 - Pm1 - (r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ)| ≤ 20 / (p : ℝ) := by
      calc _ ≤ 100 / ((p : ℝ) * Real.sqrt (p : ℝ)) := hpm_diff
        _ ≤ 100 / ((p : ℝ) * 6) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hsqp_ge6 hp_pos.le)
        _ ≤ 20 / (p : ℝ) := by rw [div_le_div_iff₀ (by positivity) hp_pos]; linarith
    have b3 : |(P1 + Pm1 - 1) * (α * A)| ≤ 4 * (K + 1) / (p : ℝ) := by
      rw [abs_mul, abs_mul]
      have hA2 : |A| ≤ 2 := le_trans hA_abs (by rw [div_le_iff₀ hsqp_pos]; linarith)
      calc |P1 + Pm1 - 1| * (|α| * |A|) ≤ (2 / (p : ℝ)) * ((K + 1) * 2) :=
            mul_le_mul hPsum_sub1 (mul_le_mul hα_abs hA2 (abs_nonneg _) (by linarith))
              (by positivity) (by positivity)
        _ = 4 * (K + 1) / (p : ℝ) := by ring
    have b4 : |(P1 - Pm1) * (α * B2)| ≤ (K + 1) / (p : ℝ) := by
      rw [abs_mul, abs_mul]
      calc |P1 - Pm1| * (|α| * |B2|) ≤ 1 * ((K + 1) * (1 / (p : ℝ))) :=
            mul_le_mul hPdiff_le1 (mul_le_mul hα_abs hB2_abs (abs_nonneg _) (by linarith))
              (by positivity) (by norm_num)
        _ = (K + 1) / (p : ℝ) := by ring
    have hK1_le : K + 1 ≤ Real.exp (6 * (K + 1)) := by linarith [Real.add_one_le_exp (6 * (K + 1))]
    have t1 := abs_add_le
      ((P1 * (Real.exp (α * (A + B2)) - (1 + α * (A + B2))) -
        Pm1 * (Real.exp (α * (-A + B2)) - (1 + α * (-A + B2)))) +
       (P1 - Pm1 - (r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ)) +
       (P1 + Pm1 - 1) * (α * A)) ((P1 - Pm1) * (α * B2))
    have t2 := abs_add_le
      ((P1 * (Real.exp (α * (A + B2)) - (1 + α * (A + B2))) -
        Pm1 * (Real.exp (α * (-A + B2)) - (1 + α * (-A + B2)))) +
       (P1 - Pm1 - (r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ)))
      ((P1 + Pm1 - 1) * (α * A))
    have t3 := abs_add_le
      (P1 * (Real.exp (α * (A + B2)) - (1 + α * (A + B2))) -
        Pm1 * (Real.exp (α * (-A + B2)) - (1 + α * (-A + B2))))
      (P1 - Pm1 - (r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ))
    have hsum_div :
        5 * Real.exp (6 * (K + 1)) / (p : ℝ) + 20 / (p : ℝ) + 4 * (K + 1) / (p : ℝ) + (K + 1) / (p : ℝ) =
        (5 * Real.exp (6 * (K + 1)) + 20 + 5 * (K + 1)) / (p : ℝ) := by ring
    have hnum_le : 5 * Real.exp (6 * (K + 1)) + 20 + 5 * (K + 1) ≤ 20 * Real.exp (6 * (K + 1)) + 30 := by
      linarith [Real.exp_pos (6 * (K + 1))]
    have hdiv_le := div_le_div_of_nonneg_right hnum_le hp_pos.le
    linarith
  have htdiff :
      |tiltProb E lam x_j u r p 1 - tiltProb E lam x_j u r p (-1) -
        ((r.1 : ℝ) + (u - (r.1 : ℝ)) * wSmooth x_j p) * E.ap p / Real.sqrt (p : ℝ)| ≤
      C_t / (p : ℝ) := by
    have hrew : tiltProb E lam x_j u r p 1 - tiltProb E lam x_j u r p (-1) =
        (probR E r p 1 * Real.exp (α * (A + B2)) - probR E r p (-1) * Real.exp (α * (-A + B2))) /
          expFactorSingle E lam x_j u r p := by
      unfold tiltProb sTerm
      rw [dTerm_pm E p (Or.inl rfl), dTerm_pm E p (Or.inr rfl), ← sub_div]
      have hp1 : pTerm E x_j p 1 = A + B2 := by simp [pTerm, A, B2]
      have hpm1 : pTerm E x_j p (-1) = -A + B2 := by simp [pTerm, A, B2]; ring
      rw [hp1, hpm1]; congr 1
      have h1 : u * (A + B2 - lam * 0) - (r.1 : ℝ) * (A + B2) = α * (A + B2) := by dsimp only [α]; ring
      have h2 : u * (-A + B2 - lam * 0) - (r.1 : ℝ) * (-A + B2) = α * (-A + B2) := by dsimp only [α]; ring
      rw [h1, h2]
    rw [hrew]
    set L := ((r.1 : ℝ) + α * wSmooth x_j p) * E.ap p / Real.sqrt (p : ℝ)
    have hL_abs : |L| ≤ 2 * (K + 2) := by
      dsimp only [L]
      have hw_nn := wSmooth_nonneg x_j p
      have hw_le := wSmooth_le_one (x := x_j) (by linarith) (by omega : 1 ≤ p)
      have hcoef : |(r.1 : ℝ) + α * wSmooth x_j p| ≤ K + 2 := by
        calc |(r.1 : ℝ) + α * wSmooth x_j p| ≤ |(r.1 : ℝ)| + |α * wSmooth x_j p| := abs_add_le _ _
          _ = (r.1 : ℝ) + |α| * wSmooth x_j p := by rw [abs_of_nonneg hr0, abs_mul, abs_of_nonneg hw_nn]
          _ ≤ 1 + (K + 1) * 1 := by linarith [mul_le_mul hα_abs hw_le hw_nn (by linarith)]
          _ = K + 2 := by ring
      rw [abs_div, abs_mul, abs_of_pos hsqp_pos]
      calc |(r.1 : ℝ) + α * wSmooth x_j p| * |E.ap p| / Real.sqrt (p : ℝ)
          ≤ (K + 2) * 2 / 1 := div_le_div₀ (by positivity) (mul_le_mul hcoef hap (abs_nonneg _) (by linarith))
            (by norm_num) (by linarith)
        _ = 2 * (K + 2) := by ring
    set N := probR E r p 1 * Real.exp (α * (A + B2)) - probR E r p (-1) * Real.exp (α * (-A + B2))
    have hsplit : N / expFactorSingle E lam x_j u r p - L =
        (N - L) / expFactorSingle E lam x_j u r p +
        L * (1 - expFactorSingle E lam x_j u r p) / expFactorSingle E lam x_j u r p := by
      field_simp [hEF_pos.ne']; ring
    rw [hsplit]
    have h1 : |(N - L) / expFactorSingle E lam x_j u r p| ≤
        (40 * Real.exp (6 * (K + 1)) + 60) / (p : ℝ) := by
      rw [abs_div, abs_of_pos hEF_pos]
      calc |N - L| / expFactorSingle E lam x_j u r p
          ≤ ((20 * Real.exp (6 * (K + 1)) + 30) / (p : ℝ)) / (1 / 2) :=
            div_le_div₀ (by positivity) hnum_diff (by norm_num) hEF_ge
        _ = (40 * Real.exp (6 * (K + 1)) + 60) / (p : ℝ) := by ring
    have h2 : |L * (1 - expFactorSingle E lam x_j u r p) / expFactorSingle E lam x_j u r p| ≤
        4 * (K + 2) * C_ef / (p : ℝ) := by
      rw [abs_div, abs_mul, abs_sub_comm 1 _, abs_of_pos hEF_pos]
      calc |L| * |expFactorSingle E lam x_j u r p - 1| / expFactorSingle E lam x_j u r p
          ≤ (2 * (K + 2) * (C_ef / (p : ℝ))) / (1 / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul hL_abs hEF_sub1 (abs_nonneg _) (by positivity))
              (by norm_num) hEF_ge
        _ = 4 * (K + 2) * C_ef / (p : ℝ) := by ring
    have htri := abs_add_le ((N - L) / expFactorSingle E lam x_j u r p)
      (L * (1 - expFactorSingle E lam x_j u r p) / expFactorSingle E lam x_j u r p)
    have hCef_pos : 0 < C_ef := by dsimp only [C_ef]; positivity
    have hCt_pos : 0 < C_t := by dsimp only [C_t]; positivity
    have hK2_le : 4 * (K + 2) * C_ef ≤ 200 * C_ef * Real.exp (6 * (K + 1)) := by
      have h1 : K + 2 ≤ 50 * Real.exp (6 * (K + 1)) := by linarith [Real.add_one_le_exp (6 * (K + 1))]
      nlinarith only [h1, hCef_pos]
    -- Wait: C_t = 200 * C_ef + 200 * exp(6(K+1)) + 500; use L ≤ 2(K+2)/√p directly!
    have hL_abs' : |L| ≤ 2 * (K + 2) / Real.sqrt (p : ℝ) := by
      dsimp only [L]
      have hw_nn := wSmooth_nonneg x_j p
      have hw_le := wSmooth_le_one (x := x_j) (by linarith) (by omega : 1 ≤ p)
      have hcoef : |(r.1 : ℝ) + α * wSmooth x_j p| ≤ K + 2 := by
        calc |(r.1 : ℝ) + α * wSmooth x_j p| ≤ |(r.1 : ℝ)| + |α * wSmooth x_j p| := abs_add_le _ _
          _ = (r.1 : ℝ) + |α| * wSmooth x_j p := by rw [abs_of_nonneg hr0, abs_mul, abs_of_nonneg hw_nn]
          _ ≤ 1 + (K + 1) * 1 := by linarith [mul_le_mul hα_abs hw_le hw_nn (by linarith)]
          _ = K + 2 := by ring
      rw [abs_div, abs_mul, abs_of_pos hsqp_pos]
      apply div_le_div_of_nonneg_right _ hsqp_pos.le
      calc |(r.1 : ℝ) + α * wSmooth x_j p| * |E.ap p| ≤ (K + 2) * 2 :=
            mul_le_mul hcoef hap (abs_nonneg _) (by linarith)
        _ = 2 * (K + 2) := by ring
    have hL_le1 : |L| ≤ 1 := by
      -- Since p ≥ 4 C_ef ≥ 4 * 32 * (K + 1)^2, √p ≥ 10 (K + 1) ≥ 2 (K + 2)!
      have hsq : 2 * (K + 2) ≤ Real.sqrt (p : ℝ) := by
        have h1 : (2 * (K + 2)) ^ 2 ≤ (p : ℝ) := by
          have h2 : 4 * (32 * (K + 1) ^ 2) ≤ (p : ℝ) := by
            have : 32 * (K + 1) ^ 2 ≤ C_ef := by dsimp only [C_ef]; linarith [Real.exp_pos (6 * (K + 1))]
            linarith
          nlinarith only [h2, hK]
        calc 2 * (K + 2) = Real.sqrt ((2 * (K + 2)) ^ 2) := (Real.sqrt_sq (by linarith)).symm
          _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt h1
      exact le_trans hL_abs' ((div_le_one hsqp_pos).mpr hsq)
    have h2' : |L * (1 - expFactorSingle E lam x_j u r p) / expFactorSingle E lam x_j u r p| ≤
        2 * C_ef / (p : ℝ) := by
      rw [abs_div, abs_mul, abs_sub_comm 1 _, abs_of_pos hEF_pos]
      calc |L| * |expFactorSingle E lam x_j u r p - 1| / expFactorSingle E lam x_j u r p
          ≤ (1 * (C_ef / (p : ℝ))) / (1 / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul hL_le1 hEF_sub1 (abs_nonneg _) (by norm_num))
              (by norm_num) hEF_ge
        _ = 2 * C_ef / (p : ℝ) := by ring
    have hsum_div : (40 * Real.exp (6 * (K + 1)) + 60) / (p : ℝ) + 2 * C_ef / (p : ℝ) =
        (40 * Real.exp (6 * (K + 1)) + 60 + 2 * C_ef) / (p : ℝ) := by ring
    have hnum_le : 40 * Real.exp (6 * (K + 1)) + 60 + 2 * C_ef ≤ C_t := by
      have hCef_pos : 0 < C_ef := by dsimp only [C_ef]; positivity
      dsimp only [C_t]; linarith [Real.exp_pos (6 * (K + 1))]
    have hdiv_le := div_le_div_of_nonneg_right hnum_le hp_pos.le
    linarith
  -- Bound 4: |2 * q1 * q2 - 1/2| = |(q1+q2)^2 - (q1-q2)^2 - 1| / 2 ≤ C_t / √p
  have hq12 : |2 * tiltProb E lam x_j u r p 1 * tiltProb E lam x_j u r p (-1) - 1 / 2| ≤
      C_t / Real.sqrt (p : ℝ) := by
    have hCt_pos : 0 < C_t := by dsimp only [C_t, C_ef]; positivity
    set q1 := tiltProb E lam x_j u r p 1
    set q2 := tiltProb E lam x_j u r p (-1)
    have hq1_nn := tiltProb_nonneg E lam x_j u r (by omega) hap 1
    have hq2_nn := tiltProb_nonneg E lam x_j u r (by omega) hap (-1)
    have hqsum_le1 : q1 + q2 ≤ 1 := by
      linarith [tiltProb_nonneg E lam x_j u r (by omega) hap 0]
    have hqdiff_abs : |q1 - q2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hid : 2 * q1 * q2 - 1 / 2 =
        ((q1 + q2 - 1) * (q1 + q2 + 1) - (q1 - q2) ^ 2) / 2 := by ring
    rw [hid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |(q1 + q2 - 1) * (q1 + q2 + 1)| ≤ 2 * C_t / (p : ℝ) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ q1 + q2 + 1 by linarith)]
      calc |q1 + q2 - 1| * (q1 + q2 + 1) ≤ (C_t / (p : ℝ)) * 2 :=
            mul_le_mul htsum (by linarith) (by linarith) (by positivity)
        _ = 2 * C_t / (p : ℝ) := by ring
    have h1' : 2 * C_t / (p : ℝ) ≤ (C_t / 3) / Real.sqrt (p : ℝ) := by
      rw [div_le_div_iff₀ hp_pos hsqp_pos]
      have hsq : Real.sqrt (p : ℝ) * 6 ≤ (p : ℝ) := by
        have := mul_le_mul_of_nonneg_left hsqp_ge6 hsqp_pos.le
        rw [Real.mul_self_sqrt hp_pos.le] at this; linarith
      nlinarith only [hsq, hCt_pos]
    have hdiff_le_sqp : |q1 - q2| ≤ (2 * (K + 2) + C_t / 6) / Real.sqrt (p : ℝ) := by
      have hw_nn := wSmooth_nonneg x_j p
      have hw_le := wSmooth_le_one (x := x_j) (by linarith) (by omega : 1 ≤ p)
      have hL : |((r.1 : ℝ) + α * wSmooth x_j p) * E.ap p / Real.sqrt (p : ℝ)| ≤
          2 * (K + 2) / Real.sqrt (p : ℝ) := by
        have hcoef : |(r.1 : ℝ) + α * wSmooth x_j p| ≤ K + 2 := by
          calc _ ≤ |(r.1 : ℝ)| + |α * wSmooth x_j p| := abs_add_le _ _
            _ = (r.1 : ℝ) + |α| * wSmooth x_j p := by rw [abs_of_nonneg hr0, abs_mul, abs_of_nonneg hw_nn]
            _ ≤ 1 + (K + 1) * 1 := by linarith [mul_le_mul hα_abs hw_le hw_nn (by linarith)]
            _ = K + 2 := by ring
        rw [abs_div, abs_mul, abs_of_pos hsqp_pos]
        apply div_le_div_of_nonneg_right _ hsqp_pos.le
        calc |(r.1 : ℝ) + α * wSmooth x_j p| * |E.ap p| ≤ (K + 2) * 2 :=
              mul_le_mul hcoef hap (abs_nonneg _) (by linarith)
          _ = 2 * (K + 2) := by ring
      have hCt_div : C_t / (p : ℝ) ≤ (C_t / 6) / Real.sqrt (p : ℝ) := by
        rw [div_le_div_iff₀ hp_pos hsqp_pos]
        have hsq : Real.sqrt (p : ℝ) * 6 ≤ (p : ℝ) := by
          have := mul_le_mul_of_nonneg_left hsqp_ge6 hsqp_pos.le
          rw [Real.mul_self_sqrt hp_pos.le] at this; linarith
        nlinarith only [hsq, hCt_pos]
      have htri := abs_sub_abs_le_abs_sub (q1 - q2)
        (((r.1 : ℝ) + α * wSmooth x_j p) * E.ap p / Real.sqrt (p : ℝ))
      have hadd : 2 * (K + 2) / Real.sqrt (p : ℝ) + (C_t / 6) / Real.sqrt (p : ℝ) =
          (2 * (K + 2) + C_t / 6) / Real.sqrt (p : ℝ) := by ring
      linarith
    have h2 : |(q1 - q2) ^ 2| ≤ (2 * (K + 2) + C_t / 6) / Real.sqrt (p : ℝ) := by
      rw [abs_pow, sq]
      calc |q1 - q2| * |q1 - q2| ≤ 1 * ((2 * (K + 2) + C_t / 6) / Real.sqrt (p : ℝ)) :=
            mul_le_mul hqdiff_abs hdiff_le_sqp (abs_nonneg _) (by norm_num)
        _ = (2 * (K + 2) + C_t / 6) / Real.sqrt (p : ℝ) := one_mul _
    have htri := abs_sub ((q1 + q2 - 1) * (q1 + q2 + 1)) ((q1 - q2) ^ 2)
    have hnum_le : (C_t / 3 + (2 * (K + 2) + C_t / 6)) / 2 ≤ C_t := by
      have hCef_pos : 0 < C_ef := by dsimp only [C_ef]; positivity
      have hK_le : 2 * (K + 2) ≤ C_t / 2 := by
        have : K + 1 ≤ Real.exp (6 * (K + 1)) := by linarith [Real.add_one_le_exp (6 * (K + 1))]
        dsimp only [C_t]; linarith [Real.exp_pos (6 * (K + 1))]
      linarith
    have hcomb : ((C_t / 3) / Real.sqrt (p : ℝ) + (2 * (K + 2) + C_t / 6) / Real.sqrt (p : ℝ)) / 2 =
        ((C_t / 3 + (2 * (K + 2) + C_t / 6)) / 2) / Real.sqrt (p : ℝ) := by ring
    have hdiv_le := div_le_div_of_nonneg_right hnum_le hsqp_pos.le
    linarith
  exact ⟨ht0, htsum, htdiff, hq12⟩

/-! ## 3. Frequency decay on Block 1: `‖φ_1^{exp}(τ)‖ ≤ C_cf * exp(-H_1 τ² / 2)` -/

set_option maxHeartbeats 800000 in
/-- Uniform frequency decay on Block 1 for `|τ| ≤ T`:
`‖∏_{p ∈ B_1} tiltCF_single E lam x_j u r p τ‖ ≤ C_cf * exp(-blockH X 1 * τ² / 2)`. -/
theorem block1_expCF_decay (E : ShortEllipticCurve) (B : Finset ℕ) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    (primes : PrimeSumCitedInput E B) {K T : ℝ} (hK : 1 ≤ K) (hT : 0 < T) :
    ∃ C_cf : ℝ, 0 < C_cf ∧
      ∀ X u lam τ : ℝ, 16 ≤ X → 240 ≤ logLog X →
      0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 → |τ| ≤ T →
      ∀ r : Fin 2, ∀ j : ℕ, 1 ≤ j →
        ‖∏ p ∈ primeBlock B X 1, tiltCF_single E lam (blockX X j) u r p τ‖ ≤
          C_cf * Real.exp (-(blockH X 1) * τ ^ 2 / 2) := by
  obtain ⟨P₀, C_t, hP0_40, hCt_pos, htilt⟩ := tiltProb_asymptotics E hK
  obtain ⟨C_ap, hCap_pos, hap_sum⟩ := eq_ar_prime_sum_ap E B primes
  obtain ⟨C_m1, hCm1_pos, hm1⟩ := primes.mertens_first
  let S_p32 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hS32_nn : 0 ≤ S_p32 := tsum_nonneg fun n => by positivity
  let C_rem : ℝ := 8 * T ^ 2 * C_t + 12 * T ^ 4
  let C_cf : ℝ := Real.exp (((P₀ : ℝ) * (4 * T ^ 2) + C_rem * S_p32 +
    T ^ 2 * (C_ap + 16 * C_m1)) / 2)
  refine ⟨C_cf, Real.exp_pos _, ?_⟩
  intro X u lam τ hX hH hu0 huK hlam0 hlam1 hτ r j hj
  have hx1 : 3 ≤ blockX X 1 := blockX_ge_three hX hH le_rfl
  have hxj : blockX X 1 ≤ blockX X j := blockX_mono hX hj
  have hxj2 : 2 ≤ blockX X j := by linarith
  let S1 := primeBlock B X 1
  have hS1_eq : S1 = Nat.primesLE ⌊blockX X 1⌋₊ \ B := by
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    have h := biUnion_primeBlock_eq B hX 1
    rw [hIcc1, Finset.singleton_biUnion] at h; exact h
  -- Single-prime squared modulus bound for p ∈ S1
  have hsq_pt : ∀ p ∈ S1,
      ‖tiltCF_single E lam (blockX X j) u r p τ‖ ^ 2 ≤
        Real.exp ((if p < P₀ then 4 * T ^ 2 else 0) +
          C_rem * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ -
          τ ^ 2 * (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 / (p : ℝ)) := by
    intro p hp
    obtain ⟨hpr, hpB⟩ := primeBlock_mem_props hp
    obtain ⟨hp3, hap⟩ := primeBlock_good h2B hhasse hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hsqp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
    have hap2 : (E.ap p) ^ 2 ≤ 4 := by
      have := sq_le_sq.mpr (show |E.ap p| ≤ |(2 : ℝ)| by simpa using hap); linarith
    have hw_nn := wSmooth_nonneg (blockX X j) p
    have hw_le := wSmooth_le_one (x := blockX X j) (by linarith) hpr.one_le
    by_cases hlt : p < P₀
    · rw [if_pos hlt]
      have h1 : ‖tiltCF_single E lam (blockX X j) u r p τ‖ ^ 2 ≤ 1 := by
        have hle := norm_tiltCF_single_le_one E lam (blockX X j) u r hp3 hap τ
        nlinarith only [hle, norm_nonneg (tiltCF_single E lam (blockX X j) u r p τ)]
      refine le_trans h1 (Real.one_le_exp ?_)
      have hτ2 : τ ^ 2 ≤ T ^ 2 := by rw [← sq_abs τ]; exact pow_le_pow_left₀ (abs_nonneg τ) hτ 2
      have hterm : τ ^ 2 * (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 / (p : ℝ) ≤ 4 * T ^ 2 := by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
        calc _ ≤ T ^ 2 * 4 * 1 / 1 := div_le_div₀ (by positivity)
              (mul_le_mul (mul_le_mul hτ2 hap2 (sq_nonneg _) (by positivity))
                (by nlinarith only [hw_nn, hw_le]) (sq_nonneg _) (by positivity)) (by norm_num) hp1
          _ = 4 * T ^ 2 := by ring
      linarith [show 0 ≤ C_rem * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ by positivity]
    · push Not at hlt
      rw [if_neg (by omega), zero_add]
      obtain ⟨_, _, _, hq12⟩ := htilt (blockX X j) u lam hxj2 hu0 huK hlam0 hlam1 r p hlt hap
        (hcp p hpr hpB)
      have hv0 : val3 0 = 0 := rfl; have hv1 : val3 1 = 1 := rfl; have hv2 : val3 2 = -1 := rfl
      have hsum1 : tiltProb E lam (blockX X j) u r p 0 + tiltProb E lam (blockX X j) u r p 1 +
          tiltProb E lam (blockX X j) u r p (-1) = 1 := by
        have h := tiltProb_sum_one E lam (blockX X j) u r hp3 hap
        rw [Fin.sum_univ_three, hv0, hv1, hv2] at h; exact h
      have hq0 := tiltProb_nonneg E lam (blockX X j) u r hp3 hap 0
      have hq1 := tiltProb_nonneg E lam (blockX X j) u r hp3 hap 1
      have hq2 := tiltProb_nonneg E lam (blockX X j) u r hp3 hap (-1)
      -- Use norm_three_point_cf_sq!
      have hcf_eq : tiltCF_single E lam (blockX X j) u r p τ =
          (tiltProb E lam (blockX X j) u r p 0 : ℂ) *
            Complex.exp (Complex.I * ((τ * sTerm E lam (blockX X j) p 0 : ℝ) : ℂ)) +
          (tiltProb E lam (blockX X j) u r p 1 : ℂ) *
            Complex.exp (Complex.I * ((τ * sTerm E lam (blockX X j) p 1 : ℝ) : ℂ)) +
          (tiltProb E lam (blockX X j) u r p (-1) : ℂ) *
            Complex.exp (Complex.I * ((τ * sTerm E lam (blockX X j) p (-1) : ℝ) : ℂ)) := by
        unfold tiltCF_single
        rw [Fin.sum_univ_three, hv0, hv1, hv2]
        simp only [Complex.ofReal_mul, mul_assoc]
      rw [hcf_eq, norm_three_point_cf_sq hsum1]
      have hcos01 : 0 ≤ 2 * tiltProb E lam (blockX X j) u r p 0 * tiltProb E lam (blockX X j) u r p 1 *
          (1 - Real.cos (τ * sTerm E lam (blockX X j) p 0 - τ * sTerm E lam (blockX X j) p 1)) :=
        mul_nonneg (by positivity) (by linarith [Real.cos_le_one (τ * sTerm E lam (blockX X j) p 0 - τ * sTerm E lam (blockX X j) p 1)])
      have hcos02 : 0 ≤ 2 * tiltProb E lam (blockX X j) u r p 0 * tiltProb E lam (blockX X j) u r p (-1) *
          (1 - Real.cos (τ * sTerm E lam (blockX X j) p 0 - τ * sTerm E lam (blockX X j) p (-1))) :=
        mul_nonneg (by positivity) (by linarith [Real.cos_le_one (τ * sTerm E lam (blockX X j) p 0 - τ * sTerm E lam (blockX X j) p (-1))])
      -- Compute θ = τ * (S_p(1) - S_p(-1)) = 2 τ a_p w(p) / √p
      let θ : ℝ := 2 * τ * E.ap p * wSmooth (blockX X j) p / Real.sqrt (p : ℝ)
      have hθ_eq : τ * sTerm E lam (blockX X j) p 1 - τ * sTerm E lam (blockX X j) p (-1) = θ := by
        unfold sTerm pTerm dTerm; dsimp only [θ]; ring
      rw [hθ_eq]
      have hcos12 := one_sub_cos_ge θ
      have hθ2 : θ ^ 2 / 2 = 2 * τ ^ 2 * (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 / (p : ℝ) := by
        dsimp only [θ]; rw [div_pow, Real.sq_sqrt hp_pos.le]; ring
      have hθ4 : θ ^ 4 / 24 ≤ 12 * T ^ 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
        have hθ_abs : |θ| ≤ 4 * T / Real.sqrt (p : ℝ) := by
          dsimp only [θ]
          rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos hsqp_pos, abs_of_nonneg hw_nn]
          apply div_le_div_of_nonneg_right _ hsqp_pos.le
          calc 2 * |τ| * |E.ap p| * wSmooth (blockX X j) p ≤ 2 * T * 2 * 1 := by
                apply mul_le_mul _ hw_le hw_nn (by positivity)
                exact mul_le_mul (mul_le_mul_of_nonneg_left hτ (by norm_num)) hap (abs_nonneg _) (by positivity)
            _ = 4 * T := by ring
        have h4 : θ ^ 4 ≤ 256 * T ^ 4 / (p : ℝ) ^ 2 := by
          have h1 : θ ^ 4 = |θ| ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
          rw [h1]
          calc |θ| ^ 4 ≤ (4 * T / Real.sqrt (p : ℝ)) ^ 4 := pow_le_pow_left₀ (abs_nonneg θ) hθ_abs 4
            _ = 256 * T ^ 4 / ((Real.sqrt (p : ℝ)) ^ 2) ^ 2 := by ring
            _ = 256 * T ^ 4 / (p : ℝ) ^ 2 := by rw [Real.sq_sqrt hp_pos.le]
        have hinv : 1 / (p : ℝ) ^ 2 ≤ 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) :=
          inv_sq_le_inv_mul_sqrt (by exact_mod_cast hpr.one_le)
        calc θ ^ 4 / 24 ≤ (256 * T ^ 4 / (p : ℝ) ^ 2) / 24 := div_le_div_of_nonneg_right h4 (by norm_num)
          _ = (256 / 24 * T ^ 4) * (1 / (p : ℝ) ^ 2) := by ring
          _ ≤ (12 * T ^ 4) * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
              mul_le_mul (by linarith only [pow_nonneg hT.le 4]) hinv (by positivity) (by positivity)
          _ = 12 * T ^ 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
      have hq12_le1 : 2 * tiltProb E lam (blockX X j) u r p 1 * tiltProb E lam (blockX X j) u r p (-1) ≤ 1 := by
        have hsum_le : tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1) ≤ 1 := by linarith
        nlinarith only [hsum_le, hq1, hq2, sq_nonneg (tiltProb E lam (blockX X j) u r p 1 - tiltProb E lam (blockX X j) u r p (-1))]
      have hq12_ge : 1 / 2 - C_t / Real.sqrt (p : ℝ) ≤
          2 * tiltProb E lam (blockX X j) u r p 1 * tiltProb E lam (blockX X j) u r p (-1) := by
        linarith [(abs_le.mp hq12).1]
      have hprod_lo :
          τ ^ 2 * (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 / (p : ℝ) -
            C_rem / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
          2 * tiltProb E lam (blockX X j) u r p 1 * tiltProb E lam (blockX X j) u r p (-1) *
            (1 - Real.cos θ) := by
        have h1 : 2 * tiltProb E lam (blockX X j) u r p 1 * tiltProb E lam (blockX X j) u r p (-1) *
            (θ ^ 2 / 2 - θ ^ 4 / 24) ≤
            2 * tiltProb E lam (blockX X j) u r p 1 * tiltProb E lam (blockX X j) u r p (-1) *
              (1 - Real.cos θ) :=
          mul_le_mul_of_nonneg_left hcos12 (by positivity)
        have h2 : 2 * tiltProb E lam (blockX X j) u r p 1 * tiltProb E lam (blockX X j) u r p (-1) *
            (θ ^ 4 / 24) ≤ 12 * T ^ 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          calc _ ≤ 1 * (12 * T ^ 4 / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
                mul_le_mul hq12_le1 hθ4 (by positivity) (by norm_num)
            _ = _ := one_mul _
        have h3 : (C_t / Real.sqrt (p : ℝ)) * (θ ^ 2 / 2) ≤
            8 * T ^ 2 * C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          rw [hθ2]
          have hτ2 : τ ^ 2 ≤ T ^ 2 := by rw [← sq_abs τ]; exact pow_le_pow_left₀ (abs_nonneg τ) hτ 2
          have hnum : 2 * τ ^ 2 * (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 ≤ 8 * T ^ 2 := by
            have h1 := mul_le_mul hτ2 hap2 (sq_nonneg _) (by positivity)
            have h2 : (wSmooth (blockX X j) p) ^ 2 ≤ 1 := by nlinarith only [hw_nn, hw_le]
            nlinarith only [h1, h2, sq_nonneg τ, sq_nonneg (E.ap p), sq_nonneg (wSmooth (blockX X j) p)]
          calc (C_t / Real.sqrt (p : ℝ)) * (2 * τ ^ 2 * (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 / (p : ℝ))
              ≤ (C_t / Real.sqrt (p : ℝ)) * (8 * T ^ 2 / (p : ℝ)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum hp_pos.le) (by positivity)
            _ = 8 * T ^ 2 * C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
        have h4 : (1 / 2 - C_t / Real.sqrt (p : ℝ)) * (θ ^ 2 / 2) ≤
            2 * tiltProb E lam (blockX X j) u r p 1 * tiltProb E lam (blockX X j) u r p (-1) * (θ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hq12_ge (by positivity)
        have h5 : (1 / 2) * (θ ^ 2 / 2) = τ ^ 2 * (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 / (p : ℝ) := by
          rw [hθ2]; ring
        have hcomb : 8 * T ^ 2 * C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) +
            12 * T ^ 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) =
            C_rem / ((p : ℝ) * Real.sqrt (p : ℝ)) := by dsimp only [C_rem]; ring
        linarith
      have hp32_eq : (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) * Real.sqrt (p : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        conv_rhs => arg 1; rw [← Real.rpow_one (p : ℝ)]
        rw [← Real.rpow_add hp_pos]; norm_num
      rw [hp32_eq, ← div_eq_mul_inv]
      have hle_lin : 1 - 2 * tiltProb E lam (blockX X j) u r p 0 * tiltProb E lam (blockX X j) u r p 1 *
            (1 - Real.cos (τ * sTerm E lam (blockX X j) p 0 - τ * sTerm E lam (blockX X j) p 1)) -
          2 * tiltProb E lam (blockX X j) u r p 0 * tiltProb E lam (blockX X j) u r p (-1) *
            (1 - Real.cos (τ * sTerm E lam (blockX X j) p 0 - τ * sTerm E lam (blockX X j) p (-1))) -
          2 * tiltProb E lam (blockX X j) u r p 1 * tiltProb E lam (blockX X j) u r p (-1) *
            (1 - Real.cos θ) ≤
          1 + (C_rem / ((p : ℝ) * Real.sqrt (p : ℝ)) -
            τ ^ 2 * (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 / (p : ℝ)) := by linarith
      exact le_trans hle_lin (by
        have h := Real.add_one_le_exp (C_rem / ((p : ℝ) * Real.sqrt (p : ℝ)) -
          τ ^ 2 * (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 / (p : ℝ))
        linarith)
  -- Multiply over p ∈ S1 and take square root!
  have hprod_sq :
      ‖∏ p ∈ S1, tiltCF_single E lam (blockX X j) u r p τ‖ ^ 2 ≤
        Real.exp ((P₀ : ℝ) * (4 * T ^ 2) + C_rem * S_p32 + T ^ 2 * (C_ap + 16 * C_m1) -
          blockH X 1 * τ ^ 2) := by
    rw [norm_prod, ← Finset.prod_pow]
    have hprod_le : ∏ p ∈ S1, ‖tiltCF_single E lam (blockX X j) u r p τ‖ ^ 2 ≤
        ∏ p ∈ S1, Real.exp ((if p < P₀ then 4 * T ^ 2 else 0) +
          C_rem * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ -
          τ ^ 2 * (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 / (p : ℝ)) := by
      have hall : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ S1) →
          ∏ p ∈ s, ‖tiltCF_single E lam (blockX X j) u r p τ‖ ^ 2 ≤
          ∏ p ∈ s, Real.exp ((if p < P₀ then 4 * T ^ 2 else 0) +
            C_rem * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ -
            τ ^ 2 * (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 / (p : ℝ)) := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a t ha ih =>
            intro hsub
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hsq_pt a (hsub a (Finset.mem_insert_self a t)))
              (ih fun p hp => hsub p (Finset.mem_insert_of_mem hp))
              (Finset.prod_nonneg fun _ _ => sq_nonneg _)
              (Real.exp_pos _).le
      exact hall S1 fun _ h => h
    refine le_trans hprod_le ?_
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsmall : ∑ p ∈ S1, (if p < P₀ then 4 * T ^ 2 else 0) ≤ (P₀ : ℝ) * (4 * T ^ 2) := by
      rw [← Finset.sum_filter]
      have hsub : S1.filter (· < P₀) ⊆ Finset.range P₀ := fun p hp =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      calc ∑ _p ∈ S1.filter (· < P₀), (4 * T ^ 2)
          = ((S1.filter (· < P₀)).card : ℝ) * (4 * T ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (P₀ : ℝ) * (4 * T ^ 2) := by
            have hc : (S1.filter (· < P₀)).card ≤ P₀ := by simpa using Finset.card_le_card hsub
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    have hrem : ∑ p ∈ S1, C_rem * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ C_rem * S_p32 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (inv_rpow_three_halves_summable.sum_le_tsum S1 fun _ _ => by positivity) (by positivity)
    -- Lower bound ∑_{p ∈ S1} a_p² w(p)² / p ≥ blockH X 1 - C_ap - 16 C_m1
    have hap_lo : blockH X 1 - (C_ap + 16 * C_m1) ≤
        ∑ p ∈ S1, (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 / (p : ℝ) := by
      have h1 := (abs_le.mp (hap_sum (blockX X 1) hx1)).1
      rw [← hS1_eq] at h1
      have hdiff : ∑ p ∈ S1, (E.ap p) ^ 2 / (p : ℝ) -
          ∑ p ∈ S1, (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 / (p : ℝ) ≤ 16 * C_m1 := by
        rw [← Finset.sum_sub_distrib]
        have hlogxj_pos : 0 < Real.log (blockX X j) := Real.log_pos (by linarith)
        have hlogx1_le : Real.log (blockX X 1) ≤ Real.log (blockX X j) :=
          Real.log_le_log (by linarith) hxj
        calc ∑ p ∈ S1, ((E.ap p) ^ 2 / (p : ℝ) - (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 / (p : ℝ))
            ≤ ∑ p ∈ S1, 16 * Real.log (p : ℝ) / ((p : ℝ) * Real.log (blockX X j)) := by
              apply Finset.sum_le_sum; intro p hp
              obtain ⟨hpr, _⟩ := primeBlock_mem_props hp
              obtain ⟨hp3, hap⟩ := primeBlock_good h2B hhasse hp
              have hap2 : (E.ap p) ^ 2 ≤ 4 := by
                have := sq_le_sq.mpr (show |E.ap p| ≤ |(2 : ℝ)| by simpa using hap); linarith
              obtain ⟨hw0, hw1⟩ := one_sub_wSmooth_sq_le hxj2 hpr.one_le
              have heq : (E.ap p) ^ 2 / (p : ℝ) - (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 / (p : ℝ) =
                  ((E.ap p) ^ 2 / (p : ℝ)) * (1 - (wSmooth (blockX X j) p) ^ 2) := by ring
              rw [heq]
              calc ((E.ap p) ^ 2 / (p : ℝ)) * (1 - (wSmooth (blockX X j) p) ^ 2)
                  ≤ (4 / (p : ℝ)) * (4 * Real.log (p : ℝ) / Real.log (blockX X j)) :=
                    mul_le_mul (div_le_div_of_nonneg_right hap2 (Nat.cast_nonneg p)) hw1 hw0 (by positivity)
                _ = 16 * Real.log (p : ℝ) / ((p : ℝ) * Real.log (blockX X j)) := by ring
          _ = (16 / Real.log (blockX X j)) * ∑ p ∈ S1, Real.log (p : ℝ) / (p : ℝ) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
          _ ≤ (16 / Real.log (blockX X j)) * (C_m1 * Real.log (blockX X 1)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [hS1_eq]
              calc ∑ p ∈ Nat.primesLE ⌊blockX X 1⌋₊ \ B, Real.log (p : ℝ) / (p : ℝ)
                  ≤ ∑ p ∈ Nat.primesLE ⌊blockX X 1⌋₊, Real.log (p : ℝ) / (p : ℝ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p hp _ =>
                      div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_le))
                        (Nat.cast_nonneg p)
                _ ≤ C_m1 * Real.log (blockX X 1) := hm1 (blockX X 1) (by linarith)
          _ ≤ 16 * C_m1 := by
              have hdiv : Real.log (blockX X 1) / Real.log (blockX X j) ≤ 1 :=
                (div_le_one hlogxj_pos).mpr hlogx1_le
              calc _ = 16 * C_m1 * (Real.log (blockX X 1) / Real.log (blockX X j)) := by ring
                _ ≤ 16 * C_m1 * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
                _ = 16 * C_m1 := mul_one _
      unfold blockH logLog; linarith
    have hmain_lo : blockH X 1 * τ ^ 2 - T ^ 2 * (C_ap + 16 * C_m1) ≤
        ∑ p ∈ S1, τ ^ 2 * (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 / (p : ℝ) := by
      have heq : ∑ p ∈ S1, τ ^ 2 * (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 / (p : ℝ) =
          τ ^ 2 * ∑ p ∈ S1, (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 / (p : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
      rw [heq]
      have hτ2 : τ ^ 2 ≤ T ^ 2 := by rw [← sq_abs τ]; exact pow_le_pow_left₀ (abs_nonneg τ) hτ 2
      have h1 := mul_le_mul_of_nonneg_left hap_lo (sq_nonneg τ)
      have h2 := mul_le_mul_of_nonneg_right hτ2 (show 0 ≤ C_ap + 16 * C_m1 by positivity)
      linarith
    linarith
  have hsq_rhs :
      Real.exp ((P₀ : ℝ) * (4 * T ^ 2) + C_rem * S_p32 + T ^ 2 * (C_ap + 16 * C_m1) -
        blockH X 1 * τ ^ 2) =
      (C_cf * Real.exp (-(blockH X 1) * τ ^ 2 / 2)) ^ 2 := by
    dsimp only [C_cf]
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hsq_rhs] at hprod_sq
  nlinarith [norm_nonneg (∏ p ∈ S1, tiltCF_single E lam (blockX X j) u r p τ),
    mul_pos (Real.exp_pos (((P₀ : ℝ) * (4 * T ^ 2) + C_rem * S_p32 +
      T ^ 2 * (C_ap + 16 * C_m1)) / 2)) (Real.exp_pos (-(blockH X 1) * τ ^ 2 / 2))]

/-! ## 4. Tilted single-prime mean, variance, third moment, and Block-1 Local CLT -/

set_option maxHeartbeats 800000 in
/-- Sum of `tiltMeanSingle` on Block 1 equals `blockH X 1 * PsiDeriv E lam u + O_K(1)`. -/
lemma sum_tiltMean_approx (E : ShortEllipticCurve) (B : Finset ℕ) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    (primes : PrimeSumCitedInput E B) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C_m : ℝ, 0 < C_m ∧
      ∀ X u lam : ℝ, 16 ≤ X → 240 ≤ logLog X →
      0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
      ∀ r : Fin 2, ∀ j : ℕ, 1 ≤ j →
        |(∑ p ∈ primeBlock B X 1, tiltMeanSingle E lam (blockX X j) u r p) -
          blockH X 1 * PsiDeriv E lam u| ≤ C_m := by
  obtain ⟨P₀, C_t, hP0_40, hCt_pos, htilt⟩ := tiltProb_asymptotics E hK
  obtain ⟨C_ap, hCap_pos, hap_sum⟩ := eq_ar_prime_sum_ap E B primes
  obtain ⟨C_m1, hCm1_pos, hm1⟩ := primes.mertens_first
  obtain ⟨C_m2, hCm2_pos, hm2⟩ := primes.mertens_second
  obtain ⟨C_1, hC1_pos, hcp1⟩ := eq_ar_prime_sum_cp E B primes (by simp : (1 : ℕ) ∈ ({1, 2, 4} : Finset ℕ))
  obtain ⟨C_2, hC2_pos, hcp2⟩ := eq_ar_prime_sum_cp E B primes (by simp : (2 : ℕ) ∈ ({1, 2, 4} : Finset ℕ))
  obtain ⟨C_4, hC4_pos, hcp4⟩ := eq_ar_prime_sum_cp E B primes (by simp : (4 : ℕ) ∈ ({1, 2, 4} : Finset ℕ))
  let S_p32 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hS32_nn : 0 ≤ S_p32 := tsum_nonneg fun n => by positivity
  let CB : ℝ := ∑ p ∈ B, (1 : ℝ) / (p : ℝ)
  let C_rem : ℝ := 6 * C_t
  let C_sm : ℝ := 32 * (K + 1) * C_m1
  let C_unsm : ℝ := (K + 1) * C_ap + (C_m2 + CB) + 2 * (C_1 + C_2 + C_4)
  let C_small : ℝ := (P₀ : ℝ) * (6 + 4 * (K + 1) + 4)
  refine ⟨C_small + C_rem * S_p32 + C_sm + C_unsm + 1, by positivity, ?_⟩
  intro X u lam hX hH hu0 huK hlam0 hlam1 r j hj
  have hx1 : 3 ≤ blockX X 1 := blockX_ge_three hX hH le_rfl
  have hxj : blockX X 1 ≤ blockX X j := blockX_mono hX hj
  have hxj2 : 2 ≤ blockX X j := by linarith
  let S1 := primeBlock B X 1
  have hS1_eq : S1 = Nat.primesLE ⌊blockX X 1⌋₊ \ B := by
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    have h := biUnion_primeBlock_eq B hX 1
    rw [hIcc1, Finset.singleton_biUnion] at h; exact h
  have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := by fin_cases r <;> norm_num
  have hr1 : (r.1 : ℝ) ≤ 1 := by fin_cases r <;> norm_num
  -- Smooth and unsmooth leading terms for tiltMeanSingle
  let mSm : ℕ → ℝ := fun p =>
    ((r.1 : ℝ) + (u - (r.1 : ℝ)) * wSmooth (blockX X j) p) * (E.ap p) ^ 2 * wSmooth (blockX X j) p / (p : ℝ) +
    ((E.ap p) ^ 2 - 2) * wSmooth (blockX X j) (p ^ 2) / (2 * (p : ℝ)) -
    lam * Real.log (E.cp p : ℝ) * (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ)
  let mUn : ℕ → ℝ := fun p =>
    (u + 1 / 2) * ((E.ap p) ^ 2 / (p : ℝ)) - 1 / (p : ℝ) -
    lam * Real.log (E.cp p : ℝ) * (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ)
  -- Step 1: |∑ (tiltMeanSingle - mSm)| ≤ C_small + C_rem * S_p32
  have h1 : |∑ p ∈ S1, (tiltMeanSingle E lam (blockX X j) u r p - mSm p)| ≤
      C_small + C_rem * S_p32 := by
    have hpt : ∀ p ∈ S1,
        |tiltMeanSingle E lam (blockX X j) u r p - mSm p| ≤
          (if p < P₀ then 6 + 4 * (K + 1) + 4 else 0) +
          C_rem * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      intro p hp
      obtain ⟨hpr, hpB⟩ := primeBlock_mem_props hp
      obtain ⟨hp3, hap⟩ := primeBlock_good h2B hhasse hp
      have hcpp := hcp p hpr hpB
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hsqp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
      have hlogcp_nn : 0 ≤ Real.log (E.cp p : ℝ) := by
        apply Real.log_nonneg; rcases hcpp with h | h | h <;> rw [h] <;> norm_num
      have hlogcp_le : Real.log (E.cp p : ℝ) ≤ 2 := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
        have hcp_pos : (0 : ℝ) < (E.cp p : ℝ) := by rcases hcpp with h | h | h <;> rw [h] <;> norm_num
        have hle4 : (E.cp p : ℝ) ≤ 4 := by rcases hcpp with h | h | h <;> rw [h] <;> norm_num
        simpa using Real.log_le_log hcp_pos (le_trans hle4 h4)
      have hcp_le1 : (E.cp p : ℝ) ^ (-(u * lam)) ≤ 1 := by
        have hcp1 : (1 : ℝ) ≤ (E.cp p : ℝ) := by rcases hcpp with h | h | h <;> rw [h] <;> norm_num
        exact Real.rpow_le_one_of_one_le_of_nonpos hcp1 (neg_nonpos.mpr (mul_nonneg hu0 hlam0))
      have hcp_nn : 0 ≤ (E.cp p : ℝ) ^ (-(u * lam)) := Real.rpow_nonneg (by linarith [show (1 : ℝ) ≤ (E.cp p : ℝ) by rcases hcpp with h | h | h <;> rw [h] <;> norm_num]) _
      have hap2 : (E.ap p) ^ 2 ≤ 4 := by
        have := sq_le_sq.mpr (show |E.ap p| ≤ |(2 : ℝ)| by simpa using hap); linarith
      have hap2_sub : |(E.ap p) ^ 2 - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith [sq_nonneg (E.ap p)]
      have hw1_nn := wSmooth_nonneg (blockX X j) p
      have hw1_le := wSmooth_le_one (x := blockX X j) (by linarith) hpr.one_le
      have hw2_nn := wSmooth_nonneg (blockX X j) (p ^ 2)
      have hw2_le := wSmooth_le_one (x := blockX X j) (by linarith) (Nat.one_le_pow 2 p hpr.pos)
      by_cases hlt : p < P₀
      · rw [if_pos hlt]
        have hm_abs : |tiltMeanSingle E lam (blockX X j) u r p| ≤ 5 := by
          unfold tiltMeanSingle
          calc |∑ i : Fin 3, tiltProb E lam (blockX X j) u r p (val3 i) * sTerm E lam (blockX X j) p (val3 i)|
              ≤ ∑ i : Fin 3, |tiltProb E lam (blockX X j) u r p (val3 i) * sTerm E lam (blockX X j) p (val3 i)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin 3, tiltProb E lam (blockX X j) u r p (val3 i) * 5 := by
                apply Finset.sum_le_sum; intro i _
                rw [abs_mul, abs_of_nonneg (tiltProb_nonneg E lam (blockX X j) u r hp3 hap _)]
                apply mul_le_mul_of_nonneg_left _ (tiltProb_nonneg E lam (blockX X j) u r hp3 hap _)
                have hval : val3 i = 0 ∨ val3 i = 1 ∨ val3 i = -1 := by fin_cases i <;> simp [val3]
                unfold sTerm
                have hp_b : |pTerm E (blockX X j) p (val3 i)| ≤ 3 :=
                  le_trans (abs_pTerm_le E hxj2 hp3 hap hval)
                    (div_le_self (by norm_num) (by simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.one_le)))
                have hd_b : |dTerm E p (val3 i)| ≤ 2 := by
                  rcases hval with h | h | h <;> rw [h]
                  · rw [dTerm_zero, abs_of_nonneg hlogcp_nn]; exact hlogcp_le
                  · rw [dTerm_pm E p (Or.inl rfl), abs_zero]; norm_num
                  · rw [dTerm_pm E p (Or.inr rfl), abs_zero]; norm_num
                have hld : |lam * dTerm E p (val3 i)| ≤ 2 := by
                  rw [abs_mul, abs_of_nonneg hlam0]; nlinarith only [hlam0, hlam1, hd_b]
                linarith [abs_sub (pTerm E (blockX X j) p (val3 i)) (lam * dTerm E p (val3 i))]
            _ = 5 := by rw [← Finset.sum_mul, tiltProb_sum_one E lam (blockX X j) u r hp3 hap, one_mul]
        have hsm_abs : |mSm p| ≤ 4 * (K + 1) + 4 := by
          dsimp only [mSm]
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
          have hcoef : |(r.1 : ℝ) + (u - (r.1 : ℝ)) * wSmooth (blockX X j) p| ≤ K + 1 := by
            rw [abs_le]; constructor <;> nlinarith only [hr0, hr1, hu0, huK, hw1_nn, hw1_le]
          have b1 : |((r.1 : ℝ) + (u - (r.1 : ℝ)) * wSmooth (blockX X j) p) * (E.ap p) ^ 2 *
              wSmooth (blockX X j) p / (p : ℝ)| ≤ 4 * (K + 1) := by
            rw [abs_div, abs_mul, abs_mul, abs_of_pos hp_pos,
              abs_of_nonneg (a := (E.ap p) ^ 2) (sq_nonneg _), abs_of_nonneg hw1_nn]
            calc _ ≤ (K + 1) * 4 * 1 / 1 := div_le_div₀ (by positivity)
                  (mul_le_mul (mul_le_mul hcoef hap2 (sq_nonneg _) (by linarith)) hw1_le hw1_nn (by positivity))
                  (by norm_num) hp1
              _ = 4 * (K + 1) := by ring
          have b2 : |((E.ap p) ^ 2 - 2) * wSmooth (blockX X j) (p ^ 2) / (2 * (p : ℝ))| ≤ 1 := by
            rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ)), abs_of_nonneg hw2_nn]
            calc _ ≤ 2 * 1 / 2 := div_le_div₀ (by positivity) (mul_le_mul hap2_sub hw2_le hw2_nn (by norm_num))
                  (by norm_num) (by linarith)
              _ = 1 := by norm_num
          have b3 : |lam * Real.log (E.cp p : ℝ) * (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ)| ≤ 2 := by
            rw [abs_div, abs_mul, abs_mul, abs_of_pos hp_pos, abs_of_nonneg hlam0,
              abs_of_nonneg hlogcp_nn, abs_of_nonneg hcp_nn]
            calc _ ≤ 1 * 2 * 1 / 1 := div_le_div₀ (by positivity)
                  (mul_le_mul (mul_le_mul hlam1 hlogcp_le hlogcp_nn (by norm_num)) hcp_le1 hcp_nn (by positivity))
                  (by norm_num) hp1
              _ = 2 := by ring
          have t1 := abs_sub
            (((r.1 : ℝ) + (u - (r.1 : ℝ)) * wSmooth (blockX X j) p) * (E.ap p) ^ 2 *
              wSmooth (blockX X j) p / (p : ℝ) +
             ((E.ap p) ^ 2 - 2) * wSmooth (blockX X j) (p ^ 2) / (2 * (p : ℝ)))
            (lam * Real.log (E.cp p : ℝ) * (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ))
          have t2 := abs_add_le
            (((r.1 : ℝ) + (u - (r.1 : ℝ)) * wSmooth (blockX X j) p) * (E.ap p) ^ 2 *
              wSmooth (blockX X j) p / (p : ℝ))
            (((E.ap p) ^ 2 - 2) * wSmooth (blockX X j) (p ^ 2) / (2 * (p : ℝ)))
          linarith
        linarith [abs_sub (tiltMeanSingle E lam (blockX X j) u r p) (mSm p),
          show 0 ≤ C_rem * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ by positivity]
      · push Not at hlt
        rw [if_neg (by omega), zero_add]
        obtain ⟨ht0, htsum, htdiff, _⟩ := htilt (blockX X j) u lam hxj2 hu0 huK hlam0 hlam1 r p hlt hap hcpp
        have hv0 : val3 0 = 0 := rfl; have hv1 : val3 1 = 1 := rfl; have hv2 : val3 2 = -1 := rfl
        let A : ℝ := E.ap p / Real.sqrt (p : ℝ) * wSmooth (blockX X j) p
        let B2 : ℝ := ((E.ap p) ^ 2 - 2) / (2 * (p : ℝ)) * wSmooth (blockX X j) (p ^ 2)
        have hmean_eq : tiltMeanSingle E lam (blockX X j) u r p =
            (tiltProb E lam (blockX X j) u r p 1 - tiltProb E lam (blockX X j) u r p (-1)) * A +
            (tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1)) * B2 -
            tiltProb E lam (blockX X j) u r p 0 * (lam * Real.log (E.cp p : ℝ)) := by
          unfold tiltMeanSingle sTerm
          rw [Fin.sum_univ_three, hv0, hv1, hv2, pTerm_zero, dTerm_zero,
            dTerm_pm E p (Or.inl rfl), dTerm_pm E p (Or.inr rfl)]
          have hp1 : pTerm E (blockX X j) p 1 = A + B2 := by simp [pTerm, A, B2]
          have hpm1 : pTerm E (blockX X j) p (-1) = -A + B2 := by simp [pTerm, A, B2]; ring
          rw [hp1, hpm1]; ring
        have hmSm_eq : mSm p =
            (((r.1 : ℝ) + (u - (r.1 : ℝ)) * wSmooth (blockX X j) p) * E.ap p / Real.sqrt (p : ℝ)) * A +
            1 * B2 - ((E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ)) * (lam * Real.log (E.cp p : ℝ)) := by
          dsimp only [mSm, A, B2]
          have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
          field_simp [hp_pos.ne', hsqp_pos.ne']
          ring_nf; rw [hsq]
        rw [hmean_eq, hmSm_eq]
        have hsplit :
            ((tiltProb E lam (blockX X j) u r p 1 - tiltProb E lam (blockX X j) u r p (-1)) * A +
              (tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1)) * B2 -
              tiltProb E lam (blockX X j) u r p 0 * (lam * Real.log (E.cp p : ℝ))) -
            ((((r.1 : ℝ) + (u - (r.1 : ℝ)) * wSmooth (blockX X j) p) * E.ap p / Real.sqrt (p : ℝ)) * A +
              1 * B2 - ((E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ)) * (lam * Real.log (E.cp p : ℝ))) =
            ((tiltProb E lam (blockX X j) u r p 1 - tiltProb E lam (blockX X j) u r p (-1)) -
              ((r.1 : ℝ) + (u - (r.1 : ℝ)) * wSmooth (blockX X j) p) * E.ap p / Real.sqrt (p : ℝ)) * A +
            (tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1) - 1) * B2 -
            (tiltProb E lam (blockX X j) u r p 0 - (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ)) *
              (lam * Real.log (E.cp p : ℝ)) := by ring
        rw [hsplit]
        have hA_abs : |A| ≤ 2 / Real.sqrt (p : ℝ) := by
          dsimp only [A]; rw [abs_mul, abs_div, abs_of_pos hsqp_pos, abs_of_nonneg hw1_nn]
          calc |E.ap p| / Real.sqrt (p : ℝ) * wSmooth (blockX X j) p ≤ (2 / Real.sqrt (p : ℝ)) * 1 :=
                mul_le_mul (div_le_div_of_nonneg_right hap hsqp_pos.le) hw1_le hw1_nn (by positivity)
            _ = 2 / Real.sqrt (p : ℝ) := mul_one _
        have hB2_abs : |B2| ≤ 1 / Real.sqrt (p : ℝ) := by
          dsimp only [B2]; rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ)),
            abs_of_nonneg hw2_nn]
          have hinv : 1 / (p : ℝ) ≤ 1 / Real.sqrt (p : ℝ) :=
            one_div_le_one_div_of_le hsqp_pos (sqrt_le_self_of_one_le (by exact_mod_cast hpr.one_le))
          calc |(E.ap p) ^ 2 - 2| / (2 * (p : ℝ)) * wSmooth (blockX X j) (p ^ 2)
              ≤ (2 / (2 * (p : ℝ))) * 1 := mul_le_mul (div_le_div_of_nonneg_right hap2_sub (by positivity))
                hw2_le hw2_nn (by positivity)
            _ = 1 / (p : ℝ) := by field_simp [hp_pos.ne']
            _ ≤ 1 / Real.sqrt (p : ℝ) := hinv
        have b1 : |((tiltProb E lam (blockX X j) u r p 1 - tiltProb E lam (blockX X j) u r p (-1)) -
            ((r.1 : ℝ) + (u - (r.1 : ℝ)) * wSmooth (blockX X j) p) * E.ap p / Real.sqrt (p : ℝ)) * A| ≤
            2 * C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          rw [abs_mul]
          calc _ ≤ (C_t / (p : ℝ)) * (2 / Real.sqrt (p : ℝ)) := mul_le_mul htdiff hA_abs (abs_nonneg _) (by positivity)
            _ = 2 * C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
        have b2 : |(tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1) - 1) * B2| ≤
            C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          rw [abs_mul]
          calc _ ≤ (C_t / (p : ℝ)) * (1 / Real.sqrt (p : ℝ)) := mul_le_mul htsum hB2_abs (abs_nonneg _) (by positivity)
            _ = C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
        have b3 : |(tiltProb E lam (blockX X j) u r p 0 - (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ)) *
            (lam * Real.log (E.cp p : ℝ))| ≤ 2 * C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hlam0 hlogcp_nn)]
          calc _ ≤ (C_t / ((p : ℝ) * Real.sqrt (p : ℝ))) * 2 :=
                mul_le_mul ht0 (by nlinarith only [hlam0, hlam1, hlogcp_nn, hlogcp_le]) (mul_nonneg hlam0 hlogcp_nn) (by positivity)
            _ = 2 * C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
        have hp32_eq : (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) * Real.sqrt (p : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          conv_rhs => arg 1; rw [← Real.rpow_one (p : ℝ)]
          rw [← Real.rpow_add hp_pos]; norm_num
        rw [hp32_eq, ← div_eq_mul_inv]
        have t1 := abs_sub
          (((tiltProb E lam (blockX X j) u r p 1 - tiltProb E lam (blockX X j) u r p (-1)) -
              ((r.1 : ℝ) + (u - (r.1 : ℝ)) * wSmooth (blockX X j) p) * E.ap p / Real.sqrt (p : ℝ)) * A +
            (tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1) - 1) * B2)
          ((tiltProb E lam (blockX X j) u r p 0 - (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ)) *
            (lam * Real.log (E.cp p : ℝ)))
        have t2 := abs_add_le
          (((tiltProb E lam (blockX X j) u r p 1 - tiltProb E lam (blockX X j) u r p (-1)) -
              ((r.1 : ℝ) + (u - (r.1 : ℝ)) * wSmooth (blockX X j) p) * E.ap p / Real.sqrt (p : ℝ)) * A)
          ((tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1) - 1) * B2)
        have hcomb : 2 * C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) + C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) +
            2 * C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ C_rem / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          dsimp only [C_rem]
          have : 2 * C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) + C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) +
              2 * C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) = 5 * C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
          rw [this]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
    calc |∑ p ∈ S1, (tiltMeanSingle E lam (blockX X j) u r p - mSm p)|
        ≤ ∑ p ∈ S1, |tiltMeanSingle E lam (blockX X j) u r p - mSm p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ S1, ((if p < P₀ then 6 + 4 * (K + 1) + 4 else 0) + C_rem * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
          Finset.sum_le_sum hpt
      _ = (∑ p ∈ S1, if p < P₀ then 6 + 4 * (K + 1) + 4 else 0) +
          C_rem * ∑ p ∈ S1, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ C_small + C_rem * S_p32 := by
          have ha : ∑ p ∈ S1, (if p < P₀ then 6 + 4 * (K + 1) + 4 else 0) ≤ C_small := by
            rw [← Finset.sum_filter]
            have hsub : S1.filter (· < P₀) ⊆ Finset.range P₀ := fun p hp =>
              Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
            calc _ = ((S1.filter (· < P₀)).card : ℝ) * (6 + 4 * (K + 1) + 4) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (P₀ : ℝ) * (6 + 4 * (K + 1) + 4) := by
                  have hc : (S1.filter (· < P₀)).card ≤ P₀ := by simpa using Finset.card_le_card hsub
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
          have hb : C_rem * ∑ p ∈ S1, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ C_rem * S_p32 :=
            mul_le_mul_of_nonneg_left (inv_rpow_three_halves_summable.sum_le_tsum S1 fun _ _ => by positivity)
              (by positivity)
          linarith
  -- Step 2: |∑ (mSm - mUn)| ≤ C_sm via mertens_first
  have h2 : |∑ p ∈ S1, (mSm p - mUn p)| ≤ C_sm := by
    have hlogxj_pos : 0 < Real.log (blockX X j) := Real.log_pos (by linarith)
    have hlogx1_le : Real.log (blockX X 1) ≤ Real.log (blockX X j) := Real.log_le_log (by linarith) hxj
    calc |∑ p ∈ S1, (mSm p - mUn p)| ≤ ∑ p ∈ S1, |mSm p - mUn p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ S1, 32 * (K + 1) * Real.log (p : ℝ) / ((p : ℝ) * Real.log (blockX X j)) := by
          apply Finset.sum_le_sum; intro p hp
          obtain ⟨hpr, _⟩ := primeBlock_mem_props hp
          obtain ⟨hp3, hap⟩ := primeBlock_good h2B hhasse hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
          have hap2 : (E.ap p) ^ 2 ≤ 4 := by
            have := sq_le_sq.mpr (show |E.ap p| ≤ |(2 : ℝ)| by simpa using hap); linarith
          have hap2_sub : |(E.ap p) ^ 2 - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith [sq_nonneg (E.ap p)]
          obtain ⟨hw1_nn, hw1_le⟩ := one_sub_wSmooth_le hxj2 hpr.one_le
          obtain ⟨hw2_nn, hw2_le⟩ := one_sub_wSmooth_le hxj2 (Nat.one_le_pow 2 p hpr.pos)
          obtain ⟨hwsq_nn, hwsq_le⟩ := one_sub_wSmooth_sq_le hxj2 hpr.one_le
          have hlog_p2 : Real.log ((p ^ 2 : ℕ) : ℝ) = 2 * Real.log (p : ℝ) := by
            push_cast; rw [Real.log_pow]; push_cast; ring
          rw [hlog_p2] at hw2_le
          have hdiff_eq : mSm p - mUn p =
              -((r.1 : ℝ) * (E.ap p) ^ 2 * (1 - wSmooth (blockX X j) p) / (p : ℝ)) -
              (u - (r.1 : ℝ)) * (E.ap p) ^ 2 * (1 - (wSmooth (blockX X j) p) ^ 2) / (p : ℝ) -
              ((E.ap p) ^ 2 - 2) * (1 - wSmooth (blockX X j) (p ^ 2)) / (2 * (p : ℝ)) := by
            dsimp only [mSm, mUn]; ring
          rw [hdiff_eq]
          have hα : |u - (r.1 : ℝ)| ≤ K + 1 := by rw [abs_le]; constructor <;> linarith
          have a1 : |(r.1 : ℝ) * (E.ap p) ^ 2 * (1 - wSmooth (blockX X j) p) / (p : ℝ)| ≤
              8 * Real.log (p : ℝ) / ((p : ℝ) * Real.log (blockX X j)) := by
            rw [abs_div, abs_mul, abs_mul, abs_of_pos hp_pos, abs_of_nonneg hr0,
              abs_of_nonneg (a := (E.ap p) ^ 2) (sq_nonneg _), abs_of_nonneg hw1_nn]
            calc _ ≤ (1 * 4 * (2 * Real.log (p : ℝ) / Real.log (blockX X j))) / (p : ℝ) :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul (mul_le_mul hr1 hap2 (sq_nonneg _) (by norm_num)) hw1_le hw1_nn (by positivity))
                    hp_pos.le
              _ = 8 * Real.log (p : ℝ) / ((p : ℝ) * Real.log (blockX X j)) := by ring
          have a2 : |(u - (r.1 : ℝ)) * (E.ap p) ^ 2 * (1 - (wSmooth (blockX X j) p) ^ 2) / (p : ℝ)| ≤
              16 * (K + 1) * Real.log (p : ℝ) / ((p : ℝ) * Real.log (blockX X j)) := by
            rw [abs_div, abs_mul, abs_mul, abs_of_pos hp_pos,
              abs_of_nonneg (a := (E.ap p) ^ 2) (sq_nonneg _), abs_of_nonneg hwsq_nn]
            calc _ ≤ ((K + 1) * 4 * (4 * Real.log (p : ℝ) / Real.log (blockX X j))) / (p : ℝ) :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul (mul_le_mul hα hap2 (sq_nonneg _) (by linarith)) hwsq_le hwsq_nn (by positivity))
                    hp_pos.le
              _ = 16 * (K + 1) * Real.log (p : ℝ) / ((p : ℝ) * Real.log (blockX X j)) := by ring
          have a3 : |((E.ap p) ^ 2 - 2) * (1 - wSmooth (blockX X j) (p ^ 2)) / (2 * (p : ℝ))| ≤
              4 * Real.log (p : ℝ) / ((p : ℝ) * Real.log (blockX X j)) := by
            rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ)), abs_of_nonneg hw2_nn]
            calc _ ≤ (2 * (2 * (2 * Real.log (p : ℝ)) / Real.log (blockX X j))) / (2 * (p : ℝ)) :=
                  div_le_div_of_nonneg_right (mul_le_mul hap2_sub hw2_le hw2_nn (by norm_num)) (by positivity)
              _ = 4 * Real.log (p : ℝ) / ((p : ℝ) * Real.log (blockX X j)) := by ring
          have t1 := abs_sub
            (-((r.1 : ℝ) * (E.ap p) ^ 2 * (1 - wSmooth (blockX X j) p) / (p : ℝ)) -
              (u - (r.1 : ℝ)) * (E.ap p) ^ 2 * (1 - (wSmooth (blockX X j) p) ^ 2) / (p : ℝ))
            (((E.ap p) ^ 2 - 2) * (1 - wSmooth (blockX X j) (p ^ 2)) / (2 * (p : ℝ)))
          have t2 := abs_sub
            (-((r.1 : ℝ) * (E.ap p) ^ 2 * (1 - wSmooth (blockX X j) p) / (p : ℝ)))
            ((u - (r.1 : ℝ)) * (E.ap p) ^ 2 * (1 - (wSmooth (blockX X j) p) ^ 2) / (p : ℝ))
          rw [abs_neg] at t2
          have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
          have hcomb : 8 * Real.log (p : ℝ) / ((p : ℝ) * Real.log (blockX X j)) +
              16 * (K + 1) * Real.log (p : ℝ) / ((p : ℝ) * Real.log (blockX X j)) +
              4 * Real.log (p : ℝ) / ((p : ℝ) * Real.log (blockX X j)) ≤
              32 * (K + 1) * Real.log (p : ℝ) / ((p : ℝ) * Real.log (blockX X j)) := by
            have heq : 8 * Real.log (p : ℝ) / ((p : ℝ) * Real.log (blockX X j)) +
                16 * (K + 1) * Real.log (p : ℝ) / ((p : ℝ) * Real.log (blockX X j)) +
                4 * Real.log (p : ℝ) / ((p : ℝ) * Real.log (blockX X j)) =
                (12 + 16 * (K + 1)) * Real.log (p : ℝ) / ((p : ℝ) * Real.log (blockX X j)) := by ring
            rw [heq]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) hlogp_nn) (by positivity)
          linarith
      _ = (32 * (K + 1) / Real.log (blockX X j)) * ∑ p ∈ S1, Real.log (p : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ (32 * (K + 1) / Real.log (blockX X j)) * (C_m1 * Real.log (blockX X 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hS1_eq]
          calc _ ≤ ∑ p ∈ Nat.primesLE ⌊blockX X 1⌋₊, Real.log (p : ℝ) / (p : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p hp _ =>
                  div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_le))
                    (Nat.cast_nonneg p)
            _ ≤ C_m1 * Real.log (blockX X 1) := hm1 (blockX X 1) (by linarith)
      _ ≤ C_sm := by
          dsimp only [C_sm]
          have hdiv : Real.log (blockX X 1) / Real.log (blockX X j) ≤ 1 := (div_le_one hlogxj_pos).mpr hlogx1_le
          calc _ = 32 * (K + 1) * C_m1 * (Real.log (blockX X 1) / Real.log (blockX X j)) := by ring
            _ ≤ 32 * (K + 1) * C_m1 * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
            _ = _ := mul_one _
  -- Step 3: |∑ mUn - blockH X 1 * PsiDeriv E lam u| ≤ C_unsm
  have h3 : |(∑ p ∈ S1, mUn p) - blockH X 1 * PsiDeriv E lam u| ≤ C_unsm := by
    -- Partition S1 by c_p ∈ {1, 2, 4}
    have hpart : ∀ f : ℕ → ℝ,
        ∑ p ∈ S1, f p =
          (∑ p ∈ S1.filter (fun p => E.cp p = 1), f p) +
          (∑ p ∈ S1.filter (fun p => E.cp p = 2), f p) +
          (∑ p ∈ S1.filter (fun p => E.cp p = 4), f p) := by
      intro f
      have hd12 : Disjoint (S1.filter fun p => E.cp p = 1) (S1.filter fun p => E.cp p = 2) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hd124 : Disjoint (S1.filter (fun p => E.cp p = 1) ∪ S1.filter (fun p => E.cp p = 2))
          (S1.filter fun p => E.cp p = 4) := by
        rw [Finset.disjoint_left]; intro p h12 h4
        have := (Finset.mem_filter.mp h4).2
        rcases Finset.mem_union.mp h12 with h1 | h2
        · have := (Finset.mem_filter.mp h1).2; omega
        · have := (Finset.mem_filter.mp h2).2; omega
      have hu : S1 = (S1.filter (fun p => E.cp p = 1) ∪ S1.filter (fun p => E.cp p = 2)) ∪
          S1.filter (fun p => E.cp p = 4) := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hp
          obtain ⟨hpr, hpB⟩ := primeBlock_mem_props hp
          rcases hcp p hpr hpB with h | h | h
          · exact Or.inl (Or.inl ⟨hp, h⟩)
          · exact Or.inl (Or.inr ⟨hp, h⟩)
          · exact Or.inr ⟨hp, h⟩
        · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
      conv_lhs => rw [hu]
      rw [Finset.sum_union hd124, Finset.sum_union hd12]
    have hsum_un :
        ∑ p ∈ S1, mUn p =
          (u + 1 / 2) * (∑ p ∈ S1, (E.ap p) ^ 2 / (p : ℝ)) -
          (∑ p ∈ S1, (1 : ℝ) / (p : ℝ)) -
          (lam * Real.log 1 * (1 : ℝ) ^ (-(u * lam)) * (∑ p ∈ S1.filter (fun p => E.cp p = 1), (1 : ℝ) / (p : ℝ)) +
           lam * Real.log 2 * (2 : ℝ) ^ (-(u * lam)) * (∑ p ∈ S1.filter (fun p => E.cp p = 2), (1 : ℝ) / (p : ℝ)) +
           lam * Real.log 4 * (4 : ℝ) ^ (-(u * lam)) * (∑ p ∈ S1.filter (fun p => E.cp p = 4), (1 : ℝ) / (p : ℝ))) := by
      dsimp only [mUn]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      rw [hpart]
      congr 1
      · congr 1
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p hp
          rw [(Finset.mem_filter.mp hp).2]; push_cast; ring
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p hp
          rw [(Finset.mem_filter.mp hp).2]; push_cast; ring
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p hp
        rw [(Finset.mem_filter.mp hp).2]; push_cast; ring
    have hPsiD :
        blockH X 1 * PsiDeriv E lam u =
          (u + 1 / 2) * blockH X 1 - blockH X 1 -
          (lam * Real.log 1 * (1 : ℝ) ^ (-(u * lam)) * (E.galoisDensity 1 * blockH X 1) +
           lam * Real.log 2 * (2 : ℝ) ^ (-(u * lam)) * (E.galoisDensity 2 * blockH X 1) +
           lam * Real.log 4 * (4 : ℝ) ^ (-(u * lam)) * (E.galoisDensity 4 * blockH X 1)) := by
      unfold PsiDeriv
      have hexp : ∀ c : ℝ, c ^ (-lam * u) = c ^ (-(u * lam)) := fun c => by congr 1; ring
      rw [hexp 1, hexp 2, hexp 4]; ring
    have h1p_diff : |(∑ p ∈ S1, (1 : ℝ) / (p : ℝ)) - blockH X 1| ≤ C_m2 + CB := by
      rw [hS1_eq]; unfold blockH logLog
      have hsplit : (∑ p ∈ Nat.primesLE ⌊blockX X 1⌋₊ \ B, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log (blockX X 1)) =
          ((∑ p ∈ Nat.primesLE ⌊blockX X 1⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log (blockX X 1))) -
          ∑ p ∈ Nat.primesLE ⌊blockX X 1⌋₊ ∩ B, (1 : ℝ) / (p : ℝ) := by
        have h := Finset.sum_union (Finset.disjoint_sdiff_inter (Nat.primesLE ⌊blockX X 1⌋₊) B)
          (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
        rw [Finset.sdiff_union_inter] at h; linarith
      have hinter : |∑ p ∈ Nat.primesLE ⌊blockX X 1⌋₊ ∩ B, (1 : ℝ) / (p : ℝ)| ≤ CB := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => by positivity
      rw [hsplit]
      linarith [abs_sub ((∑ p ∈ Nat.primesLE ⌊blockX X 1⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log (blockX X 1)))
        (∑ p ∈ Nat.primesLE ⌊blockX X 1⌋₊ ∩ B, (1 : ℝ) / (p : ℝ)), hm2 (blockX X 1) hx1]
    have hcoef_le2 : ∀ c : ℝ, 1 ≤ c → c ≤ 4 → |lam * Real.log c * c ^ (-(u * lam))| ≤ 2 := by
      intro c hc1 hc4
      have hlog_nn : 0 ≤ Real.log c := Real.log_nonneg hc1
      have hlog_le : Real.log c ≤ 2 := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
        simpa using Real.log_le_log (by linarith) (le_trans hc4 h4)
      have hc_le1 : c ^ (-(u * lam)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by nlinarith only [hu0, hlam0])
      have hc_nn : 0 ≤ c ^ (-(u * lam)) := Real.rpow_nonneg (by linarith) _
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hlam0 hlog_nn) hc_nn)]
      have h1 : lam * Real.log c ≤ 2 := by nlinarith only [hlam0, hlam1, hlog_nn, hlog_le]
      nlinarith only [h1, hlam0, hlog_nn, hc_nn, hc_le1]
    rw [hsum_un, hPsiD]
    set E_ap := (∑ p ∈ S1, (E.ap p) ^ 2 / (p : ℝ)) - blockH X 1
    set E_1p := (∑ p ∈ S1, (1 : ℝ) / (p : ℝ)) - blockH X 1
    set E_c1 := (∑ p ∈ S1.filter (fun p => E.cp p = 1), (1 : ℝ) / (p : ℝ)) - E.galoisDensity 1 * blockH X 1
    set E_c2 := (∑ p ∈ S1.filter (fun p => E.cp p = 2), (1 : ℝ) / (p : ℝ)) - E.galoisDensity 2 * blockH X 1
    set E_c4 := (∑ p ∈ S1.filter (fun p => E.cp p = 4), (1 : ℝ) / (p : ℝ)) - E.galoisDensity 4 * blockH X 1
    have hdiff_all :
        ((u + 1 / 2) * (∑ p ∈ S1, (E.ap p) ^ 2 / (p : ℝ)) - (∑ p ∈ S1, (1 : ℝ) / (p : ℝ)) -
          (lam * Real.log 1 * (1 : ℝ) ^ (-(u * lam)) * (∑ p ∈ S1.filter (fun p => E.cp p = 1), (1 : ℝ) / (p : ℝ)) +
           lam * Real.log 2 * (2 : ℝ) ^ (-(u * lam)) * (∑ p ∈ S1.filter (fun p => E.cp p = 2), (1 : ℝ) / (p : ℝ)) +
           lam * Real.log 4 * (4 : ℝ) ^ (-(u * lam)) * (∑ p ∈ S1.filter (fun p => E.cp p = 4), (1 : ℝ) / (p : ℝ)))) -
        ((u + 1 / 2) * blockH X 1 - blockH X 1 -
          (lam * Real.log 1 * (1 : ℝ) ^ (-(u * lam)) * (E.galoisDensity 1 * blockH X 1) +
           lam * Real.log 2 * (2 : ℝ) ^ (-(u * lam)) * (E.galoisDensity 2 * blockH X 1) +
           lam * Real.log 4 * (4 : ℝ) ^ (-(u * lam)) * (E.galoisDensity 4 * blockH X 1))) =
        (u + 1 / 2) * E_ap - E_1p -
          lam * Real.log 1 * (1 : ℝ) ^ (-(u * lam)) * E_c1 -
          lam * Real.log 2 * (2 : ℝ) ^ (-(u * lam)) * E_c2 -
          lam * Real.log 4 * (4 : ℝ) ^ (-(u * lam)) * E_c4 := by
      dsimp only [E_ap, E_1p, E_c1, E_c2, E_c4]; ring
    rw [hdiff_all]
    have b_ap : |(u + 1 / 2) * E_ap| ≤ (K + 1) * C_ap := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      have h := hap_sum (blockX X 1) hx1; rw [← hS1_eq] at h
      exact mul_le_mul (by linarith) (by dsimp only [E_ap, blockH, logLog]; exact h) (abs_nonneg _) (by linarith)
    have b_c1 : |lam * Real.log 1 * (1 : ℝ) ^ (-(u * lam)) * E_c1| ≤ 2 * C_1 := by
      rw [abs_mul]; have h := hcp1 (blockX X 1) hx1; rw [← hS1_eq] at h
      exact mul_le_mul (hcoef_le2 1 le_rfl (by norm_num)) (by dsimp only [E_c1, blockH, logLog]; exact h) (abs_nonneg _) (by norm_num)
    have b_c2 : |lam * Real.log 2 * (2 : ℝ) ^ (-(u * lam)) * E_c2| ≤ 2 * C_2 := by
      rw [abs_mul]; have h := hcp2 (blockX X 1) hx1; rw [← hS1_eq] at h
      exact mul_le_mul (hcoef_le2 2 (by norm_num) (by norm_num)) (by dsimp only [E_c2, blockH, logLog]; exact h) (abs_nonneg _) (by norm_num)
    have b_c4 : |lam * Real.log 4 * (4 : ℝ) ^ (-(u * lam)) * E_c4| ≤ 2 * C_4 := by
      rw [abs_mul]; have h := hcp4 (blockX X 1) hx1; rw [← hS1_eq] at h
      exact mul_le_mul (hcoef_le2 4 (by norm_num) le_rfl) (by dsimp only [E_c4, blockH, logLog]; exact h) (abs_nonneg _) (by norm_num)
    have t1 := abs_sub ((u + 1 / 2) * E_ap - E_1p - lam * Real.log 1 * (1 : ℝ) ^ (-(u * lam)) * E_c1 -
      lam * Real.log 2 * (2 : ℝ) ^ (-(u * lam)) * E_c2) (lam * Real.log 4 * (4 : ℝ) ^ (-(u * lam)) * E_c4)
    have t2 := abs_sub ((u + 1 / 2) * E_ap - E_1p - lam * Real.log 1 * (1 : ℝ) ^ (-(u * lam)) * E_c1)
      (lam * Real.log 2 * (2 : ℝ) ^ (-(u * lam)) * E_c2)
    have t3 := abs_sub ((u + 1 / 2) * E_ap - E_1p) (lam * Real.log 1 * (1 : ℝ) ^ (-(u * lam)) * E_c1)
    have t4 := abs_sub ((u + 1 / 2) * E_ap) E_1p
    dsimp only [C_unsm]; linarith
  -- Combine Steps 1, 2, 3
  have hdecomp :
      (∑ p ∈ S1, tiltMeanSingle E lam (blockX X j) u r p) - blockH X 1 * PsiDeriv E lam u =
        (∑ p ∈ S1, (tiltMeanSingle E lam (blockX X j) u r p - mSm p)) +
        (∑ p ∈ S1, (mSm p - mUn p)) +
        ((∑ p ∈ S1, mUn p) - blockH X 1 * PsiDeriv E lam u) := by
    simp only [Finset.sum_sub_distrib]; ring
  rw [hdecomp]
  have t1 := abs_add_le
    ((∑ p ∈ S1, (tiltMeanSingle E lam (blockX X j) u r p - mSm p)) + (∑ p ∈ S1, (mSm p - mUn p)))
    ((∑ p ∈ S1, mUn p) - blockH X 1 * PsiDeriv E lam u)
  have t2 := abs_add_le (∑ p ∈ S1, (tiltMeanSingle E lam (blockX X j) u r p - mSm p))
    (∑ p ∈ S1, (mSm p - mUn p))
  linarith

set_option maxHeartbeats 800000 in
/-- Sum of `tiltVarSingle` on Block 1 equals `blockH X 1 * PsiDeriv2 E lam u + O_K(1)`. -/
lemma sum_tiltVar_approx (E : ShortEllipticCurve) (B : Finset ℕ) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    (primes : PrimeSumCitedInput E B) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C_v : ℝ, 0 < C_v ∧
      ∀ X u lam : ℝ, 16 ≤ X → 240 ≤ logLog X →
      0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
      ∀ r : Fin 2, ∀ j : ℕ, 1 ≤ j →
        |(∑ p ∈ primeBlock B X 1, tiltVarSingle E lam (blockX X j) u r p) -
          blockH X 1 * PsiDeriv2 E lam u| ≤ C_v := by
  obtain ⟨P₀, C_t, hP0_40, hCt_pos, htilt⟩ := tiltProb_asymptotics E hK
  obtain ⟨C_ap, hCap_pos, hap_sum⟩ := eq_ar_prime_sum_ap E B primes
  obtain ⟨C_m1, hCm1_pos, hm1⟩ := primes.mertens_first
  obtain ⟨C_1, hC1_pos, hcp1⟩ := eq_ar_prime_sum_cp E B primes (by simp : (1 : ℕ) ∈ ({1, 2, 4} : Finset ℕ))
  obtain ⟨C_2, hC2_pos, hcp2⟩ := eq_ar_prime_sum_cp E B primes (by simp : (2 : ℕ) ∈ ({1, 2, 4} : Finset ℕ))
  obtain ⟨C_4, hC4_pos, hcp4⟩ := eq_ar_prime_sum_cp E B primes (by simp : (4 : ℕ) ∈ ({1, 2, 4} : Finset ℕ))
  let S_p32 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hS32_nn : 0 ≤ S_p32 := tsum_nonneg fun n => by positivity
  let C_rem : ℝ := 50 * C_t + (4 * (K + 2) + 4 * C_t + 3) ^ 2 + 200
  let C_sm : ℝ := 16 * C_m1
  let C_unsm : ℝ := C_ap + 4 * (C_1 + C_2 + C_4)
  let C_small : ℝ := (P₀ : ℝ) * 120
  refine ⟨C_small + C_rem * S_p32 + C_sm + C_unsm + 1, by positivity, ?_⟩
  intro X u lam hX hH hu0 huK hlam0 hlam1 r j hj
  have hx1 : 3 ≤ blockX X 1 := blockX_ge_three hX hH le_rfl
  have hxj : blockX X 1 ≤ blockX X j := blockX_mono hX hj
  have hxj2 : 2 ≤ blockX X j := by linarith
  let S1 := primeBlock B X 1
  have hS1_eq : S1 = Nat.primesLE ⌊blockX X 1⌋₊ \ B := by
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    have h := biUnion_primeBlock_eq B hX 1
    rw [hIcc1, Finset.singleton_biUnion] at h; exact h
  let vSm : ℕ → ℝ := fun p =>
    (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 / (p : ℝ) +
    (lam * Real.log (E.cp p : ℝ)) ^ 2 * (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ)
  let vUn : ℕ → ℝ := fun p =>
    (E.ap p) ^ 2 / (p : ℝ) +
    (lam * Real.log (E.cp p : ℝ)) ^ 2 * (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ)
  -- Step 1: |∑ (tiltVarSingle - vSm)| ≤ C_small + C_rem * S_p32
  have h1 : |∑ p ∈ S1, (tiltVarSingle E lam (blockX X j) u r p - vSm p)| ≤
      C_small + C_rem * S_p32 := by
    have hpt : ∀ p ∈ S1,
        |tiltVarSingle E lam (blockX X j) u r p - vSm p| ≤
          (if p < P₀ then 120 else 0) + C_rem * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      intro p hp
      obtain ⟨hpr, hpB⟩ := primeBlock_mem_props hp
      obtain ⟨hp3, hap⟩ := primeBlock_good h2B hhasse hp
      have hcpp := hcp p hpr hpB
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hsqp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
      have hlogcp_nn : 0 ≤ Real.log (E.cp p : ℝ) := by
        apply Real.log_nonneg; rcases hcpp with h | h | h <;> rw [h] <;> norm_num
      have hlogcp_le : Real.log (E.cp p : ℝ) ≤ 2 := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
        have hcp_pos : (0 : ℝ) < (E.cp p : ℝ) := by rcases hcpp with h | h | h <;> rw [h] <;> norm_num
        have hle4 : (E.cp p : ℝ) ≤ 4 := by rcases hcpp with h | h | h <;> rw [h] <;> norm_num
        simpa using Real.log_le_log hcp_pos (le_trans hle4 h4)
      have hcp1 : (1 : ℝ) ≤ (E.cp p : ℝ) := by rcases hcpp with h | h | h <;> rw [h] <;> norm_num
      have hcp_le1 : (E.cp p : ℝ) ^ (-(u * lam)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hcp1 (neg_nonpos.mpr (mul_nonneg hu0 hlam0))
      have hcp_nn : 0 ≤ (E.cp p : ℝ) ^ (-(u * lam)) := Real.rpow_nonneg (by linarith) _
      have hap2 : (E.ap p) ^ 2 ≤ 4 := by
        have := sq_le_sq.mpr (show |E.ap p| ≤ |(2 : ℝ)| by simpa using hap); linarith
      have hw1_nn := wSmooth_nonneg (blockX X j) p
      have hw1_le := wSmooth_le_one (x := blockX X j) (by linarith) hpr.one_le
      have hvar_eq : tiltVarSingle E lam (blockX X j) u r p =
          (∑ i : Fin 3, tiltProb E lam (blockX X j) u r p (val3 i) * (sTerm E lam (blockX X j) p (val3 i)) ^ 2) -
          (tiltMeanSingle E lam (blockX X j) u r p) ^ 2 := by
        unfold tiltVarSingle
        have h1 : ∀ i : Fin 3,
            tiltProb E lam (blockX X j) u r p (val3 i) *
              (sTerm E lam (blockX X j) p (val3 i) - tiltMeanSingle E lam (blockX X j) u r p) ^ 2 =
            tiltProb E lam (blockX X j) u r p (val3 i) * (sTerm E lam (blockX X j) p (val3 i)) ^ 2 -
            2 * tiltMeanSingle E lam (blockX X j) u r p *
              (tiltProb E lam (blockX X j) u r p (val3 i) * sTerm E lam (blockX X j) p (val3 i)) +
            (tiltMeanSingle E lam (blockX X j) u r p) ^ 2 * tiltProb E lam (blockX X j) u r p (val3 i) := by
          intro i; ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          tiltProb_sum_one E lam (blockX X j) u r hp3 hap]
        change _ - 2 * tiltMeanSingle E lam (blockX X j) u r p * tiltMeanSingle E lam (blockX X j) u r p + _ = _
        ring
      by_cases hlt : p < P₀
      · rw [if_pos hlt]
        have hs_abs : ∀ i : Fin 3, |sTerm E lam (blockX X j) p (val3 i)| ≤ 5 := by
          intro i
          have hval : val3 i = 0 ∨ val3 i = 1 ∨ val3 i = -1 := by fin_cases i <;> simp [val3]
          unfold sTerm
          have hp_b : |pTerm E (blockX X j) p (val3 i)| ≤ 3 :=
            le_trans (abs_pTerm_le E hxj2 hp3 hap hval)
              (div_le_self (by norm_num) (by simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.one_le)))
          have hd_b : |dTerm E p (val3 i)| ≤ 2 := by
            rcases hval with h | h | h <;> rw [h]
            · rw [dTerm_zero, abs_of_nonneg hlogcp_nn]; exact hlogcp_le
            · rw [dTerm_pm E p (Or.inl rfl), abs_zero]; norm_num
            · rw [dTerm_pm E p (Or.inr rfl), abs_zero]; norm_num
          have hld : |lam * dTerm E p (val3 i)| ≤ 2 := by rw [abs_mul, abs_of_nonneg hlam0]; nlinarith only [hlam0, hlam1, hd_b]
          linarith [abs_sub (pTerm E (blockX X j) p (val3 i)) (lam * dTerm E p (val3 i))]
        have hvar_nn : 0 ≤ tiltVarSingle E lam (blockX X j) u r p :=
          Finset.sum_nonneg fun i _ => mul_nonneg (tiltProb_nonneg E lam (blockX X j) u r hp3 hap _) (sq_nonneg _)
        have hvar_le : tiltVarSingle E lam (blockX X j) u r p ≤ 25 := by
          rw [hvar_eq]
          have h2nd : ∑ i : Fin 3, tiltProb E lam (blockX X j) u r p (val3 i) *
              (sTerm E lam (blockX X j) p (val3 i)) ^ 2 ≤ 25 := by
            calc _ ≤ ∑ i : Fin 3, tiltProb E lam (blockX X j) u r p (val3 i) * 25 := by
                  apply Finset.sum_le_sum; intro i _
                  apply mul_le_mul_of_nonneg_left _ (tiltProb_nonneg E lam (blockX X j) u r hp3 hap _)
                  have := hs_abs i; rw [← sq_abs]; nlinarith only [this, abs_nonneg (sTerm E lam (blockX X j) p (val3 i))]
              _ = 25 := by rw [← Finset.sum_mul, tiltProb_sum_one E lam (blockX X j) u r hp3 hap, one_mul]
          linarith [sq_nonneg (tiltMeanSingle E lam (blockX X j) u r p)]
        have hvsm_nn : 0 ≤ vSm p := by dsimp only [vSm]; positivity
        have hvsm_le : vSm p ≤ 8 := by
          dsimp only [vSm]
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
          have a1 : (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 / (p : ℝ) ≤ 4 := by
            calc _ ≤ (4 * 1) / 1 := div_le_div₀ (by positivity) (mul_le_mul hap2 (by nlinarith only [hw1_nn, hw1_le]) (sq_nonneg _) (by norm_num))
                  (by norm_num) hp1
              _ = 4 := by norm_num
          have a2 : (lam * Real.log (E.cp p : ℝ)) ^ 2 * (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ) ≤ 4 := by
            have hll : (lam * Real.log (E.cp p : ℝ)) ^ 2 ≤ 4 := by
              have h1 : lam * Real.log (E.cp p : ℝ) ≤ 2 := by nlinarith only [hlam0, hlam1, hlogcp_nn, hlogcp_le]
              nlinarith only [h1, mul_nonneg hlam0 hlogcp_nn]
            calc _ ≤ (4 * 1) / 1 := div_le_div₀ (by positivity) (mul_le_mul hll hcp_le1 hcp_nn (by norm_num))
                  (by norm_num) hp1
              _ = 4 := by norm_num
          linarith
        have hdiff_le : |tiltVarSingle E lam (blockX X j) u r p - vSm p| ≤ 120 := by
          rw [abs_le]; constructor <;> linarith
        linarith [show 0 ≤ C_rem * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ by positivity]
      · push Not at hlt
        rw [if_neg (by omega), zero_add]
        obtain ⟨ht0, htsum, htdiff, _⟩ := htilt (blockX X j) u lam hxj2 hu0 huK hlam0 hlam1 r p hlt hap hcpp
        have hv0 : val3 0 = 0 := rfl; have hv1 : val3 1 = 1 := rfl; have hv2 : val3 2 = -1 := rfl
        let A : ℝ := E.ap p / Real.sqrt (p : ℝ) * wSmooth (blockX X j) p
        let B2 : ℝ := ((E.ap p) ^ 2 - 2) / (2 * (p : ℝ)) * wSmooth (blockX X j) (p ^ 2)
        have hA_abs : |A| ≤ 2 / Real.sqrt (p : ℝ) := by
          dsimp only [A]; rw [abs_mul, abs_div, abs_of_pos hsqp_pos, abs_of_nonneg hw1_nn]
          calc _ ≤ (2 / Real.sqrt (p : ℝ)) * 1 := mul_le_mul (div_le_div_of_nonneg_right hap hsqp_pos.le) hw1_le hw1_nn (by positivity)
            _ = _ := mul_one _
        have hB2_abs : |B2| ≤ 1 / (p : ℝ) := by
          dsimp only [B2]
          have hw2_nn := wSmooth_nonneg (blockX X j) (p ^ 2)
          have hw2_le := wSmooth_le_one (x := blockX X j) (by linarith) (Nat.one_le_pow 2 p hpr.pos)
          have hap2_sub : |(E.ap p) ^ 2 - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith [sq_nonneg (E.ap p)]
          rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ)), abs_of_nonneg hw2_nn]
          calc _ ≤ (2 / (2 * (p : ℝ))) * 1 := mul_le_mul (div_le_div_of_nonneg_right hap2_sub (by positivity)) hw2_le hw2_nn (by positivity)
            _ = 1 / (p : ℝ) := by field_simp [hp_pos.ne']
        have hAsq : A ^ 2 = (E.ap p) ^ 2 * (wSmooth (blockX X j) p) ^ 2 / (p : ℝ) := by
          dsimp only [A]; rw [mul_pow, div_pow, Real.sq_sqrt hp_pos.le]; ring
        -- Second moment expansion
        have h2nd_eq :
            (∑ i : Fin 3, tiltProb E lam (blockX X j) u r p (val3 i) * (sTerm E lam (blockX X j) p (val3 i)) ^ 2) =
              tiltProb E lam (blockX X j) u r p 0 * (lam * Real.log (E.cp p : ℝ)) ^ 2 +
              (tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1)) * (A ^ 2 + B2 ^ 2) +
              (tiltProb E lam (blockX X j) u r p 1 - tiltProb E lam (blockX X j) u r p (-1)) * (2 * A * B2) := by
          rw [Fin.sum_univ_three, hv0, hv1, hv2]
          unfold sTerm
          rw [pTerm_zero, dTerm_zero, dTerm_pm E p (Or.inl rfl), dTerm_pm E p (Or.inr rfl)]
          have hp1 : pTerm E (blockX X j) p 1 = A + B2 := by simp [pTerm, A, B2]
          have hpm1 : pTerm E (blockX X j) p (-1) = -A + B2 := by simp [pTerm, A, B2]; ring
          rw [hp1, hpm1]; ring
        -- Crude bound on |tiltMeanSingle| ≤ 10 / √p so (tiltMeanSingle)² ≤ 100 / p² ... wait: |μ_p| ≤ (2(K+2)+C_t)/p!
        -- Even simpler: |μ_p| ≤ 3 / √p + (2/p) ≤ 5 / √p? NO, we need μ_p² ≤ C / (p √p), so |μ_p| ≤ C / p^{3/4} or C / p!
        -- In fact from hmean_eq: |μ_p| ≤ |q1-q2| |A| + 1*|B2| + q0 * 2 ≤ (|q1-q2|*2/√p) + 1/p + 2 q0!
        -- And |q1-q2| ≤ 2(K+2)/√p + C_t/p ≤ (2(K+2) + C_t)/√p! Wait: then |μ_p| ≤ (4(K+2) + 2 C_t + 3)/p -> μ_p² ≤ C'/p²!
        -- Wait: we need C_t not squared! Notice |q1-q2| ≤ 1 AND |q1-q2| ≤ 2(K+2)/√p + C_t/p,
        -- OR even simpler: |μ_p| ≤ 5 (trivial!) AND |μ_p| ≤ (4(K+2) + 5)/p + 2 C_t / (p √p) ≤ (4(K+2)+5+2 C_t)/p!
        -- WAIT: |q1-q2| * |A| ≤ 1 * (2/√p) is ONLY 2/√p, so μ_p² ≤ |μ_p| * |μ_p| ≤ 5 * |μ_p|?
        -- YES!! |μ_p| ≤ 5 ALWAYS, AND |μ_p| ≤ (4(K+2) + 1 + 4 + 2 C_t) / p? Wait: check |μ_p| ≤ 5 AND |μ_p| ≤ (2(K+2)*2 + 1 + 2 + 2 C_t/6) / p -> NO C_t²!!
        have hmu_le5 : |tiltMeanSingle E lam (blockX X j) u r p| ≤ 5 := by
          unfold tiltMeanSingle
          calc _ ≤ ∑ i : Fin 3, |tiltProb E lam (blockX X j) u r p (val3 i) * sTerm E lam (blockX X j) p (val3 i)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin 3, tiltProb E lam (blockX X j) u r p (val3 i) * 5 := by
                apply Finset.sum_le_sum; intro i _
                rw [abs_mul, abs_of_nonneg (tiltProb_nonneg E lam (blockX X j) u r hp3 hap _)]
                apply mul_le_mul_of_nonneg_left _ (tiltProb_nonneg E lam (blockX X j) u r hp3 hap _)
                have hval : val3 i = 0 ∨ val3 i = 1 ∨ val3 i = -1 := by fin_cases i <;> simp [val3]
                unfold sTerm
                have hp_b : |pTerm E (blockX X j) p (val3 i)| ≤ 3 :=
                  le_trans (abs_pTerm_le E hxj2 hp3 hap hval)
                    (div_le_self (by norm_num) (by simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.one_le)))
                have hd_b : |dTerm E p (val3 i)| ≤ 2 := by
                  rcases hval with h | h | h <;> rw [h]
                  · rw [dTerm_zero, abs_of_nonneg hlogcp_nn]; exact hlogcp_le
                  · rw [dTerm_pm E p (Or.inl rfl), abs_zero]; norm_num
                  · rw [dTerm_pm E p (Or.inr rfl), abs_zero]; norm_num
                have hld : |lam * dTerm E p (val3 i)| ≤ 2 := by rw [abs_mul, abs_of_nonneg hlam0]; nlinarith only [hlam0, hlam1, hd_b]
                linarith [abs_sub (pTerm E (blockX X j) p (val3 i)) (lam * dTerm E p (val3 i))]
            _ = 5 := by rw [← Finset.sum_mul, tiltProb_sum_one E lam (blockX X j) u r hp3 hap, one_mul]
        have hmu_le_p : |tiltMeanSingle E lam (blockX X j) u r p| ≤
            (4 * (K + 2) + 4 * C_t + 3) / (p : ℝ) := by
          have hmean_eq : tiltMeanSingle E lam (blockX X j) u r p =
              (tiltProb E lam (blockX X j) u r p 1 - tiltProb E lam (blockX X j) u r p (-1)) * A +
              (tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1)) * B2 -
              tiltProb E lam (blockX X j) u r p 0 * (lam * Real.log (E.cp p : ℝ)) := by
            unfold tiltMeanSingle sTerm
            rw [Fin.sum_univ_three, hv0, hv1, hv2, pTerm_zero, dTerm_zero,
              dTerm_pm E p (Or.inl rfl), dTerm_pm E p (Or.inr rfl)]
            have hp1 : pTerm E (blockX X j) p 1 = A + B2 := by simp [pTerm, A, B2]
            have hpm1 : pTerm E (blockX X j) p (-1) = -A + B2 := by simp [pTerm, A, B2]; ring
            rw [hp1, hpm1]; ring
          rw [hmean_eq]
          have hqsum_le1 : |tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1)| ≤ 1 := by
            have hsum1 := tiltProb_sum_one E lam (blockX X j) u r hp3 hap
            rw [Fin.sum_univ_three, hv0, hv1, hv2] at hsum1
            have h0 := tiltProb_nonneg E lam (blockX X j) u r hp3 hap 0
            have h1 := tiltProb_nonneg E lam (blockX X j) u r hp3 hap 1
            have h2 := tiltProb_nonneg E lam (blockX X j) u r hp3 hap (-1)
            rw [abs_of_nonneg (by linarith)]; linarith
          have hqdiff_le : |tiltProb E lam (blockX X j) u r p 1 - tiltProb E lam (blockX X j) u r p (-1)| ≤
              (2 * (K + 2) + C_t) / Real.sqrt (p : ℝ) := by
            have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := by fin_cases r <;> norm_num
            have hr1 : (r.1 : ℝ) ≤ 1 := by fin_cases r <;> norm_num
            have hcoef : |(r.1 : ℝ) + (u - (r.1 : ℝ)) * wSmooth (blockX X j) p| ≤ K + 2 := by
              rw [abs_le]; constructor <;> nlinarith only [hr0, hr1, hu0, huK, hw1_nn, hw1_le]
            have hL : |((r.1 : ℝ) + (u - (r.1 : ℝ)) * wSmooth (blockX X j) p) * E.ap p / Real.sqrt (p : ℝ)| ≤
                2 * (K + 2) / Real.sqrt (p : ℝ) := by
              rw [abs_div, abs_mul, abs_of_pos hsqp_pos]
              apply div_le_div_of_nonneg_right _ hsqp_pos.le
              calc |(r.1 : ℝ) + (u - (r.1 : ℝ)) * wSmooth (blockX X j) p| * |E.ap p| ≤ (K + 2) * 2 :=
                    mul_le_mul hcoef hap (abs_nonneg _) (by linarith)
                _ = 2 * (K + 2) := by ring
            have hCt_div : C_t / (p : ℝ) ≤ C_t / Real.sqrt (p : ℝ) :=
              div_le_div_of_nonneg_left hCt_pos.le hsqp_pos (sqrt_le_self_of_one_le (by exact_mod_cast hpr.one_le))
            have htri := abs_sub_abs_le_abs_sub
              (tiltProb E lam (blockX X j) u r p 1 - tiltProb E lam (blockX X j) u r p (-1))
              (((r.1 : ℝ) + (u - (r.1 : ℝ)) * wSmooth (blockX X j) p) * E.ap p / Real.sqrt (p : ℝ))
            have hadd : 2 * (K + 2) / Real.sqrt (p : ℝ) + C_t / Real.sqrt (p : ℝ) =
                (2 * (K + 2) + C_t) / Real.sqrt (p : ℝ) := by ring
            linarith
          have ha1 : |(tiltProb E lam (blockX X j) u r p 1 - tiltProb E lam (blockX X j) u r p (-1)) * A| ≤
              (4 * (K + 2) + 2 * C_t) / (p : ℝ) := by
            rw [abs_mul]
            calc _ ≤ ((2 * (K + 2) + C_t) / Real.sqrt (p : ℝ)) * (2 / Real.sqrt (p : ℝ)) :=
                  mul_le_mul hqdiff_le hA_abs (abs_nonneg _) (by positivity)
              _ = (4 * (K + 2) + 2 * C_t) / (p : ℝ) := by
                  rw [div_mul_div_comm, Real.mul_self_sqrt hp_pos.le]; ring
          have ha2 : |(tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1)) * B2| ≤
              1 / (p : ℝ) := by
            rw [abs_mul]
            calc _ ≤ 1 * (1 / (p : ℝ)) := mul_le_mul hqsum_le1 hB2_abs (abs_nonneg _) (by norm_num)
              _ = 1 / (p : ℝ) := one_mul _
          have ha3 : |tiltProb E lam (blockX X j) u r p 0 * (lam * Real.log (E.cp p : ℝ))| ≤
              (2 + 2 * C_t) / (p : ℝ) := by
            rw [abs_mul, abs_of_nonneg (tiltProb_nonneg E lam (blockX X j) u r hp3 hap 0),
              abs_of_nonneg (mul_nonneg hlam0 hlogcp_nn)]
            have hq0_le : tiltProb E lam (blockX X j) u r p 0 ≤ (1 + C_t) / (p : ℝ) := by
              have h1 := (abs_le.mp ht0).2
              have h2 : (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ) ≤ 1 / (p : ℝ) :=
                div_le_div_of_nonneg_right hcp_le1 hp_pos.le
              have h3 : C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ C_t / (p : ℝ) :=
                div_le_div_of_nonneg_left hCt_pos.le hp_pos (by
                  have hsq : 1 ≤ Real.sqrt (p : ℝ) := by
                    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.one_le)
                  exact le_mul_of_one_le_right hp_pos.le hsq)
              have hadd : 1 / (p : ℝ) + C_t / (p : ℝ) = (1 + C_t) / (p : ℝ) := by ring
              linarith
            calc _ ≤ ((1 + C_t) / (p : ℝ)) * 2 := mul_le_mul hq0_le (by nlinarith only [hlam0, hlam1, hlogcp_nn, hlogcp_le]) (mul_nonneg hlam0 hlogcp_nn) (by positivity)
              _ = (2 + 2 * C_t) / (p : ℝ) := by ring
          have t1 := abs_sub
            ((tiltProb E lam (blockX X j) u r p 1 - tiltProb E lam (blockX X j) u r p (-1)) * A +
              (tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1)) * B2)
            (tiltProb E lam (blockX X j) u r p 0 * (lam * Real.log (E.cp p : ℝ)))
          have t2 := abs_add_le
            ((tiltProb E lam (blockX X j) u r p 1 - tiltProb E lam (blockX X j) u r p (-1)) * A)
            ((tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1)) * B2)
          have hadd : (4 * (K + 2) + 2 * C_t) / (p : ℝ) + 1 / (p : ℝ) + (2 + 2 * C_t) / (p : ℝ) =
              (4 * (K + 2) + 4 * C_t + 3) / (p : ℝ) := by ring
          linarith
        -- Now bound |(2nd moment - μ_p²) - vSm p| ≤ C_rem / (p √p)
        have hmu_sq_le : (tiltMeanSingle E lam (blockX X j) u r p) ^ 2 ≤
            (4 * (K + 2) + 4 * C_t + 3) ^ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          have hinv : 1 / (p : ℝ) ^ 2 ≤ 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) :=
            inv_sq_le_inv_mul_sqrt (by exact_mod_cast hpr.one_le)
          calc (tiltMeanSingle E lam (blockX X j) u r p) ^ 2
              = |tiltMeanSingle E lam (blockX X j) u r p| ^ 2 := (sq_abs _).symm
            _ ≤ ((4 * (K + 2) + 4 * C_t + 3) / (p : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hmu_le_p 2
            _ = (4 * (K + 2) + 4 * C_t + 3) ^ 2 * (1 / (p : ℝ) ^ 2) := by ring
            _ ≤ (4 * (K + 2) + 4 * C_t + 3) ^ 2 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
                mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
            _ = (4 * (K + 2) + 4 * C_t + 3) ^ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
        rw [hvar_eq, h2nd_eq]
        have hvsm_eq : vSm p = A ^ 2 + ((E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ)) *
            (lam * Real.log (E.cp p : ℝ)) ^ 2 := by
          dsimp only [vSm]; rw [hAsq]; ring
        rw [hvsm_eq]
        have hsplit :
            (tiltProb E lam (blockX X j) u r p 0 * (lam * Real.log (E.cp p : ℝ)) ^ 2 +
              (tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1)) * (A ^ 2 + B2 ^ 2) +
              (tiltProb E lam (blockX X j) u r p 1 - tiltProb E lam (blockX X j) u r p (-1)) * (2 * A * B2) -
              (tiltMeanSingle E lam (blockX X j) u r p) ^ 2) -
            (A ^ 2 + (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ) * (lam * Real.log (E.cp p : ℝ)) ^ 2) =
            (tiltProb E lam (blockX X j) u r p 0 - (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ)) *
              (lam * Real.log (E.cp p : ℝ)) ^ 2 +
            (tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1) - 1) * A ^ 2 +
            (tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1)) * B2 ^ 2 +
            (tiltProb E lam (blockX X j) u r p 1 - tiltProb E lam (blockX X j) u r p (-1)) * (2 * A * B2) -
            (tiltMeanSingle E lam (blockX X j) u r p) ^ 2 := by ring
        rw [hsplit]
        have hqsum_le1 : |tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1)| ≤ 1 := by
          have hsum1 := tiltProb_sum_one E lam (blockX X j) u r hp3 hap
          rw [Fin.sum_univ_three, hv0, hv1, hv2] at hsum1
          have h0 := tiltProb_nonneg E lam (blockX X j) u r hp3 hap 0
          have h1 := tiltProb_nonneg E lam (blockX X j) u r hp3 hap 1
          have h2 := tiltProb_nonneg E lam (blockX X j) u r hp3 hap (-1)
          rw [abs_of_nonneg (by linarith)]; linarith
        have hqdiff_le1 : |tiltProb E lam (blockX X j) u r p 1 - tiltProb E lam (blockX X j) u r p (-1)| ≤ 1 := by
          have hsum1 := tiltProb_sum_one E lam (blockX X j) u r hp3 hap
          rw [Fin.sum_univ_three, hv0, hv1, hv2] at hsum1
          have h0 := tiltProb_nonneg E lam (blockX X j) u r hp3 hap 0
          have h1 := tiltProb_nonneg E lam (blockX X j) u r hp3 hap 1
          have h2 := tiltProb_nonneg E lam (blockX X j) u r hp3 hap (-1)
          rw [abs_le]; constructor <;> linarith
        have hinv : 1 / (p : ℝ) ^ 2 ≤ 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) :=
          inv_sq_le_inv_mul_sqrt (by exact_mod_cast hpr.one_le)
        have c1 : |(tiltProb E lam (blockX X j) u r p 0 - (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ)) *
            (lam * Real.log (E.cp p : ℝ)) ^ 2| ≤ 4 * C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (lam * Real.log (E.cp p : ℝ)))]
          have hll : (lam * Real.log (E.cp p : ℝ)) ^ 2 ≤ 4 := by
            have h1 : lam * Real.log (E.cp p : ℝ) ≤ 2 := by nlinarith only [hlam0, hlam1, hlogcp_nn, hlogcp_le]
            nlinarith only [h1, mul_nonneg hlam0 hlogcp_nn]
          calc _ ≤ (C_t / ((p : ℝ) * Real.sqrt (p : ℝ))) * 4 :=
                mul_le_mul ht0 hll (sq_nonneg _) (by positivity)
            _ = 4 * C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
        have c2 : |(tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1) - 1) * A ^ 2| ≤
            4 * C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg A)]
          have hA2 : A ^ 2 ≤ 4 / (p : ℝ) := by
            rw [hAsq]; apply div_le_div_of_nonneg_right _ hp_pos.le
            have : (wSmooth (blockX X j) p) ^ 2 ≤ 1 := by nlinarith only [hw1_nn, hw1_le]
            nlinarith only [hap2, this, sq_nonneg (E.ap p), sq_nonneg (wSmooth (blockX X j) p)]
          calc _ ≤ (C_t / (p : ℝ)) * (4 / (p : ℝ)) := mul_le_mul htsum hA2 (sq_nonneg _) (by positivity)
            _ = 4 * C_t * (1 / (p : ℝ) ^ 2) := by ring
            _ ≤ 4 * C_t * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = 4 * C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
        have c3 : |(tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1)) * B2 ^ 2| ≤
            1 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg B2)]
          have hB2 : B2 ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
            rw [← sq_abs B2]; calc |B2| ^ 2 ≤ (1 / (p : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hB2_abs 2
              _ = 1 / (p : ℝ) ^ 2 := by ring
          calc _ ≤ 1 * (1 / (p : ℝ) ^ 2) := mul_le_mul hqsum_le1 hB2 (sq_nonneg _) (by norm_num)
            _ = 1 / (p : ℝ) ^ 2 := one_mul _
            _ ≤ 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) := hinv
        have c4 : |(tiltProb E lam (blockX X j) u r p 1 - tiltProb E lam (blockX X j) u r p (-1)) * (2 * A * B2)| ≤
            4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc _ ≤ 1 * (2 * (2 / Real.sqrt (p : ℝ)) * (1 / (p : ℝ))) := by
                apply mul_le_mul hqdiff_le1 _ (by positivity) (by norm_num)
                exact mul_le_mul (mul_le_mul_of_nonneg_left hA_abs (by norm_num)) hB2_abs (abs_nonneg _) (by positivity)
            _ = 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
        have hp32_eq : (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) * Real.sqrt (p : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          conv_rhs => arg 1; rw [← Real.rpow_one (p : ℝ)]
          rw [← Real.rpow_add hp_pos]; norm_num
        rw [hp32_eq, ← div_eq_mul_inv]
        have t1 := abs_sub
          ((tiltProb E lam (blockX X j) u r p 0 - (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ)) *
              (lam * Real.log (E.cp p : ℝ)) ^ 2 +
            (tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1) - 1) * A ^ 2 +
            (tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1)) * B2 ^ 2 +
            (tiltProb E lam (blockX X j) u r p 1 - tiltProb E lam (blockX X j) u r p (-1)) * (2 * A * B2))
          ((tiltMeanSingle E lam (blockX X j) u r p) ^ 2)
        have t2 := abs_add_le
          ((tiltProb E lam (blockX X j) u r p 0 - (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ)) *
              (lam * Real.log (E.cp p : ℝ)) ^ 2 +
            (tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1) - 1) * A ^ 2 +
            (tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1)) * B2 ^ 2)
          ((tiltProb E lam (blockX X j) u r p 1 - tiltProb E lam (blockX X j) u r p (-1)) * (2 * A * B2))
        have t3 := abs_add_le
          ((tiltProb E lam (blockX X j) u r p 0 - (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ)) *
              (lam * Real.log (E.cp p : ℝ)) ^ 2 +
            (tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1) - 1) * A ^ 2)
          ((tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1)) * B2 ^ 2)
        have t4 := abs_add_le
          ((tiltProb E lam (blockX X j) u r p 0 - (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ)) *
              (lam * Real.log (E.cp p : ℝ)) ^ 2)
          ((tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1) - 1) * A ^ 2)
        rw [abs_of_nonneg (sq_nonneg (tiltMeanSingle E lam (blockX X j) u r p))] at t1
        have hcomb : 4 * C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) + 4 * C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) +
            1 / ((p : ℝ) * Real.sqrt (p : ℝ)) + 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) +
            (4 * (K + 2) + 4 * C_t + 3) ^ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
            C_rem / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          have heq : 4 * C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) + 4 * C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) +
              1 / ((p : ℝ) * Real.sqrt (p : ℝ)) + 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) +
              (4 * (K + 2) + 4 * C_t + 3) ^ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) =
              (8 * C_t + 5 + (4 * (K + 2) + 4 * C_t + 3) ^ 2) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
          rw [heq]; apply div_le_div_of_nonneg_right _ (by positivity)
          dsimp only [C_rem]; linarith
        linarith
    calc |∑ p ∈ S1, (tiltVarSingle E lam (blockX X j) u r p - vSm p)|
        ≤ ∑ p ∈ S1, |tiltVarSingle E lam (blockX X j) u r p - vSm p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ S1, ((if p < P₀ then 120 else 0) + C_rem * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
          Finset.sum_le_sum hpt
      _ = (∑ p ∈ S1, if p < P₀ then 120 else 0) + C_rem * ∑ p ∈ S1, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ C_small + C_rem * S_p32 := by
          have ha : ∑ p ∈ S1, (if p < P₀ then 120 else 0) ≤ C_small := by
            rw [← Finset.sum_filter]
            have hsub : S1.filter (· < P₀) ⊆ Finset.range P₀ := fun p hp =>
              Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
            calc _ = ((S1.filter (· < P₀)).card : ℝ) * 120 := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (P₀ : ℝ) * 120 := by
                  have hc : (S1.filter (· < P₀)).card ≤ P₀ := by simpa using Finset.card_le_card hsub
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by norm_num)
          have hb : C_rem * ∑ p ∈ S1, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ C_rem * S_p32 :=
            mul_le_mul_of_nonneg_left (inv_rpow_three_halves_summable.sum_le_tsum S1 fun _ _ => by positivity)
              (by positivity)
          linarith
  -- Step 2: |∑ (vSm - vUn)| ≤ C_sm via mertens_first
  have h2 : |∑ p ∈ S1, (vSm p - vUn p)| ≤ C_sm := by
    have hlogxj_pos : 0 < Real.log (blockX X j) := Real.log_pos (by linarith)
    have hlogx1_le : Real.log (blockX X 1) ≤ Real.log (blockX X j) := Real.log_le_log (by linarith) hxj
    calc |∑ p ∈ S1, (vSm p - vUn p)| ≤ ∑ p ∈ S1, |vSm p - vUn p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ S1, 16 * Real.log (p : ℝ) / ((p : ℝ) * Real.log (blockX X j)) := by
          apply Finset.sum_le_sum; intro p hp
          obtain ⟨hpr, _⟩ := primeBlock_mem_props hp
          obtain ⟨hp3, hap⟩ := primeBlock_good h2B hhasse hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
          have hap2 : (E.ap p) ^ 2 ≤ 4 := by
            have := sq_le_sq.mpr (show |E.ap p| ≤ |(2 : ℝ)| by simpa using hap); linarith
          obtain ⟨hwsq_nn, hwsq_le⟩ := one_sub_wSmooth_sq_le hxj2 hpr.one_le
          have hdiff : vSm p - vUn p = -((E.ap p) ^ 2 / (p : ℝ) * (1 - (wSmooth (blockX X j) p) ^ 2)) := by
            dsimp only [vSm, vUn]; ring
          rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hwsq_nn)]
          calc _ ≤ (4 / (p : ℝ)) * (4 * Real.log (p : ℝ) / Real.log (blockX X j)) :=
                mul_le_mul (div_le_div_of_nonneg_right hap2 hp_pos.le) hwsq_le hwsq_nn (by positivity)
            _ = 16 * Real.log (p : ℝ) / ((p : ℝ) * Real.log (blockX X j)) := by ring
      _ = (16 / Real.log (blockX X j)) * ∑ p ∈ S1, Real.log (p : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ (16 / Real.log (blockX X j)) * (C_m1 * Real.log (blockX X 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hS1_eq]
          calc _ ≤ ∑ p ∈ Nat.primesLE ⌊blockX X 1⌋₊, Real.log (p : ℝ) / (p : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p hp _ =>
                  div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_le))
                    (Nat.cast_nonneg p)
            _ ≤ C_m1 * Real.log (blockX X 1) := hm1 (blockX X 1) (by linarith)
      _ ≤ C_sm := by
          dsimp only [C_sm]
          have hdiv : Real.log (blockX X 1) / Real.log (blockX X j) ≤ 1 := (div_le_one hlogxj_pos).mpr hlogx1_le
          calc _ = 16 * C_m1 * (Real.log (blockX X 1) / Real.log (blockX X j)) := by ring
            _ ≤ 16 * C_m1 * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
            _ = _ := mul_one _
  -- Step 3: |∑ vUn - blockH X 1 * PsiDeriv2 E lam u| ≤ C_unsm
  have h3 : |(∑ p ∈ S1, vUn p) - blockH X 1 * PsiDeriv2 E lam u| ≤ C_unsm := by
    have hpart : ∀ f : ℕ → ℝ,
        ∑ p ∈ S1, f p =
          (∑ p ∈ S1.filter (fun p => E.cp p = 1), f p) +
          (∑ p ∈ S1.filter (fun p => E.cp p = 2), f p) +
          (∑ p ∈ S1.filter (fun p => E.cp p = 4), f p) := by
      intro f
      have hd12 : Disjoint (S1.filter fun p => E.cp p = 1) (S1.filter fun p => E.cp p = 2) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hd124 : Disjoint (S1.filter (fun p => E.cp p = 1) ∪ S1.filter (fun p => E.cp p = 2))
          (S1.filter fun p => E.cp p = 4) := by
        rw [Finset.disjoint_left]; intro p h12 h4
        have := (Finset.mem_filter.mp h4).2
        rcases Finset.mem_union.mp h12 with h1 | h2
        · have := (Finset.mem_filter.mp h1).2; omega
        · have := (Finset.mem_filter.mp h2).2; omega
      have hu : S1 = (S1.filter (fun p => E.cp p = 1) ∪ S1.filter (fun p => E.cp p = 2)) ∪
          S1.filter (fun p => E.cp p = 4) := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hp
          obtain ⟨hpr, hpB⟩ := primeBlock_mem_props hp
          rcases hcp p hpr hpB with h | h | h
          · exact Or.inl (Or.inl ⟨hp, h⟩)
          · exact Or.inl (Or.inr ⟨hp, h⟩)
          · exact Or.inr ⟨hp, h⟩
        · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
      conv_lhs => rw [hu]
      rw [Finset.sum_union hd124, Finset.sum_union hd12]
    have hsum_un :
        ∑ p ∈ S1, vUn p =
          (∑ p ∈ S1, (E.ap p) ^ 2 / (p : ℝ)) +
          ((lam * Real.log 1) ^ 2 * (1 : ℝ) ^ (-(u * lam)) * (∑ p ∈ S1.filter (fun p => E.cp p = 1), (1 : ℝ) / (p : ℝ)) +
           (lam * Real.log 2) ^ 2 * (2 : ℝ) ^ (-(u * lam)) * (∑ p ∈ S1.filter (fun p => E.cp p = 2), (1 : ℝ) / (p : ℝ)) +
           (lam * Real.log 4) ^ 2 * (4 : ℝ) ^ (-(u * lam)) * (∑ p ∈ S1.filter (fun p => E.cp p = 4), (1 : ℝ) / (p : ℝ))) := by
      dsimp only [vUn]
      rw [Finset.sum_add_distrib]
      congr 1; rw [hpart]; congr 1
      · congr 1
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p hp
          rw [(Finset.mem_filter.mp hp).2]; push_cast; ring
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p hp
          rw [(Finset.mem_filter.mp hp).2]; push_cast; ring
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p hp
        rw [(Finset.mem_filter.mp hp).2]; push_cast; ring
    have hPsiD2 :
        blockH X 1 * PsiDeriv2 E lam u =
          blockH X 1 +
          ((lam * Real.log 1) ^ 2 * (1 : ℝ) ^ (-(u * lam)) * (E.galoisDensity 1 * blockH X 1) +
           (lam * Real.log 2) ^ 2 * (2 : ℝ) ^ (-(u * lam)) * (E.galoisDensity 2 * blockH X 1) +
           (lam * Real.log 4) ^ 2 * (4 : ℝ) ^ (-(u * lam)) * (E.galoisDensity 4 * blockH X 1)) := by
      unfold PsiDeriv2
      have hexp : ∀ c : ℝ, c ^ (-lam * u) = c ^ (-(u * lam)) := fun c => by congr 1; ring
      rw [hexp 1, hexp 2, hexp 4]; ring
    have hcoef_le4 : ∀ c : ℝ, 1 ≤ c → c ≤ 4 → |(lam * Real.log c) ^ 2 * c ^ (-(u * lam))| ≤ 4 := by
      intro c hc1 hc4
      have hlog_nn : 0 ≤ Real.log c := Real.log_nonneg hc1
      have hlog_le : Real.log c ≤ 2 := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
        simpa using Real.log_le_log (by linarith) (le_trans hc4 h4)
      have hc_le1 : c ^ (-(u * lam)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by nlinarith only [hu0, hlam0])
      have hc_nn : 0 ≤ c ^ (-(u * lam)) := Real.rpow_nonneg (by linarith) _
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hc_nn)]
      have hsq : (lam * Real.log c) ^ 2 ≤ 4 := by
        have h1 : lam * Real.log c ≤ 2 := by nlinarith only [hlam0, hlam1, hlog_nn, hlog_le]
        nlinarith only [h1, mul_nonneg hlam0 hlog_nn]
      nlinarith only [hsq, sq_nonneg (lam * Real.log c), hc_nn, hc_le1]
    rw [hsum_un, hPsiD2]
    set E_ap := (∑ p ∈ S1, (E.ap p) ^ 2 / (p : ℝ)) - blockH X 1
    set E_c1 := (∑ p ∈ S1.filter (fun p => E.cp p = 1), (1 : ℝ) / (p : ℝ)) - E.galoisDensity 1 * blockH X 1
    set E_c2 := (∑ p ∈ S1.filter (fun p => E.cp p = 2), (1 : ℝ) / (p : ℝ)) - E.galoisDensity 2 * blockH X 1
    set E_c4 := (∑ p ∈ S1.filter (fun p => E.cp p = 4), (1 : ℝ) / (p : ℝ)) - E.galoisDensity 4 * blockH X 1
    have hdiff_all :
        ((∑ p ∈ S1, (E.ap p) ^ 2 / (p : ℝ)) +
          ((lam * Real.log 1) ^ 2 * (1 : ℝ) ^ (-(u * lam)) * (∑ p ∈ S1.filter (fun p => E.cp p = 1), (1 : ℝ) / (p : ℝ)) +
           (lam * Real.log 2) ^ 2 * (2 : ℝ) ^ (-(u * lam)) * (∑ p ∈ S1.filter (fun p => E.cp p = 2), (1 : ℝ) / (p : ℝ)) +
           (lam * Real.log 4) ^ 2 * (4 : ℝ) ^ (-(u * lam)) * (∑ p ∈ S1.filter (fun p => E.cp p = 4), (1 : ℝ) / (p : ℝ)))) -
        (blockH X 1 +
          ((lam * Real.log 1) ^ 2 * (1 : ℝ) ^ (-(u * lam)) * (E.galoisDensity 1 * blockH X 1) +
           (lam * Real.log 2) ^ 2 * (2 : ℝ) ^ (-(u * lam)) * (E.galoisDensity 2 * blockH X 1) +
           (lam * Real.log 4) ^ 2 * (4 : ℝ) ^ (-(u * lam)) * (E.galoisDensity 4 * blockH X 1))) =
        E_ap + (lam * Real.log 1) ^ 2 * (1 : ℝ) ^ (-(u * lam)) * E_c1 +
          (lam * Real.log 2) ^ 2 * (2 : ℝ) ^ (-(u * lam)) * E_c2 +
          (lam * Real.log 4) ^ 2 * (4 : ℝ) ^ (-(u * lam)) * E_c4 := by
      dsimp only [E_ap, E_c1, E_c2, E_c4]; ring
    rw [hdiff_all]
    have b_ap : |E_ap| ≤ C_ap := by
      have h := hap_sum (blockX X 1) hx1; rw [← hS1_eq] at h; dsimp only [E_ap, blockH, logLog]; exact h
    have b_c1 : |(lam * Real.log 1) ^ 2 * (1 : ℝ) ^ (-(u * lam)) * E_c1| ≤ 4 * C_1 := by
      rw [abs_mul]; have h := hcp1 (blockX X 1) hx1; rw [← hS1_eq] at h
      exact mul_le_mul (hcoef_le4 1 le_rfl (by norm_num)) (by dsimp only [E_c1, blockH, logLog]; exact h) (abs_nonneg _) (by norm_num)
    have b_c2 : |(lam * Real.log 2) ^ 2 * (2 : ℝ) ^ (-(u * lam)) * E_c2| ≤ 4 * C_2 := by
      rw [abs_mul]; have h := hcp2 (blockX X 1) hx1; rw [← hS1_eq] at h
      exact mul_le_mul (hcoef_le4 2 (by norm_num) (by norm_num)) (by dsimp only [E_c2, blockH, logLog]; exact h) (abs_nonneg _) (by norm_num)
    have b_c4 : |(lam * Real.log 4) ^ 2 * (4 : ℝ) ^ (-(u * lam)) * E_c4| ≤ 4 * C_4 := by
      rw [abs_mul]; have h := hcp4 (blockX X 1) hx1; rw [← hS1_eq] at h
      exact mul_le_mul (hcoef_le4 4 (by norm_num) le_rfl) (by dsimp only [E_c4, blockH, logLog]; exact h) (abs_nonneg _) (by norm_num)
    have t1 := abs_add_le (E_ap + (lam * Real.log 1) ^ 2 * (1 : ℝ) ^ (-(u * lam)) * E_c1 +
      (lam * Real.log 2) ^ 2 * (2 : ℝ) ^ (-(u * lam)) * E_c2) ((lam * Real.log 4) ^ 2 * (4 : ℝ) ^ (-(u * lam)) * E_c4)
    have t2 := abs_add_le (E_ap + (lam * Real.log 1) ^ 2 * (1 : ℝ) ^ (-(u * lam)) * E_c1)
      ((lam * Real.log 2) ^ 2 * (2 : ℝ) ^ (-(u * lam)) * E_c2)
    have t3 := abs_add_le E_ap ((lam * Real.log 1) ^ 2 * (1 : ℝ) ^ (-(u * lam)) * E_c1)
    dsimp only [C_unsm]; linarith
  have hdecomp :
      (∑ p ∈ S1, tiltVarSingle E lam (blockX X j) u r p) - blockH X 1 * PsiDeriv2 E lam u =
        (∑ p ∈ S1, (tiltVarSingle E lam (blockX X j) u r p - vSm p)) +
        (∑ p ∈ S1, (vSm p - vUn p)) +
        ((∑ p ∈ S1, vUn p) - blockH X 1 * PsiDeriv2 E lam u) := by
    simp only [Finset.sum_sub_distrib]; ring
  rw [hdecomp]
  have t1 := abs_add_le
    ((∑ p ∈ S1, (tiltVarSingle E lam (blockX X j) u r p - vSm p)) + (∑ p ∈ S1, (vSm p - vUn p)))
    ((∑ p ∈ S1, vUn p) - blockH X 1 * PsiDeriv2 E lam u)
  have t2 := abs_add_le (∑ p ∈ S1, (tiltVarSingle E lam (blockX X j) u r p - vSm p))
    (∑ p ∈ S1, (vSm p - vUn p))
  linarith

set_option maxHeartbeats 800000 in
/-- Uniform Block-1 Local CLT characteristic-function approximation (zero complex logs!):
for `|t| ≤ √H` (`τ = t / √H`),
`‖exp(-i (t/√H) H_n Ψ_λ'(u)) * ∏_{p ∈ B_1} tiltCF_single(t/√H) - exp(-Ψ_λ''(u) t² / 2)‖ ≤
  C_clt * (|t|³ + t⁴ + |t| log H + t² log H + 1) / √H`. -/
theorem block1_expCF_clt (E : ShortEllipticCurve) (B : Finset ℕ) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    (primes : PrimeSumCitedInput E B) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C_clt : ℝ, 0 < C_clt ∧
      ∀ X u lam t : ℝ, 16 ≤ X → 240 ≤ logLog X →
      0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
      |t| ≤ Real.sqrt (logLog X) →
      ∀ r : Fin 2, ∀ j n : ℕ, 1 ≤ n → n ≤ j → blockTheta (logLog X) j ≤ 1 →
        let H := logLog X
        ‖Complex.exp (-Complex.I * ((t / Real.sqrt H : ℝ) : ℂ) * ((blockH X n * PsiDeriv E lam u : ℝ) : ℂ)) *
            (∏ p ∈ primeBlock B X 1, tiltCF_single E lam (blockX X j) u r p (t / Real.sqrt H)) -
          Complex.exp (-((PsiDeriv2 E lam u * t ^ 2 / 2 : ℝ) : ℂ))‖ ≤
        C_clt * (|t| ^ 3 + t ^ 4 + |t| * Real.log H + t ^ 2 * Real.log H + 1) / Real.sqrt H := by
  obtain ⟨P₀, C_t, hP0_40, hCt_pos, htilt⟩ := tiltProb_asymptotics E hK
  obtain ⟨C_m, hCm_pos, hmean_sum⟩ := sum_tiltMean_approx E B h2B hhasse hcp primes hK
  obtain ⟨C_v, hCv_pos, hvar_sum⟩ := sum_tiltVar_approx E B h2B hhasse hcp primes hK
  obtain ⟨C_m2, hCm2_pos, hm2⟩ := primes.mertens_second
  let S_p32 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hS32_nn : 0 ≤ S_p32 := tsum_nonneg fun n => by positivity
  -- Single-prime 3rd moment and variance upper bounds C_3 / p and C_v1 / p
  let C_3 : ℝ := 1000 * (P₀ : ℝ) + 1000 * (1 + C_t) + (4 * (K + 2) + 4 * C_t + 10) ^ 3
  let C_v1 : ℝ := 25 * (P₀ : ℝ) + 4 * (1 + C_t) + 9
  let C_v2 : ℝ := C_v1 ^ 2 / 8 * Real.exp 25
  let C_clt : ℝ := C_3 * (1 + C_m2) + C_v2 * S_p32 + C_m + 4 * (K + 3) + C_v + 20 + 1
  refine ⟨C_clt, by positivity, ?_⟩
  intro X u lam t hX hH hu0 huK hlam0 hlam1 ht_le r j n hn hnj hthj
  let H := logLog X
  have hH_pos : 0 < H := by linarith
  have hsqH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
  have hsqH_ge1 : 1 ≤ Real.sqrt H := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ H by linarith)
  have hlogH_ge1 : 1 ≤ Real.log H := by
    have he : Real.exp 1 ≤ H := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_le_log (Real.exp_pos 1) he
  let τ : ℝ := t / Real.sqrt H
  have hτ_le1 : |τ| ≤ 1 := by
    dsimp only [τ]; rw [abs_div, abs_of_pos hsqH_pos, div_le_one hsqH_pos]; exact ht_le
  have hx1 : 3 ≤ blockX X 1 := blockX_ge_three hX hH le_rfl
  have hxj : blockX X 1 ≤ blockX X j := blockX_mono hX (le_trans hn hnj)
  have hxj2 : 2 ≤ blockX X j := by linarith
  let S1 := primeBlock B X 1
  have hS1_eq : S1 = Nat.primesLE ⌊blockX X 1⌋₊ \ B := by
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    have h := biUnion_primeBlock_eq B hX 1
    rw [hIcc1, Finset.singleton_biUnion] at h; exact h
  -- Step 1: Telescoping comparison of ∏ a_p vs ∏ b_p
  let μ : ℕ → ℝ := fun p => tiltMeanSingle E lam (blockX X j) u r p
  let v : ℕ → ℝ := fun p => tiltVarSingle E lam (blockX X j) u r p
  let aF : ℕ → ℂ := fun p =>
    Complex.exp (-Complex.I * (τ : ℂ) * (μ p : ℂ)) * tiltCF_single E lam (blockX X j) u r p τ
  let bF : ℕ → ℂ := fun p => Complex.exp (-((v p * τ ^ 2 / 2 : ℝ) : ℂ))
  have ha_le1 : ∀ p ∈ S1, ‖aF p‖ ≤ 1 := by
    intro p hp
    obtain ⟨hp3, hap⟩ := primeBlock_good h2B hhasse hp
    dsimp only [aF]; rw [norm_mul]
    have hph : ‖Complex.exp (-Complex.I * (τ : ℂ) * (μ p : ℂ))‖ = 1 := by
      have hrew : -Complex.I * (τ : ℂ) * (μ p : ℂ) = ((-(τ * μ p) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrew, Complex.norm_exp_ofReal_mul_I]
    rw [hph, one_mul]
    exact norm_tiltCF_single_le_one E lam (blockX X j) u r hp3 hap τ
  have hb_le1 : ∀ p ∈ S1, ‖bF p‖ ≤ 1 := by
    intro p hp
    obtain ⟨hp3, hap⟩ := primeBlock_good h2B hhasse hp
    dsimp only [bF]
    have hv_nn : 0 ≤ v p := Finset.sum_nonneg fun i _ =>
      mul_nonneg (tiltProb_nonneg E lam (blockX X j) u r hp3 hap _) (sq_nonneg _)
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  -- Per-prime difference ‖aF p - bF p‖ ≤ C_3 * |τ|³ / p + C_v2 * τ⁴ / p^{3/2}
  have hdiff_pt : ∀ p ∈ S1,
      ‖aF p - bF p‖ ≤ C_3 * |τ| ^ 3 / (p : ℝ) + C_v2 * τ ^ 4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    intro p hp
    obtain ⟨hpr, hpB⟩ := primeBlock_mem_props hp
    obtain ⟨hp3, hap⟩ := primeBlock_good h2B hhasse hp
    have hcpp := hcp p hpr hpB
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hsqp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
    have hlogcp_nn : 0 ≤ Real.log (E.cp p : ℝ) := by
      apply Real.log_nonneg; rcases hcpp with h | h | h <;> rw [h] <;> norm_num
    have hlogcp_le : Real.log (E.cp p : ℝ) ≤ 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
      have hcp_pos : (0 : ℝ) < (E.cp p : ℝ) := by rcases hcpp with h | h | h <;> rw [h] <;> norm_num
      have hle4 : (E.cp p : ℝ) ≤ 4 := by rcases hcpp with h | h | h <;> rw [h] <;> norm_num
      simpa using Real.log_le_log hcp_pos (le_trans hle4 h4)
    have hcp1 : (1 : ℝ) ≤ (E.cp p : ℝ) := by rcases hcpp with h | h | h <;> rw [h] <;> norm_num
    have hcp_le1 : (E.cp p : ℝ) ^ (-(u * lam)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hcp1 (neg_nonpos.mpr (mul_nonneg hu0 hlam0))
    have hs_abs : ∀ i : Fin 3, |sTerm E lam (blockX X j) p (val3 i)| ≤ 5 := by
      intro i
      have hval : val3 i = 0 ∨ val3 i = 1 ∨ val3 i = -1 := by fin_cases i <;> simp [val3]
      unfold sTerm
      have hp_b : |pTerm E (blockX X j) p (val3 i)| ≤ 3 :=
        le_trans (abs_pTerm_le E hxj2 hp3 hap hval)
          (div_le_self (by norm_num) (by simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.one_le)))
      have hd_b : |dTerm E p (val3 i)| ≤ 2 := by
        rcases hval with h | h | h <;> rw [h]
        · rw [dTerm_zero, abs_of_nonneg hlogcp_nn]; exact hlogcp_le
        · rw [dTerm_pm E p (Or.inl rfl), abs_zero]; norm_num
        · rw [dTerm_pm E p (Or.inr rfl), abs_zero]; norm_num
      have hld : |lam * dTerm E p (val3 i)| ≤ 2 := by rw [abs_mul, abs_of_nonneg hlam0]; nlinarith
      linarith [abs_sub (pTerm E (blockX X j) p (val3 i)) (lam * dTerm E p (val3 i))]
    have hmu_le5 : |μ p| ≤ 5 := by
      dsimp only [μ]; unfold tiltMeanSingle
      calc _ ≤ ∑ i : Fin 3, |tiltProb E lam (blockX X j) u r p (val3 i) * sTerm E lam (blockX X j) p (val3 i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 3, tiltProb E lam (blockX X j) u r p (val3 i) * 5 := by
            apply Finset.sum_le_sum; intro i _
            rw [abs_mul, abs_of_nonneg (tiltProb_nonneg E lam (blockX X j) u r hp3 hap _)]
            exact mul_le_mul_of_nonneg_left (hs_abs i) (tiltProb_nonneg E lam (blockX X j) u r hp3 hap _)
        _ = 5 := by rw [← Finset.sum_mul, tiltProb_sum_one E lam (blockX X j) u r hp3 hap, one_mul]
    -- Bound 3rd moment ≤ C_3 / p and variance ≤ min(25, C_v1 / p)
    have h3rd_and_var :
        (∑ i : Fin 3, tiltProb E lam (blockX X j) u r p (val3 i) * |sTerm E lam (blockX X j) p (val3 i) - μ p| ^ 3) ≤
          C_3 / (p : ℝ) ∧ v p ≤ 25 ∧ v p ≤ C_v1 / (p : ℝ) := by
      have hv_25 : v p ≤ 25 := by
        dsimp only [v]
        have hvar_eq : tiltVarSingle E lam (blockX X j) u r p =
            (∑ i : Fin 3, tiltProb E lam (blockX X j) u r p (val3 i) * (sTerm E lam (blockX X j) p (val3 i)) ^ 2) -
            (μ p) ^ 2 := by
          unfold tiltVarSingle
          have h1 : ∀ i : Fin 3,
              tiltProb E lam (blockX X j) u r p (val3 i) * (sTerm E lam (blockX X j) p (val3 i) - μ p) ^ 2 =
              tiltProb E lam (blockX X j) u r p (val3 i) * (sTerm E lam (blockX X j) p (val3 i)) ^ 2 -
              2 * μ p * (tiltProb E lam (blockX X j) u r p (val3 i) * sTerm E lam (blockX X j) p (val3 i)) +
              (μ p) ^ 2 * tiltProb E lam (blockX X j) u r p (val3 i) := fun i => by ring
          rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, tiltProb_sum_one E lam (blockX X j) u r hp3 hap]
          change _ - 2 * μ p * μ p + _ = _; ring
        rw [hvar_eq]
        have h2nd : ∑ i : Fin 3, tiltProb E lam (blockX X j) u r p (val3 i) * (sTerm E lam (blockX X j) p (val3 i)) ^ 2 ≤ 25 := by
          calc _ ≤ ∑ i : Fin 3, tiltProb E lam (blockX X j) u r p (val3 i) * 25 := by
                apply Finset.sum_le_sum; intro i _
                apply mul_le_mul_of_nonneg_left _ (tiltProb_nonneg E lam (blockX X j) u r hp3 hap _)
                have := hs_abs i; rw [← sq_abs]; nlinarith only [this, abs_nonneg (sTerm E lam (blockX X j) p (val3 i))]
            _ = 25 := by rw [← Finset.sum_mul, tiltProb_sum_one E lam (blockX X j) u r hp3 hap, one_mul]
        linarith [sq_nonneg (μ p)]
      by_cases hlt : p < P₀
      · have hp_leP0 : (p : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast hlt.le
        have h3 : ∑ i : Fin 3, tiltProb E lam (blockX X j) u r p (val3 i) *
            |sTerm E lam (blockX X j) p (val3 i) - μ p| ^ 3 ≤ C_3 / (p : ℝ) := by
          have h1000 : ∑ i : Fin 3, tiltProb E lam (blockX X j) u r p (val3 i) *
              |sTerm E lam (blockX X j) p (val3 i) - μ p| ^ 3 ≤ 1000 := by
            calc _ ≤ ∑ i : Fin 3, tiltProb E lam (blockX X j) u r p (val3 i) * 1000 := by
                  apply Finset.sum_le_sum; intro i _
                  apply mul_le_mul_of_nonneg_left _ (tiltProb_nonneg E lam (blockX X j) u r hp3 hap _)
                  have h10 : |sTerm E lam (blockX X j) p (val3 i) - μ p| ≤ 10 := by
                    linarith [abs_sub (sTerm E lam (blockX X j) p (val3 i)) (μ p), hs_abs i]
                  calc |sTerm E lam (blockX X j) p (val3 i) - μ p| ^ 3 ≤ 10 ^ 3 :=
                        pow_le_pow_left₀ (abs_nonneg _) h10 3
                    _ = 1000 := by norm_num
              _ = 1000 := by rw [← Finset.sum_mul, tiltProb_sum_one E lam (blockX X j) u r hp3 hap, one_mul]
          have h1000_le : 1000 ≤ C_3 / (p : ℝ) := by
            rw [le_div_iff₀ hp_pos]
            have h1 : 1000 * (p : ℝ) ≤ 1000 * (P₀ : ℝ) := by linarith
            have h2 : 0 ≤ (4 * (K + 2) + 4 * C_t + 10) ^ 3 := by positivity
            dsimp only [C_3]; nlinarith only [h1, h2, hCt_pos]
          linarith
        have hv_p : v p ≤ C_v1 / (p : ℝ) := by
          have h25_le : 25 ≤ C_v1 / (p : ℝ) := by
            have hplt : (p : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast hlt.le
            rw [le_div_iff₀ hp_pos]; dsimp only [C_v1]; nlinarith only [hplt, hCt_pos]
          linarith
        exact ⟨h3, hv_25, hv_p⟩
      · push Not at hlt
        obtain ⟨ht0, _, htdiff, _⟩ := htilt (blockX X j) u lam hxj2 hu0 huK hlam0 hlam1 r p hlt hap hcpp
        have hv0 : val3 0 = 0 := rfl; have hv1 : val3 1 = 1 := rfl; have hv2 : val3 2 = -1 := rfl
        have hq0_le : tiltProb E lam (blockX X j) u r p 0 ≤ (1 + C_t) / (p : ℝ) := by
          have h1 := (abs_le.mp ht0).2
          have h2 : (E.cp p : ℝ) ^ (-(u * lam)) / (p : ℝ) ≤ 1 / (p : ℝ) := div_le_div_of_nonneg_right hcp_le1 hp_pos.le
          have h3 : C_t / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ C_t / (p : ℝ) :=
            div_le_div_of_nonneg_left hCt_pos.le hp_pos (by
              have hsq : 1 ≤ Real.sqrt (p : ℝ) := by
                simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.one_le)
              exact le_mul_of_one_le_right hp_pos.le hsq)
          have hadd : 1 / (p : ℝ) + C_t / (p : ℝ) = (1 + C_t) / (p : ℝ) := by ring
          linarith
        have hqpm_le1 : tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1) ≤ 1 := by
          have hsum1 := tiltProb_sum_one E lam (blockX X j) u r hp3 hap
          rw [Fin.sum_univ_three, hv0, hv1, hv2] at hsum1
          linarith [tiltProb_nonneg E lam (blockX X j) u r hp3 hap 0]
        -- Bound v p ≤ E[S_p²] ≤ q0 * 4 + (q1+q2) * (3/√p)² ≤ (4(1+C_t) + 9) / p
        have hv_p : v p ≤ C_v1 / (p : ℝ) := by
          have hvar_le_2nd : v p ≤ ∑ i : Fin 3, tiltProb E lam (blockX X j) u r p (val3 i) *
              (sTerm E lam (blockX X j) p (val3 i)) ^ 2 := by
            dsimp only [v]; unfold tiltVarSingle
            have h1 : ∀ i : Fin 3,
                tiltProb E lam (blockX X j) u r p (val3 i) * (sTerm E lam (blockX X j) p (val3 i) - μ p) ^ 2 =
                tiltProb E lam (blockX X j) u r p (val3 i) * (sTerm E lam (blockX X j) p (val3 i)) ^ 2 -
                2 * μ p * (tiltProb E lam (blockX X j) u r p (val3 i) * sTerm E lam (blockX X j) p (val3 i)) +
                (μ p) ^ 2 * tiltProb E lam (blockX X j) u r p (val3 i) := fun i => by ring
            rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, tiltProb_sum_one E lam (blockX X j) u r hp3 hap]
            change _ - 2 * μ p * μ p + _ ≤ _
            linarith only [sq_nonneg (μ p)]
          rw [Fin.sum_univ_three, hv0, hv1, hv2] at hvar_le_2nd
          have hs0 : (sTerm E lam (blockX X j) p 0) ^ 2 ≤ 4 := by
            unfold sTerm; rw [pTerm_zero, dTerm_zero, zero_sub, neg_sq]
            have h1 : lam * Real.log (E.cp p : ℝ) ≤ 2 := by nlinarith only [hlam0, hlam1, hlogcp_nn, hlogcp_le]
            nlinarith only [h1, mul_nonneg hlam0 hlogcp_nn]
          have hs1 : (sTerm E lam (blockX X j) p 1) ^ 2 ≤ 9 / (p : ℝ) := by
            unfold sTerm; rw [dTerm_pm E p (Or.inl rfl), mul_zero, sub_zero, ← sq_abs]
            calc |pTerm E (blockX X j) p 1| ^ 2 ≤ (3 / Real.sqrt (p : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) (abs_pTerm_le E hxj2 hp3 hap (Or.inr (Or.inl rfl))) 2
              _ = 9 / (p : ℝ) := by rw [div_pow, Real.sq_sqrt hp_pos.le]; norm_num
          have hsm1 : (sTerm E lam (blockX X j) p (-1)) ^ 2 ≤ 9 / (p : ℝ) := by
            unfold sTerm; rw [dTerm_pm E p (Or.inr rfl), mul_zero, sub_zero, ← sq_abs]
            calc |pTerm E (blockX X j) p (-1)| ^ 2 ≤ (3 / Real.sqrt (p : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) (abs_pTerm_le E hxj2 hp3 hap (Or.inr (Or.inr rfl))) 2
              _ = 9 / (p : ℝ) := by rw [div_pow, Real.sq_sqrt hp_pos.le]; norm_num
          have hq0_nn := tiltProb_nonneg E lam (blockX X j) u r hp3 hap 0
          have hq1_nn := tiltProb_nonneg E lam (blockX X j) u r hp3 hap 1
          have hq2_nn := tiltProb_nonneg E lam (blockX X j) u r hp3 hap (-1)
          have h0 : tiltProb E lam (blockX X j) u r p 0 * (sTerm E lam (blockX X j) p 0) ^ 2 ≤
              4 * (1 + C_t) / (p : ℝ) := by
            calc _ ≤ ((1 + C_t) / (p : ℝ)) * 4 := mul_le_mul hq0_le hs0 (sq_nonneg _) (by positivity)
              _ = 4 * (1 + C_t) / (p : ℝ) := by ring
          have hpm : tiltProb E lam (blockX X j) u r p 1 * (sTerm E lam (blockX X j) p 1) ^ 2 +
              tiltProb E lam (blockX X j) u r p (-1) * (sTerm E lam (blockX X j) p (-1)) ^ 2 ≤
              9 / (p : ℝ) := by
            calc _ ≤ (tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1)) * (9 / (p : ℝ)) := by
                  nlinarith only [hq1_nn, hq2_nn, hs1, hsm1]
              _ ≤ 1 * (9 / (p : ℝ)) := mul_le_mul_of_nonneg_right hqpm_le1 (by positivity)
              _ = 9 / (p : ℝ) := one_mul _
          have hcomb : 4 * (1 + C_t) / (p : ℝ) + 9 / (p : ℝ) ≤ C_v1 / (p : ℝ) := by
            have heq : 4 * (1 + C_t) / (p : ℝ) + 9 / (p : ℝ) = (4 * (1 + C_t) + 9) / (p : ℝ) := by ring
            rw [heq]; apply div_le_div_of_nonneg_right _ hp_pos.le; dsimp only [C_v1]; linarith
          linarith
        -- Bound 3rd moment: at x = 0 use q0 * 1000 ≤ 1000 (1 + C_t) / p;
        -- at x = ±1 use |S_p(±1) - μ_p| ≤ 3/√p + |μ_p| ≤ (3 + 4(K+2) + 4 C_t + 3)/√p
        have hmu_sqp : |μ p| ≤ (4 * (K + 2) + 4 * C_t + 7) / Real.sqrt (p : ℝ) := by
          -- Even simpler: |μ p| ≤ |q0 * S_p(0)| + |(q1 + q2) * (3 / √p)| ≤ q0 * 2 + 3 / √p ≤ (2(1+C_t) + 3)/√p!
          dsimp only [μ]; unfold tiltMeanSingle
          rw [Fin.sum_univ_three, hv0, hv1, hv2]
          have hq0_nn := tiltProb_nonneg E lam (blockX X j) u r hp3 hap 0
          have hq1_nn := tiltProb_nonneg E lam (blockX X j) u r hp3 hap 1
          have hq2_nn := tiltProb_nonneg E lam (blockX X j) u r hp3 hap (-1)
          have hs0 : |sTerm E lam (blockX X j) p 0| ≤ 2 := by
            unfold sTerm; rw [pTerm_zero, dTerm_zero, zero_sub, abs_neg, abs_mul,
              abs_of_nonneg hlam0, abs_of_nonneg hlogcp_nn]; nlinarith only [hlam0, hlam1, hlogcp_nn, hlogcp_le]
          have hs1 : |sTerm E lam (blockX X j) p 1| ≤ 3 / Real.sqrt (p : ℝ) := by
            unfold sTerm; rw [dTerm_pm E p (Or.inl rfl), mul_zero, sub_zero]
            exact abs_pTerm_le E hxj2 hp3 hap (Or.inr (Or.inl rfl))
          have hsm1 : |sTerm E lam (blockX X j) p (-1)| ≤ 3 / Real.sqrt (p : ℝ) := by
            unfold sTerm; rw [dTerm_pm E p (Or.inr rfl), mul_zero, sub_zero]
            exact abs_pTerm_le E hxj2 hp3 hap (Or.inr (Or.inr rfl))
          have hq0_sqp : tiltProb E lam (blockX X j) u r p 0 ≤ (1 + C_t) / Real.sqrt (p : ℝ) :=
            le_trans hq0_le (div_le_div_of_nonneg_left (by positivity) hsqp_pos
              (sqrt_le_self_of_one_le (by exact_mod_cast hpr.one_le)))
          have t1 := abs_add_le
            (tiltProb E lam (blockX X j) u r p 0 * sTerm E lam (blockX X j) p 0 +
              tiltProb E lam (blockX X j) u r p 1 * sTerm E lam (blockX X j) p 1)
            (tiltProb E lam (blockX X j) u r p (-1) * sTerm E lam (blockX X j) p (-1))
          have t2 := abs_add_le
            (tiltProb E lam (blockX X j) u r p 0 * sTerm E lam (blockX X j) p 0)
            (tiltProb E lam (blockX X j) u r p 1 * sTerm E lam (blockX X j) p 1)
          rw [abs_mul (tiltProb E lam (blockX X j) u r p (-1)), abs_of_nonneg hq2_nn] at t1
          rw [abs_mul, abs_mul, abs_of_nonneg hq0_nn, abs_of_nonneg hq1_nn] at t2
          have m0 : tiltProb E lam (blockX X j) u r p 0 * |sTerm E lam (blockX X j) p 0| ≤
              2 * (1 + C_t) / Real.sqrt (p : ℝ) := by
            calc _ ≤ ((1 + C_t) / Real.sqrt (p : ℝ)) * 2 := mul_le_mul hq0_sqp hs0 (abs_nonneg _) (by positivity)
              _ = 2 * (1 + C_t) / Real.sqrt (p : ℝ) := by ring
          have mpm : tiltProb E lam (blockX X j) u r p 1 * |sTerm E lam (blockX X j) p 1| +
              tiltProb E lam (blockX X j) u r p (-1) * |sTerm E lam (blockX X j) p (-1)| ≤
              3 / Real.sqrt (p : ℝ) := by
            calc _ ≤ (tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1)) * (3 / Real.sqrt (p : ℝ)) := by
                  nlinarith only [hq1_nn, hq2_nn, hs1, hsm1]
              _ ≤ 1 * (3 / Real.sqrt (p : ℝ)) := mul_le_mul_of_nonneg_right hqpm_le1 (by positivity)
              _ = 3 / Real.sqrt (p : ℝ) := one_mul _
          have hcomb : 2 * (1 + C_t) / Real.sqrt (p : ℝ) + 3 / Real.sqrt (p : ℝ) ≤
              (4 * (K + 2) + 4 * C_t + 7) / Real.sqrt (p : ℝ) := by
            have heq : 2 * (1 + C_t) / Real.sqrt (p : ℝ) + 3 / Real.sqrt (p : ℝ) =
                (2 * C_t + 5) / Real.sqrt (p : ℝ) := by ring
            rw [heq]; exact div_le_div_of_nonneg_right (by linarith) hsqp_pos.le
          linarith
        have h3 : ∑ i : Fin 3, tiltProb E lam (blockX X j) u r p (val3 i) *
            |sTerm E lam (blockX X j) p (val3 i) - μ p| ^ 3 ≤ C_3 / (p : ℝ) := by
          rw [Fin.sum_univ_three, hv0, hv1, hv2]
          have hq0_nn := tiltProb_nonneg E lam (blockX X j) u r hp3 hap 0
          have hq1_nn := tiltProb_nonneg E lam (blockX X j) u r hp3 hap 1
          have hq2_nn := tiltProb_nonneg E lam (blockX X j) u r hp3 hap (-1)
          have h0 : tiltProb E lam (blockX X j) u r p 0 * |sTerm E lam (blockX X j) p 0 - μ p| ^ 3 ≤
              1000 * (1 + C_t) / (p : ℝ) := by
            have h10 : |sTerm E lam (blockX X j) p 0 - μ p| ^ 3 ≤ 1000 := by
              have : |sTerm E lam (blockX X j) p 0 - μ p| ≤ 10 := by
                have hs0 := hs_abs 0; rw [hv0] at hs0
                linarith [abs_sub (sTerm E lam (blockX X j) p 0) (μ p), hs0]
              calc _ ≤ 10 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) this 3
                _ = 1000 := by norm_num
            calc _ ≤ ((1 + C_t) / (p : ℝ)) * 1000 := mul_le_mul hq0_le h10 (by positivity) (by positivity)
              _ = 1000 * (1 + C_t) / (p : ℝ) := by ring
          have hpm_cube : ∀ x : ℤ, (x = 1 ∨ x = -1) →
              |sTerm E lam (blockX X j) p x - μ p| ^ 3 ≤ (4 * (K + 2) + 4 * C_t + 10) ^ 3 / (p : ℝ) := by
            intro x hx
            have hsx : |sTerm E lam (blockX X j) p x| ≤ 3 / Real.sqrt (p : ℝ) := by
              unfold sTerm; rw [dTerm_pm E p hx, mul_zero, sub_zero]
              exact abs_pTerm_le E hxj2 hp3 hap (Or.inr hx)
            have hlin : |sTerm E lam (blockX X j) p x - μ p| ≤
                (4 * (K + 2) + 4 * C_t + 10) / Real.sqrt (p : ℝ) := by
              have htri := abs_sub (sTerm E lam (blockX X j) p x) (μ p)
              have hadd : 3 / Real.sqrt (p : ℝ) + (4 * (K + 2) + 4 * C_t + 7) / Real.sqrt (p : ℝ) =
                  (4 * (K + 2) + 4 * C_t + 10) / Real.sqrt (p : ℝ) := by ring
              linarith
            have hsqp_ge1 : 1 ≤ Real.sqrt (p : ℝ) := by
              simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.one_le)
            calc |sTerm E lam (blockX X j) p x - μ p| ^ 3
                ≤ ((4 * (K + 2) + 4 * C_t + 10) / Real.sqrt (p : ℝ)) ^ 3 :=
                  pow_le_pow_left₀ (abs_nonneg _) hlin 3
              _ = (4 * (K + 2) + 4 * C_t + 10) ^ 3 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
                  rw [div_pow, show Real.sqrt (p : ℝ) ^ 3 = Real.sqrt (p : ℝ) ^ 2 * Real.sqrt (p : ℝ) by ring,
                    Real.sq_sqrt hp_pos.le]
              _ ≤ (4 * (K + 2) + 4 * C_t + 10) ^ 3 / (p : ℝ) :=
                  div_le_div_of_nonneg_left (by positivity) hp_pos (le_mul_of_one_le_right hp_pos.le hsqp_ge1)
          have hpm : tiltProb E lam (blockX X j) u r p 1 * |sTerm E lam (blockX X j) p 1 - μ p| ^ 3 +
              tiltProb E lam (blockX X j) u r p (-1) * |sTerm E lam (blockX X j) p (-1) - μ p| ^ 3 ≤
              (4 * (K + 2) + 4 * C_t + 10) ^ 3 / (p : ℝ) := by
            have h1 := hpm_cube 1 (Or.inl rfl)
            have h2 := hpm_cube (-1) (Or.inr rfl)
            calc _ ≤ (tiltProb E lam (blockX X j) u r p 1 + tiltProb E lam (blockX X j) u r p (-1)) *
                  ((4 * (K + 2) + 4 * C_t + 10) ^ 3 / (p : ℝ)) := by nlinarith only [hq1_nn, hq2_nn, h1, h2]
              _ ≤ 1 * ((4 * (K + 2) + 4 * C_t + 10) ^ 3 / (p : ℝ)) :=
                  mul_le_mul_of_nonneg_right hqpm_le1 (by positivity)
              _ = _ := one_mul _
          have hcomb : 1000 * (1 + C_t) / (p : ℝ) + (4 * (K + 2) + 4 * C_t + 10) ^ 3 / (p : ℝ) ≤
              C_3 / (p : ℝ) := by
            have heq : 1000 * (1 + C_t) / (p : ℝ) + (4 * (K + 2) + 4 * C_t + 10) ^ 3 / (p : ℝ) =
                (1000 * (1 + C_t) + (4 * (K + 2) + 4 * C_t + 10) ^ 3) / (p : ℝ) := by ring
            rw [heq]; apply div_le_div_of_nonneg_right _ hp_pos.le
            dsimp only [C_3]; linarith [Nat.cast_nonneg (α := ℝ) P₀]
          linarith
        exact ⟨h3, hv_25, hv_p⟩
    obtain ⟨h3rd, hv_25, hv_p⟩ := h3rd_and_var
    -- Compare aF p with 1 - v_p τ² / 2 via norm_cexp_sub_taylorPolyC_I_le 2
    have ha_quad : ‖aF p - (1 - ((v p * τ ^ 2 / 2 : ℝ) : ℂ))‖ ≤ C_3 * |τ| ^ 3 / (p : ℝ) := by
      have ha_rew : aF p = ∑ i : Fin 3, (tiltProb E lam (blockX X j) u r p (val3 i) : ℂ) *
          Complex.exp (Complex.I * ((τ * (sTerm E lam (blockX X j) p (val3 i) - μ p) : ℝ) : ℂ)) := by
        dsimp only [aF]; unfold tiltCF_single
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        rw [← mul_assoc, mul_comm (Complex.exp _) (tiltProb _ _ _ _ _ _ _ : ℂ), mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      have hquad_rew : (1 - ((v p * τ ^ 2 / 2 : ℝ) : ℂ)) =
          ∑ i : Fin 3, (tiltProb E lam (blockX X j) u r p (val3 i) : ℂ) *
            taylorPolyC 2 (Complex.I * ((τ * (sTerm E lam (blockX X j) p (val3 i) - μ p) : ℝ) : ℂ)) := by
        have ht2 : ∀ x : ℝ, taylorPolyC 2 (Complex.I * (x : ℂ)) =
            1 + Complex.I * (x : ℂ) - ((x ^ 2 / 2 : ℝ) : ℂ) := fun x => by
          simp only [taylorPolyC, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            Nat.factorial, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add]
          rw [mul_pow, Complex.I_sq]; push_cast; ring
        have hterm_eq : ∀ i : Fin 3,
            (tiltProb E lam (blockX X j) u r p (val3 i) : ℂ) *
              taylorPolyC 2 (Complex.I * ((τ * (sTerm E lam (blockX X j) p (val3 i) - μ p) : ℝ) : ℂ)) =
            (tiltProb E lam (blockX X j) u r p (val3 i) : ℂ) +
            (tiltProb E lam (blockX X j) u r p (val3 i) : ℂ) *
              (Complex.I * ((τ * (sTerm E lam (blockX X j) p (val3 i) - μ p) : ℝ) : ℂ)) -
            (tiltProb E lam (blockX X j) u r p (val3 i) : ℂ) *
              ((((τ * (sTerm E lam (blockX X j) p (val3 i) - μ p)) ^ 2 / 2 : ℝ) : ℂ)) := fun i => by
          rw [ht2, mul_sub, mul_add, mul_one]
        simp_rw [hterm_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hsum1 : ∑ i : Fin 3, (tiltProb E lam (blockX X j) u r p (val3 i) : ℂ) = 1 := by
          rw [← Complex.ofReal_sum, tiltProb_sum_one E lam (blockX X j) u r hp3 hap, Complex.ofReal_one]
        have hmean0 : ∑ i : Fin 3, (tiltProb E lam (blockX X j) u r p (val3 i) : ℂ) *
            (Complex.I * ((τ * (sTerm E lam (blockX X j) p (val3 i) - μ p) : ℝ) : ℂ)) = 0 := by
          have hfac : ∀ i : Fin 3,
              (tiltProb E lam (blockX X j) u r p (val3 i) : ℂ) *
                (Complex.I * ((τ * (sTerm E lam (blockX X j) p (val3 i) - μ p) : ℝ) : ℂ)) =
              (Complex.I * (τ : ℂ)) *
                ((tiltProb E lam (blockX X j) u r p (val3 i) *
                  (sTerm E lam (blockX X j) p (val3 i) - μ p) : ℝ) : ℂ) := fun i => by push_cast; ring
          simp_rw [hfac, ← Finset.mul_sum, ← Complex.ofReal_sum]
          have h0 : ∑ i : Fin 3, tiltProb E lam (blockX X j) u r p (val3 i) *
              (sTerm E lam (blockX X j) p (val3 i) - μ p) = 0 := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
              tiltProb_sum_one E lam (blockX X j) u r hp3 hap, one_mul]
            exact sub_self (μ p)
          rw [h0, Complex.ofReal_zero, mul_zero]
        have hvar_eq : ∑ i : Fin 3, (tiltProb E lam (blockX X j) u r p (val3 i) : ℂ) *
            ((((τ * (sTerm E lam (blockX X j) p (val3 i) - μ p)) ^ 2 / 2 : ℝ) : ℂ)) =
            ((v p * τ ^ 2 / 2 : ℝ) : ℂ) := by
          simp_rw [← Complex.ofReal_mul]
          rw [← Complex.ofReal_sum]
          congr 1; dsimp only [v]; unfold tiltVarSingle
          rw [Finset.sum_mul, Finset.sum_div]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [hsum1, hmean0, add_zero, hvar_eq]
      rw [ha_rew, hquad_rew, ← Finset.sum_sub_distrib]
      calc ‖∑ i : Fin 3, ((tiltProb E lam (blockX X j) u r p (val3 i) : ℂ) *
              Complex.exp (Complex.I * ((τ * (sTerm E lam (blockX X j) p (val3 i) - μ p) : ℝ) : ℂ)) -
              (tiltProb E lam (blockX X j) u r p (val3 i) : ℂ) *
                taylorPolyC 2 (Complex.I * ((τ * (sTerm E lam (blockX X j) p (val3 i) - μ p) : ℝ) : ℂ)))‖
          ≤ ∑ i : Fin 3, ‖(tiltProb E lam (blockX X j) u r p (val3 i) : ℂ) *
              (Complex.exp (Complex.I * ((τ * (sTerm E lam (blockX X j) p (val3 i) - μ p) : ℝ) : ℂ)) -
                taylorPolyC 2 (Complex.I * ((τ * (sTerm E lam (blockX X j) p (val3 i) - μ p) : ℝ) : ℂ)))‖ := by
            have h1 := norm_sum_le (Finset.univ : Finset (Fin 3))
              (fun i => (tiltProb E lam (blockX X j) u r p (val3 i) : ℂ) *
                Complex.exp (Complex.I * ((τ * (sTerm E lam (blockX X j) p (val3 i) - μ p) : ℝ) : ℂ)) -
                (tiltProb E lam (blockX X j) u r p (val3 i) : ℂ) *
                  taylorPolyC 2 (Complex.I * ((τ * (sTerm E lam (blockX X j) p (val3 i) - μ p) : ℝ) : ℂ)))
            simpa [mul_sub] using h1
        _ ≤ ∑ i : Fin 3, tiltProb E lam (blockX X j) u r p (val3 i) *
              (|τ| ^ 3 * |sTerm E lam (blockX X j) p (val3 i) - μ p| ^ 3) := by
            apply Finset.sum_le_sum; intro i _
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (tiltProb_nonneg E lam (blockX X j) u r hp3 hap _)]
            apply mul_le_mul_of_nonneg_left _ (tiltProb_nonneg E lam (blockX X j) u r hp3 hap _)
            have hrem := norm_cexp_sub_taylorPolyC_I_le 2 (τ * (sTerm E lam (blockX X j) p (val3 i) - μ p))
            have h3f : (Nat.factorial 3 : ℝ) = 6 := by norm_num
            rw [h3f, abs_mul, mul_pow] at hrem
            have hdiv6 : |τ| ^ 3 * |sTerm E lam (blockX X j) p (val3 i) - μ p| ^ 3 / 6 ≤
                |τ| ^ 3 * |sTerm E lam (blockX X j) p (val3 i) - μ p| ^ 3 := by
              have hnn : 0 ≤ |τ| ^ 3 * |sTerm E lam (blockX X j) p (val3 i) - μ p| ^ 3 := by positivity
              linarith
            linarith
        _ = |τ| ^ 3 * ∑ i : Fin 3, tiltProb E lam (blockX X j) u r p (val3 i) *
              |sTerm E lam (blockX X j) p (val3 i) - μ p| ^ 3 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        _ ≤ |τ| ^ 3 * (C_3 / (p : ℝ)) := mul_le_mul_of_nonneg_left h3rd (by positivity)
        _ = C_3 * |τ| ^ 3 / (p : ℝ) := by ring
    -- Compare bF p with 1 - v_p τ² / 2 via abs_taylorPoly_sub_exp_le 1
    have hb_quad : ‖bF p - (1 - ((v p * τ ^ 2 / 2 : ℝ) : ℂ))‖ ≤
        C_v2 * τ ^ 4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      have hv_nn : 0 ≤ v p := Finset.sum_nonneg fun i _ =>
        mul_nonneg (tiltProb_nonneg E lam (blockX X j) u r hp3 hap _) (sq_nonneg _)
      have hreal : bF p - (1 - ((v p * τ ^ 2 / 2 : ℝ) : ℂ)) =
          ((Real.exp (-(v p * τ ^ 2 / 2)) - (1 - v p * τ ^ 2 / 2) : ℝ) : ℂ) := by
        dsimp only [bF]; push_cast; ring
      rw [hreal, Complex.norm_real, Real.norm_eq_abs]
      have hrem := abs_taylorPoly_sub_exp_le 1 (-(v p * τ ^ 2 / 2))
      have ht1 : taylorPoly 1 (-(v p * τ ^ 2 / 2)) = 1 - v p * τ ^ 2 / 2 := by
        simp [taylorPoly, Finset.sum_range_succ, Nat.factorial]; ring
      rw [ht1, abs_sub_comm, abs_neg, abs_of_nonneg (by positivity : 0 ≤ v p * τ ^ 2 / 2)] at hrem
      have h2f : (Nat.factorial 2 : ℝ) = 2 := by norm_num
      rw [h2f] at hrem
      have harg_le25 : v p * τ ^ 2 / 2 ≤ 25 := by
        have hτ2 : τ ^ 2 ≤ 1 := by rw [← sq_abs τ]; nlinarith only [hτ_le1, abs_nonneg τ]
        nlinarith only [hv_25, hv_nn, hτ2, sq_nonneg τ]
      have hinv : 1 / (p : ℝ) ^ 2 ≤ ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        have hp32_eq : (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) * Real.sqrt (p : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          conv_rhs => arg 1; rw [← Real.rpow_one (p : ℝ)]
          rw [← Real.rpow_add hp_pos]; norm_num
        rw [hp32_eq, ← one_div]
        exact inv_sq_le_inv_mul_sqrt (by exact_mod_cast hpr.one_le)
      calc |Real.exp (-(v p * τ ^ 2 / 2)) - (1 - v p * τ ^ 2 / 2)|
          ≤ (v p * τ ^ 2 / 2) ^ 2 / 2 * Real.exp (v p * τ ^ 2 / 2) := hrem
        _ ≤ ((C_v1 / (p : ℝ)) * τ ^ 2 / 2) ^ 2 / 2 * Real.exp 25 := by
            apply mul_le_mul _ (Real.exp_le_exp.mpr harg_le25) (Real.exp_pos _).le (by positivity)
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv_p (sq_nonneg τ)) (by norm_num)) 2
        _ = C_v2 * τ ^ 4 * (1 / (p : ℝ) ^ 2) := by dsimp only [C_v2]; ring
        _ ≤ C_v2 * τ ^ 4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
    have htri : ‖aF p - bF p‖ ≤ ‖aF p - (1 - ((v p * τ ^ 2 / 2 : ℝ) : ℂ))‖ +
        ‖bF p - (1 - ((v p * τ ^ 2 / 2 : ℝ) : ℂ))‖ := by
      have heq : aF p - bF p = (aF p - (1 - ((v p * τ ^ 2 / 2 : ℝ) : ℂ))) -
          (bF p - (1 - ((v p * τ ^ 2 / 2 : ℝ) : ℂ))) := by ring
      rw [heq]; exact norm_sub_le _ _
    linarith
  have hprod_diff :
      ‖(∏ p ∈ S1, aF p) - (∏ p ∈ S1, bF p)‖ ≤
        (C_3 * (1 + C_m2) * |t| ^ 3 + C_v2 * S_p32 * t ^ 4) / Real.sqrt H := by
    have htele := norm_prod_sub_prod_le S1 aF bF ha_le1 hb_le1
    have hsum_inv : ∑ p ∈ S1, (1 : ℝ) / (p : ℝ) ≤ (1 + C_m2) * H := by
      have hinv := sum_inv_primeBlock_le E B hCm2_pos hm2 hX hH le_rfl
        (le_trans (blockTheta_mono (by linarith) (le_trans hn hnj)) hthj)
      rw [if_pos rfl] at hinv
      have h1 : C_m2 * 1 ≤ C_m2 * H := mul_le_mul_of_nonneg_left (by linarith) hCm2_pos.le
      linarith
    have hτ3 : |τ| ^ 3 = |t| ^ 3 / (H * Real.sqrt H) := by
      dsimp only [τ]; rw [abs_div, abs_of_pos hsqH_pos, div_pow,
        show Real.sqrt H ^ 3 = Real.sqrt H ^ 2 * Real.sqrt H by ring, Real.sq_sqrt hH_pos.le]
    have hτ4 : τ ^ 4 = t ^ 4 / H ^ 2 := by
      dsimp only [τ]; rw [div_pow, show Real.sqrt H ^ 4 = (Real.sqrt H ^ 2) ^ 2 by ring,
        Real.sq_sqrt hH_pos.le]
    have hsum_le : ∑ p ∈ S1, ‖aF p - bF p‖ ≤
        C_3 * |τ| ^ 3 * ∑ p ∈ S1, (1 : ℝ) / (p : ℝ) + C_v2 * τ ^ 4 * S_p32 := by
      calc ∑ p ∈ S1, ‖aF p - bF p‖
          ≤ ∑ p ∈ S1, (C_3 * |τ| ^ 3 / (p : ℝ) + C_v2 * τ ^ 4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
            Finset.sum_le_sum hdiff_pt
        _ = C_3 * |τ| ^ 3 * (∑ p ∈ S1, (1 : ℝ) / (p : ℝ)) +
            C_v2 * τ ^ 4 * ∑ p ∈ S1, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            congr 1; apply Finset.sum_congr rfl; intro p _; ring
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (Summable.sum_le_tsum S1 (fun _ _ => by positivity) inv_rpow_three_halves_summable)
            (show 0 ≤ C_v2 * τ ^ 4 by dsimp only [C_v2]; positivity))
    have ht1 : C_3 * |τ| ^ 3 * ∑ p ∈ S1, (1 : ℝ) / (p : ℝ) ≤ C_3 * (1 + C_m2) * |t| ^ 3 / Real.sqrt H := by
      rw [hτ3]
      calc C_3 * (|t| ^ 3 / (H * Real.sqrt H)) * ∑ p ∈ S1, (1 : ℝ) / (p : ℝ)
          ≤ C_3 * (|t| ^ 3 / (H * Real.sqrt H)) * ((1 + C_m2) * H) :=
            mul_le_mul_of_nonneg_left hsum_inv (by positivity)
        _ = C_3 * (1 + C_m2) * |t| ^ 3 / Real.sqrt H := by field_simp [hH_pos.ne', hsqH_pos.ne']
    have ht2 : C_v2 * τ ^ 4 * S_p32 ≤ C_v2 * S_p32 * t ^ 4 / Real.sqrt H := by
      rw [hτ4]
      have hH2_ge : Real.sqrt H ≤ H ^ 2 := by
        have h1 : Real.sqrt H ≤ H := by
          have := Real.mul_self_sqrt hH_pos.le; nlinarith only [this, hsqH_ge1]
        nlinarith only [h1, hH]
      calc C_v2 * (t ^ 4 / H ^ 2) * S_p32 = (C_v2 * S_p32 * t ^ 4) / H ^ 2 := by ring
        _ ≤ (C_v2 * S_p32 * t ^ 4) / Real.sqrt H :=
            div_le_div_of_nonneg_left (by positivity) hsqH_pos hH2_ge
    have hadd : C_3 * (1 + C_m2) * |t| ^ 3 / Real.sqrt H + C_v2 * S_p32 * t ^ 4 / Real.sqrt H =
        (C_3 * (1 + C_m2) * |t| ^ 3 + C_v2 * S_p32 * t ^ 4) / Real.sqrt H := by ring
    linarith
  -- Step 2: Phase comparison between ∏ aF and target phase
  have ha_prod_eq : ∏ p ∈ S1, aF p =
      Complex.exp (-Complex.I * (τ : ℂ) * ((∑ p ∈ S1, μ p : ℝ) : ℂ)) *
        ∏ p ∈ S1, tiltCF_single E lam (blockX X j) u r p τ := by
    dsimp only [aF]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
  have hHn_sub_H1 : 0 ≤ blockH X n - blockH X 1 ∧ blockH X n - blockH X 1 ≤ 4 * Real.log H := by
    have hH1_eq : blockH X 1 = H - 4 * Real.log H := by
      rw [blockH_eq hX le_rfl]
      unfold blockTheta
      simp only [Nat.sub_self, pow_zero, one_mul, zpow_neg, Real.log_inv]
      rw [show (logLog X) ^ (4 : ℤ) = H ^ (4 : ℕ) by rfl, Real.log_pow]
      push_cast; dsimp only [H]; ring
    have hHn_le : blockH X n ≤ H :=
      blockH_le_logLog hX hH hn (le_trans (blockTheta_mono (by linarith) hnj) hthj)
    have hH1_le : blockH X 1 ≤ blockH X n := by
      unfold blockH logLog
      exact Real.log_le_log (Real.log_pos (by linarith))
        (Real.log_le_log (by linarith) (blockX_mono hX hn))
    constructor <;> linarith
  have hPsiD_abs : |PsiDeriv E lam u| ≤ K + 3 := by
    obtain ⟨hd1, hd2, hd4, hdsum⟩ := galoisDensity_props_proof E
    unfold PsiDeriv
    have hc : ∀ c : ℝ, 1 ≤ c → c ≤ 4 → |lam * Real.log c * c ^ (-lam * u)| ≤ 2 := by
      intro c hc1 hc4
      have hlog_nn : 0 ≤ Real.log c := Real.log_nonneg hc1
      have hlog_le : Real.log c ≤ 2 := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
        simpa using Real.log_le_log (by linarith) (le_trans hc4 h4)
      have hc_le1 : c ^ (-lam * u) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by nlinarith only [hlam0, hu0])
      have hc_nn : 0 ≤ c ^ (-lam * u) := Real.rpow_nonneg (by linarith) _
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hlam0 hlog_nn) hc_nn)]
      have h1 : lam * Real.log c ≤ 2 := by nlinarith only [hlam0, hlam1, hlog_nn, hlog_le]
      nlinarith only [h1, hlam0, hlog_nn, hc_nn, hc_le1]
    have hsum_le : |E.galoisDensity 1 * (lam * Real.log 1 * (1 : ℝ) ^ (-lam * u)) +
        E.galoisDensity 2 * (lam * Real.log 2 * (2 : ℝ) ^ (-lam * u)) +
        E.galoisDensity 4 * (lam * Real.log 4 * (4 : ℝ) ^ (-lam * u))| ≤ 2 := by
      have t1 := abs_add_le
        (E.galoisDensity 1 * (lam * Real.log 1 * (1 : ℝ) ^ (-lam * u)) +
         E.galoisDensity 2 * (lam * Real.log 2 * (2 : ℝ) ^ (-lam * u)))
        (E.galoisDensity 4 * (lam * Real.log 4 * (4 : ℝ) ^ (-lam * u)))
      have t2 := abs_add_le
        (E.galoisDensity 1 * (lam * Real.log 1 * (1 : ℝ) ^ (-lam * u)))
        (E.galoisDensity 2 * (lam * Real.log 2 * (2 : ℝ) ^ (-lam * u)))
      rw [abs_mul (E.galoisDensity 4), abs_of_pos hd4] at t1
      rw [abs_mul (E.galoisDensity 1), abs_mul (E.galoisDensity 2), abs_of_nonneg hd1, abs_of_nonneg hd2] at t2
      have m1 := mul_le_mul_of_nonneg_left (hc 1 le_rfl (by norm_num)) hd1
      have m2 := mul_le_mul_of_nonneg_left (hc 2 (by norm_num) (by norm_num)) hd2
      have m4 := mul_le_mul_of_nonneg_left (hc 4 (by norm_num) le_rfl) hd4.le
      linarith
    have hrew : u - 1 / 2 - lam * (E.galoisDensity 1 * Real.log 1 * (1 : ℝ) ^ (-lam * u) +
        E.galoisDensity 2 * Real.log 2 * (2 : ℝ) ^ (-lam * u) +
        E.galoisDensity 4 * Real.log 4 * (4 : ℝ) ^ (-lam * u)) =
      (u - 1 / 2) - (E.galoisDensity 1 * (lam * Real.log 1 * (1 : ℝ) ^ (-lam * u)) +
        E.galoisDensity 2 * (lam * Real.log 2 * (2 : ℝ) ^ (-lam * u)) +
        E.galoisDensity 4 * (lam * Real.log 4 * (4 : ℝ) ^ (-lam * u))) := by ring
    rw [hrew]
    have htri := abs_sub (u - 1 / 2)
      (E.galoisDensity 1 * (lam * Real.log 1 * (1 : ℝ) ^ (-lam * u)) +
       E.galoisDensity 2 * (lam * Real.log 2 * (2 : ℝ) ^ (-lam * u)) +
       E.galoisDensity 4 * (lam * Real.log 4 * (4 : ℝ) ^ (-lam * u)))
    have hu_abs : |u - 1 / 2| ≤ K + 1 := by rw [abs_le]; constructor <;> linarith
    linarith
  have hphase_diff :
      ‖Complex.exp (-Complex.I * (τ : ℂ) * ((blockH X n * PsiDeriv E lam u : ℝ) : ℂ)) *
          (∏ p ∈ S1, tiltCF_single E lam (blockX X j) u r p τ) - ∏ p ∈ S1, aF p‖ ≤
        (C_m + 4 * (K + 3)) * |t| * Real.log H / Real.sqrt H := by
    rw [ha_prod_eq, ← sub_mul, norm_mul]
    have hcf_le1 : ‖∏ p ∈ S1, tiltCF_single E lam (blockX X j) u r p τ‖ ≤ 1 := by
      have hall : ∀ s : Finset ℕ, (∀ p ∈ s, ‖tiltCF_single E lam (blockX X j) u r p τ‖ ≤ 1) →
          ‖∏ p ∈ s, tiltCF_single E lam (blockX X j) u r p τ‖ ≤ 1 := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert x s hx ih =>
            intro h; rw [Finset.prod_insert hx, norm_mul]
            exact mul_le_one₀ (h x (Finset.mem_insert_self x s)) (norm_nonneg _)
              (ih fun p hp => h p (Finset.mem_insert_of_mem hp))
      exact hall S1 fun p hp =>
        norm_tiltCF_single_le_one E lam (blockX X j) u r (primeBlock_good h2B hhasse hp).1
          (primeBlock_good h2B hhasse hp).2 τ
    refine le_trans (mul_le_of_le_one_right (norm_nonneg _) hcf_le1) ?_
    -- ‖exp(i θ₁) - exp(i θ₂)‖ = ‖exp(i(θ₁ - θ₂)) - 1‖ ≤ |θ₁ - θ₂|
    set Δ := (∑ p ∈ S1, μ p) - blockH X n * PsiDeriv E lam u
    have hsub_eq :
        Complex.exp (-Complex.I * (τ : ℂ) * ((blockH X n * PsiDeriv E lam u : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * (τ : ℂ) * ((∑ p ∈ S1, μ p : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (τ : ℂ) * ((∑ p ∈ S1, μ p : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((τ * Δ : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1; congr 1; dsimp only [Δ]; push_cast; ring
    rw [hsub_eq, norm_mul]
    have hph1 : ‖Complex.exp (-Complex.I * (τ : ℂ) * ((∑ p ∈ S1, μ p : ℝ) : ℂ))‖ = 1 := by
      have hrew : -Complex.I * (τ : ℂ) * ((∑ p ∈ S1, μ p : ℝ) : ℂ) =
          ((-(τ * ∑ p ∈ S1, μ p) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hrew, Complex.norm_exp_ofReal_mul_I]
    rw [hph1, one_mul]
    have hrem0 : ‖Complex.exp (Complex.I * ((τ * Δ : ℝ) : ℂ)) - 1‖ ≤ |τ * Δ| := by
      have h := norm_cexp_sub_taylorPolyC_I_le 0 (τ * Δ)
      simpa [taylorPolyC, Nat.factorial] using h
    have hΔ_le : |Δ| ≤ (C_m + 4 * (K + 3)) * Real.log H := by
      have hm := hmean_sum X u lam hX hH hu0 huK hlam0 hlam1 r j (le_trans hn hnj)
      have hsplit : Δ = ((∑ p ∈ S1, μ p) - blockH X 1 * PsiDeriv E lam u) -
          (blockH X n - blockH X 1) * PsiDeriv E lam u := by dsimp only [Δ]; ring
      rw [hsplit]
      have htri := abs_sub ((∑ p ∈ S1, μ p) - blockH X 1 * PsiDeriv E lam u)
        ((blockH X n - blockH X 1) * PsiDeriv E lam u)
      have h2 : |(blockH X n - blockH X 1) * PsiDeriv E lam u| ≤ 4 * (K + 3) * Real.log H := by
        rw [abs_mul, abs_of_nonneg hHn_sub_H1.1]
        calc _ ≤ (4 * Real.log H) * (K + 3) := mul_le_mul hHn_sub_H1.2 hPsiD_abs (abs_nonneg _) (by positivity)
          _ = 4 * (K + 3) * Real.log H := by ring
      have hCm_mul : C_m ≤ C_m * Real.log H := by
        have := mul_le_mul_of_nonneg_left hlogH_ge1 hCm_pos.le; linarith
      linarith
    calc _ ≤ |τ| * |Δ| := by rw [← abs_mul]; exact hrem0
      _ ≤ (|t| / Real.sqrt H) * ((C_m + 4 * (K + 3)) * Real.log H) := by
          dsimp only [τ]; rw [abs_div, abs_of_pos hsqH_pos]
          exact mul_le_mul_of_nonneg_left hΔ_le (by positivity)
      _ = (C_m + 4 * (K + 3)) * |t| * Real.log H / Real.sqrt H := by ring
  -- Step 3: Variance comparison between ∏ bF and exp(-Ψ_λ''(u) t² / 2)
  have hvar_diff :
      ‖(∏ p ∈ S1, bF p) - Complex.exp (-((PsiDeriv2 E lam u * t ^ 2 / 2 : ℝ) : ℂ))‖ ≤
        (C_v + 20) * t ^ 2 * Real.log H / Real.sqrt H := by
    have hb_prod : ∏ p ∈ S1, bF p = Complex.exp (-(((∑ p ∈ S1, v p) * τ ^ 2 / 2 : ℝ) : ℂ)) := by
      dsimp only [bF]; rw [← Complex.exp_sum]
      congr 1; rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum]
      congr 2; rw [Finset.sum_mul, Finset.sum_div]
    rw [hb_prod]
    have hreal : Complex.exp (-(((∑ p ∈ S1, v p) * τ ^ 2 / 2 : ℝ) : ℂ)) -
        Complex.exp (-((PsiDeriv2 E lam u * t ^ 2 / 2 : ℝ) : ℂ)) =
        ((Real.exp (-((∑ p ∈ S1, v p) * τ ^ 2 / 2)) - Real.exp (-(PsiDeriv2 E lam u * t ^ 2 / 2)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
    -- Elementary |exp(-x) - exp(-y)| ≤ |x - y| for x, y ≥ 0
    have hexp_lip : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
      intro x y hx hy
      have h1 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.exp (-a) - Real.exp (-b) ≤ b - a := by
        intro a b ha hab
        have hfac : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        rw [hfac]
        have he1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h1m : 1 - Real.exp (-(b - a)) ≤ b - a := by
          have := Real.add_one_le_exp (-(b - a)); linarith
        have h1m_nn : 0 ≤ 1 - Real.exp (-(b - a)) := by
          have := Real.exp_le_one_iff.mpr (show -(b - a) ≤ 0 by linarith); linarith
        calc Real.exp (-a) * (1 - Real.exp (-(b - a))) ≤ 1 * (b - a) :=
              mul_le_mul he1 h1m h1m_nn (by norm_num)
          _ = b - a := one_mul _
      rcases le_total x y with hxy | hyx
      · rw [abs_of_nonneg (by linarith [Real.exp_le_exp.mpr (show -y ≤ -x by linarith)]),
          abs_of_nonpos (by linarith)]
        linarith [h1 x y hx hxy]
      · rw [abs_sub_comm (Real.exp (-x)), abs_of_nonneg (by linarith [Real.exp_le_exp.mpr (show -x ≤ -y by linarith)]),
          abs_of_nonneg (by linarith)]
        linarith [h1 y x hy hyx]
    have hx_nn : 0 ≤ (∑ p ∈ S1, v p) * τ ^ 2 / 2 := by
      have hv_sum : 0 ≤ ∑ p ∈ S1, v p := Finset.sum_nonneg fun p hp =>
        Finset.sum_nonneg fun i _ => mul_nonneg
          (tiltProb_nonneg E lam (blockX X j) u r (primeBlock_good h2B hhasse hp).1
            (primeBlock_good h2B hhasse hp).2 _) (sq_nonneg _)
      positivity
    have hPsiD2_ge1 : 1 ≤ PsiDeriv2 E lam u := (psi_calculus_proof E hlam0 hlam1).2.2.2.2.2.1 u
    have hPsiD2_le5 : PsiDeriv2 E lam u ≤ 5 := by
      obtain ⟨hd1, hd2, hd4, hdsum⟩ := galoisDensity_props_proof E
      unfold PsiDeriv2
      have hc : ∀ c : ℝ, 1 ≤ c → c ≤ 4 → (lam * Real.log c) ^ 2 * c ^ (-lam * u) ≤ 4 := by
        intro c hc1 hc4
        have hlog_nn : 0 ≤ Real.log c := Real.log_nonneg hc1
        have hlog_le : Real.log c ≤ 2 := by
          have h4 : (4 : ℝ) ≤ Real.exp 2 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
          simpa using Real.log_le_log (by linarith) (le_trans hc4 h4)
        have hc_le1 : c ^ (-lam * u) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by nlinarith only [hlam0, hu0])
        have hc_nn : 0 ≤ c ^ (-lam * u) := Real.rpow_nonneg (by linarith) _
        have hsq_le : (lam * Real.log c) ^ 2 ≤ 4 := by
          have h1 : lam * Real.log c ≤ 2 := by nlinarith only [hlam0, hlam1, hlog_nn, hlog_le]
          nlinarith only [h1, mul_nonneg hlam0 hlog_nn]
        nlinarith only [hsq_le, sq_nonneg (lam * Real.log c), hc_nn, hc_le1]
      have m1 := mul_le_mul_of_nonneg_left (hc 1 le_rfl (by norm_num)) hd1
      have m2 := mul_le_mul_of_nonneg_left (hc 2 (by norm_num) (by norm_num)) hd2
      have m4 := mul_le_mul_of_nonneg_left (hc 4 (by norm_num) le_rfl) hd4.le
      linarith
    have hy_nn : 0 ≤ PsiDeriv2 E lam u * t ^ 2 / 2 := by positivity
    refine le_trans (hexp_lip _ _ hx_nn hy_nn) ?_
    have hτ2 : τ ^ 2 = t ^ 2 / H := by
      dsimp only [τ]; rw [div_pow, Real.sq_sqrt hH_pos.le]
    rw [hτ2]
    have hfac : (∑ p ∈ S1, v p) * (t ^ 2 / H) / 2 - PsiDeriv2 E lam u * t ^ 2 / 2 =
        ((∑ p ∈ S1, v p) - H * PsiDeriv2 E lam u) * (t ^ 2 / (2 * H)) := by
      field_simp [hH_pos.ne']
    rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / (2 * H))]
    have hH1_eq : blockH X 1 = H - 4 * Real.log H := by
      rw [blockH_eq hX le_rfl]
      unfold blockTheta
      simp only [Nat.sub_self, pow_zero, one_mul, zpow_neg, Real.log_inv]
      rw [show (logLog X) ^ (4 : ℤ) = H ^ (4 : ℕ) by rfl, Real.log_pow]
      push_cast; dsimp only [H]; ring
    have hv_bd := hvar_sum X u lam hX hH hu0 huK hlam0 hlam1 r j (le_trans hn hnj)
    have hdiff_v : |(∑ p ∈ S1, v p) - H * PsiDeriv2 E lam u| ≤ (C_v + 20) * Real.log H := by
      have hsplit : (∑ p ∈ S1, v p) - H * PsiDeriv2 E lam u =
          ((∑ p ∈ S1, v p) - blockH X 1 * PsiDeriv2 E lam u) - 4 * Real.log H * PsiDeriv2 E lam u := by
        rw [hH1_eq]; ring
      rw [hsplit]
      have htri := abs_sub ((∑ p ∈ S1, v p) - blockH X 1 * PsiDeriv2 E lam u) (4 * Real.log H * PsiDeriv2 E lam u)
      have h2 : |4 * Real.log H * PsiDeriv2 E lam u| ≤ 20 * Real.log H := by
        rw [abs_of_nonneg (by positivity)]; nlinarith only [hPsiD2_le5, hlogH_ge1]
      have hCv_mul : C_v ≤ C_v * Real.log H := by
        have := mul_le_mul_of_nonneg_left hlogH_ge1 hCv_pos.le; linarith
      linarith
    have h2H_ge : Real.sqrt H ≤ 2 * H := by
      have := Real.mul_self_sqrt hH_pos.le; nlinarith only [this, hsqH_ge1]
    calc _ ≤ ((C_v + 20) * Real.log H) * (t ^ 2 / (2 * H)) :=
          mul_le_mul_of_nonneg_right hdiff_v (by positivity)
      _ = ((C_v + 20) * t ^ 2 * Real.log H) / (2 * H) := by ring
      _ ≤ ((C_v + 20) * t ^ 2 * Real.log H) / Real.sqrt H :=
          div_le_div_of_nonneg_left (by positivity) hsqH_pos h2H_ge
  -- Combine Steps 1, 2, 3!
  have htri :
      ‖Complex.exp (-Complex.I * (τ : ℂ) * ((blockH X n * PsiDeriv E lam u : ℝ) : ℂ)) *
          (∏ p ∈ S1, tiltCF_single E lam (blockX X j) u r p τ) -
        Complex.exp (-((PsiDeriv2 E lam u * t ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      ‖Complex.exp (-Complex.I * (τ : ℂ) * ((blockH X n * PsiDeriv E lam u : ℝ) : ℂ)) *
          (∏ p ∈ S1, tiltCF_single E lam (blockX X j) u r p τ) - ∏ p ∈ S1, aF p‖ +
      ‖(∏ p ∈ S1, aF p) - (∏ p ∈ S1, bF p)‖ +
      ‖(∏ p ∈ S1, bF p) - Complex.exp (-((PsiDeriv2 E lam u * t ^ 2 / 2 : ℝ) : ℂ))‖ := by
    have heq :
        Complex.exp (-Complex.I * (τ : ℂ) * ((blockH X n * PsiDeriv E lam u : ℝ) : ℂ)) *
          (∏ p ∈ S1, tiltCF_single E lam (blockX X j) u r p τ) -
        Complex.exp (-((PsiDeriv2 E lam u * t ^ 2 / 2 : ℝ) : ℂ)) =
        (Complex.exp (-Complex.I * (τ : ℂ) * ((blockH X n * PsiDeriv E lam u : ℝ) : ℂ)) *
          (∏ p ∈ S1, tiltCF_single E lam (blockX X j) u r p τ) - ∏ p ∈ S1, aF p) +
        ((∏ p ∈ S1, aF p) - (∏ p ∈ S1, bF p)) +
        ((∏ p ∈ S1, bF p) - Complex.exp (-((PsiDeriv2 E lam u * t ^ 2 / 2 : ℝ) : ℂ))) := by ring
    rw [heq]
    linarith [norm_add_le
      ((Complex.exp (-Complex.I * (τ : ℂ) * ((blockH X n * PsiDeriv E lam u : ℝ) : ℂ)) *
        (∏ p ∈ S1, tiltCF_single E lam (blockX X j) u r p τ) - ∏ p ∈ S1, aF p) +
       ((∏ p ∈ S1, aF p) - (∏ p ∈ S1, bF p)))
      ((∏ p ∈ S1, bF p) - Complex.exp (-((PsiDeriv2 E lam u * t ^ 2 / 2 : ℝ) : ℂ))),
      norm_add_le
      (Complex.exp (-Complex.I * (τ : ℂ) * ((blockH X n * PsiDeriv E lam u : ℝ) : ℂ)) *
        (∏ p ∈ S1, tiltCF_single E lam (blockX X j) u r p τ) - ∏ p ∈ S1, aF p)
      ((∏ p ∈ S1, aF p) - (∏ p ∈ S1, bF p))]
  have hsum_num :
      (C_m + 4 * (K + 3)) * |t| * Real.log H +
        (C_3 * (1 + C_m2) * |t| ^ 3 + C_v2 * S_p32 * t ^ 4) +
        (C_v + 20) * t ^ 2 * Real.log H ≤
      C_clt * (|t| ^ 3 + t ^ 4 + |t| * Real.log H + t ^ 2 * Real.log H + 1) := by
    have hC3_pos : 0 < C_3 := by dsimp only [C_3]; positivity
    have hCv2_pos : 0 < C_v2 := by dsimp only [C_v2, C_v1]; positivity
    have hCclt_nn : 0 ≤ C_clt := by dsimp only [C_clt]; positivity
    have tA : C_3 * (1 + C_m2) ≤ C_clt := by dsimp only [C_clt]; nlinarith only [hCm_pos, hCv_pos, hCv2_pos, hS32_nn, hK]
    have tB : C_v2 * S_p32 ≤ C_clt := by dsimp only [C_clt]; nlinarith only [hC3_pos, hCm2_pos, hCm_pos, hCv_pos, hK]
    have tC : C_m + 4 * (K + 3) ≤ C_clt := by dsimp only [C_clt]; nlinarith only [hC3_pos, hCm2_pos, hCv2_pos, hS32_nn, hCv_pos]
    have tD : C_v + 20 ≤ C_clt := by dsimp only [C_clt]; nlinarith only [hC3_pos, hCm2_pos, hCv2_pos, hS32_nn, hCm_pos, hK]
    have h1 : 0 ≤ |t| ^ 3 := by positivity
    have h2 : 0 ≤ t ^ 4 := by positivity
    have h3 : 0 ≤ |t| * Real.log H := by positivity
    have h4 : 0 ≤ t ^ 2 * Real.log H := by positivity
    nlinarith only [tA, tB, tC, tD, hCclt_nn, h1, h2, h3, h4]
  have hdiv_add :
      (C_m + 4 * (K + 3)) * |t| * Real.log H / Real.sqrt H +
        (C_3 * (1 + C_m2) * |t| ^ 3 + C_v2 * S_p32 * t ^ 4) / Real.sqrt H +
        (C_v + 20) * t ^ 2 * Real.log H / Real.sqrt H =
      ((C_m + 4 * (K + 3)) * |t| * Real.log H +
        (C_3 * (1 + C_m2) * |t| ^ 3 + C_v2 * S_p32 * t ^ 4) +
        (C_v + 20) * t ^ 2 * Real.log H) / Real.sqrt H := by ring
  have hfinal := div_le_div_of_nonneg_right hsum_num hsqH_pos.le
  linarith

end ShaTwistTails.Proofs
