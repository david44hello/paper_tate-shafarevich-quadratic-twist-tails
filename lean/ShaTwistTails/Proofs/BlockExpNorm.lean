/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.Arithmetic
public import ShaTwistTails.Proofs.BlockMGF
public import ShaTwistTails.Proofs.CharPolyAlg
public import ShaTwistTails.Proofs.Prop31
public import ShaTwistTails.Proofs.PsiCalculus
public import ShaTwistTails.Proofs.TaylorBlock
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exponential normalizer asymptotics and tilted single-prime characteristic functions (Section 4)

Proves:
1. Elementary analytic tools: `abs_log_one_add_sub_le`, `one_sub_cos_ge`, `norm_three_point_cf_sq`,
   and telescoping product bound `norm_prod_sub_prod_le`;
2. Single-prime exponential normalizer `expFactorSingle`:
   - `expFactorSingle_pos`, `expFactorSingle_bounds_small`, logarithmic expansion of `expFactorSingle`;
   - `prefix_expNorm_asymptotic`: `|log(∏_{i ≤ n} Z_i^{exp}) - H_n Ψ_λ(u)| ≤ C_norm`;
   - `blockZExp_bounds`: `c_blk ≤ Z_i^{exp} ≤ C_blk` (`i > 1`) and `exp(-C H) ≤ Z_1^{exp} ≤ exp(C H)`;
3. Tilted single-prime probability law `tiltProb`:
   - `tiltProb_nonneg`, `tiltProb_sum_one`;
   - single-prime tilted characteristic-function decay: `‖E_{r,u}[exp(i τ S_p)]‖ ≤ exp(-(τ²/2) a_p² w(p)²/p + C / p^{3/2})`;
   - tilted mean, variance, and third-moment bounds.
-/

@[expose] public section

open scoped BigOperators Classical

namespace ShaTwistTails.Proofs

/-! ## 1. Elementary analytic inequalities -/

/-- For `|y| ≤ 1/2`, `|log(1 + y) - y| ≤ 2 y²`. -/
lemma abs_log_one_add_sub_le {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |Real.log (1 + y) - y| ≤ 2 * y ^ 2 := by
  have hy_abs := abs_le.mp hy
  have h1y_pos : 0 < 1 + y := by linarith
  have h1y_ge : 1 / 2 ≤ 1 + y := by linarith
  have hup : Real.log (1 + y) ≤ y := by
    have := Real.log_le_sub_one_of_pos h1y_pos; linarith
  have hlo : y - 2 * y ^ 2 ≤ Real.log (1 + y) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1y_pos)
    rw [Real.log_inv] at hinv
    have hdiff : 1 - (1 + y)⁻¹ = y / (1 + y) := by field_simp [h1y_pos.ne']; ring
    have hgap : y - y / (1 + y) = y ^ 2 / (1 + y) := by field_simp [h1y_pos.ne']; ring
    have hgap_le : y ^ 2 / (1 + y) ≤ 2 * y ^ 2 := by
      calc y ^ 2 / (1 + y) ≤ y ^ 2 / (1 / 2) :=
            div_le_div_of_nonneg_left (sq_nonneg y) (by norm_num) h1y_ge
        _ = 2 * y ^ 2 := by ring
    linarith
  rw [abs_le]
  constructor <;> linarith [sq_nonneg y]

/-- Elementary cosine lower bound: `θ² / 2 - θ⁴ / 24 ≤ 1 - cos θ` for all `θ : ℝ`. -/
lemma one_sub_cos_ge (θ : ℝ) :
    θ ^ 2 / 2 - θ ^ 4 / 24 ≤ 1 - Real.cos θ := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 - t ^ 4 / 24 ≤ 1 - Real.cos t := by
    intro t ht
    -- Chain of 4 monotone functions on [0, ∞) vanishing at 0:
    -- f1(u) = u - sin u (deriv = 1 - cos u ≥ 0)
    -- f2(u) = cos u - 1 + u²/2 (deriv = u - sin u ≥ 0)
    -- f3(u) = sin u - u + u³/6 (deriv = cos u - 1 + u²/2 ≥ 0)
    -- f4(u) = 1 - cos u - u²/2 + u⁴/24 (deriv = sin u - u + u³/6 ≥ 0)
    have hf1 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - Real.sin u := by
      intro u hu
      let f : ℝ → ℝ := fun v => v - Real.sin v
      have hd : ∀ v : ℝ, HasDerivAt f (1 - Real.cos v) v := fun v =>
        (hasDerivAt_id' v).sub (Real.hasDerivAt_sin v)
      have hm : MonotoneOn f (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun v _ => (hd v).continuousAt.continuousWithinAt)
          (fun v _ => (hd v).differentiableAt.differentiableWithinAt)
          (fun v _ => by rw [(hd v).deriv]; linarith [Real.cos_le_one v])
      have := hm (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu hu
      simpa [f] using this
    have hf2 : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.cos u - 1 + u ^ 2 / 2 := by
      intro u hu
      let f : ℝ → ℝ := fun v => Real.cos v - 1 + v ^ 2 / 2
      have hd : ∀ v : ℝ, HasDerivAt f (v - Real.sin v) v := fun v => by
        have h1 := ((Real.hasDerivAt_cos v).sub (hasDerivAt_const v (1 : ℝ))).add
          (((hasDerivAt_id' v).pow 2).div_const 2)
        convert h1 using 1; ring
      have hm : MonotoneOn f (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun v _ => (hd v).continuousAt.continuousWithinAt)
          (fun v _ => (hd v).differentiableAt.differentiableWithinAt)
          (fun v hv => by rw [interior_Ici] at hv; rw [(hd v).deriv]; exact hf1 v hv.le)
      have := hm (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu hu
      simpa [f] using this
    have hf3 : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.sin u - u + u ^ 3 / 6 := by
      intro u hu
      let f : ℝ → ℝ := fun v => Real.sin v - v + v ^ 3 / 6
      have hd : ∀ v : ℝ, HasDerivAt f (Real.cos v - 1 + v ^ 2 / 2) v := fun v => by
        have h1 := ((Real.hasDerivAt_sin v).sub (hasDerivAt_id' v)).add
          (((hasDerivAt_id' v).pow 3).div_const 6)
        convert h1 using 1; ring
      have hm : MonotoneOn f (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun v _ => (hd v).continuousAt.continuousWithinAt)
          (fun v _ => (hd v).differentiableAt.differentiableWithinAt)
          (fun v hv => by rw [interior_Ici] at hv; rw [(hd v).deriv]; exact hf2 v hv.le)
      have := hm (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu hu
      simpa [f] using this
    let f4 : ℝ → ℝ := fun v => 1 - Real.cos v - v ^ 2 / 2 + v ^ 4 / 24
    have hd4 : ∀ v : ℝ, HasDerivAt f4 (Real.sin v - v + v ^ 3 / 6) v := fun v => by
      have h1 := (((hasDerivAt_const v (1 : ℝ)).sub (Real.hasDerivAt_cos v)).sub
        (((hasDerivAt_id' v).pow 2).div_const 2)).add (((hasDerivAt_id' v).pow 4).div_const 24)
      convert h1 using 1; ring
    have hm4 : MonotoneOn f4 (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun v _ => (hd4 v).continuousAt.continuousWithinAt)
        (fun v _ => (hd4 v).differentiableAt.differentiableWithinAt)
        (fun v hv => by rw [interior_Ici] at hv; rw [(hd4 v).deriv]; exact hf3 v hv.le)
    have h0 := hm4 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
    simp only [f4, Real.cos_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, add_zero] at h0
    linarith
  rcases le_total 0 θ with hθ | hθ
  · exact hnonneg θ hθ
  · have h4 : (-θ) ^ 4 = θ ^ 4 := by ring
    have := hnonneg (-θ) (by linarith)
    simpa [Real.cos_neg, h4] using this

/-- Exact 3-point characteristic-function modulus-squared identity:
for `q₀ + q₁ + q₂ = 1`,
`‖q₀ e^{i y₀} + q₁ e^{i y₁} + q₂ e^{i y₂}‖² = 1 - 2 q₀ q₁ (1 - cos(y₀ - y₁)) - 2 q₀ q₂ (1 - cos(y₀ - y₂)) - 2 q₁ q₂ (1 - cos(y₁ - y₂))`. -/
lemma norm_three_point_cf_sq {q₀ q₁ q₂ : ℝ} (hsum : q₀ + q₁ + q₂ = 1) (y₀ y₁ y₂ : ℝ) :
    ‖(q₀ : ℂ) * Complex.exp (Complex.I * (y₀ : ℂ)) +
      (q₁ : ℂ) * Complex.exp (Complex.I * (y₁ : ℂ)) +
      (q₂ : ℂ) * Complex.exp (Complex.I * (y₂ : ℂ))‖ ^ 2 =
      1 - 2 * q₀ * q₁ * (1 - Real.cos (y₀ - y₁)) -
          2 * q₀ * q₂ * (1 - Real.cos (y₀ - y₂)) -
          2 * q₁ * q₂ * (1 - Real.cos (y₁ - y₂)) := by
  have hexp : ∀ y : ℝ, Complex.exp (Complex.I * (y : ℂ)) =
      (Real.cos y : ℂ) + (Real.sin y : ℂ) * Complex.I := fun y => by
    rw [mul_comm Complex.I (y : ℂ), Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp y₀, hexp y₁, hexp y₂]
  set z : ℂ := (q₀ : ℂ) * ((Real.cos y₀ : ℂ) + (Real.sin y₀ : ℂ) * Complex.I) +
      (q₁ : ℂ) * ((Real.cos y₁ : ℂ) + (Real.sin y₁ : ℂ) * Complex.I) +
      (q₂ : ℂ) * ((Real.cos y₂ : ℂ) + (Real.sin y₂ : ℂ) * Complex.I)
  have hre : z.re = q₀ * Real.cos y₀ + q₁ * Real.cos y₁ + q₂ * Real.cos y₂ := by
    simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have him : z.im = q₀ * Real.sin y₀ + q₁ * Real.sin y₁ + q₂ * Real.sin y₂ := by
    simp only [z, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  have hc0 := Real.cos_sq_add_sin_sq y₀
  have hc1 := Real.cos_sq_add_sin_sq y₁
  have hc2 := Real.cos_sq_add_sin_sq y₂
  have hd01 := Real.cos_sub y₀ y₁
  have hd02 := Real.cos_sub y₀ y₂
  have hd12 := Real.cos_sub y₁ y₂
  have hsq : (q₀ + q₁ + q₂) ^ 2 = 1 := by rw [hsum, one_pow]
  linear_combination
    q₀ ^ 2 * hc0 + q₁ ^ 2 * hc1 + q₂ ^ 2 * hc2
    - 2 * q₀ * q₁ * hd01 - 2 * q₀ * q₂ * hd02 - 2 * q₁ * q₂ * hd12
    + hsq

/-- Telescoping bound for finite complex products of factors with norm `≤ 1`:
`‖∏_{p ∈ S} a p - ∏_{p ∈ S} b p‖ ≤ ∑_{p ∈ S} ‖a p - b p‖`. -/
lemma norm_prod_sub_prod_le {ι : Type*} (S : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ S, ‖a i‖ ≤ 1) (hb : ∀ i ∈ S, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ S, a i) - (∏ i ∈ S, b i)‖ ≤ ∑ i ∈ S, ‖a i - b i‖ := by
  have hprod_le1 : ∀ s : Finset ι, (∀ i ∈ s, ‖a i‖ ≤ 1) → ‖∏ i ∈ s, a i‖ ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert y t hy ih =>
        intro h
        rw [Finset.prod_insert hy, norm_mul]
        exact mul_le_one₀ (h y (Finset.mem_insert_self y t)) (norm_nonneg _)
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
      have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
          (a x - b x) * ∏ i ∈ s, a i + b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i)) := by ring
      rw [hsplit]
      have hprod_s : ‖∏ i ∈ s, a i‖ ≤ 1 := hprod_le1 s fun i hi => ha i (Finset.mem_insert_of_mem hi)
      have h1 : ‖(a x - b x) * ∏ i ∈ s, a i‖ ≤ ‖a x - b x‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hprod_s
      have h2 : ‖b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))‖ ≤
          ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hb x (Finset.mem_insert_self x s))
      have hih := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
        (fun i hi => hb i (Finset.mem_insert_of_mem hi))
      calc ‖(a x - b x) * ∏ i ∈ s, a i + b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))‖
          ≤ ‖(a x - b x) * ∏ i ∈ s, a i‖ + ‖b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))‖ :=
            norm_add_le _ _
        _ ≤ ‖a x - b x‖ + ∑ i ∈ s, ‖a i - b i‖ := by linarith

/-! ## 2. Single-prime real exponential normalizer `expFactorSingle` -/

/-- Single-prime real exponential normalizer `E_r[exp(u S_p - r P_p)]`. -/
noncomputable def expFactorSingle (E : ShortEllipticCurve) (lam x_j u : ℝ)
    (r : Fin 2) (p : ℕ) : ℝ :=
  indepExpSingle E r p (fun x => Real.exp (u * sTerm E lam x_j p x - (r.1 : ℝ) * pTerm E x_j p x))

/-- Leading `1/p` coefficient of `log expFactorSingle` WITH smoothing weights. -/
noncomputable def muTermSmooth (E : ShortEllipticCurve) (lam x_j u : ℝ)
    (r : Fin 2) (p : ℕ) : ℝ :=
  (1 / (p : ℝ)) *
    ((r.1 : ℝ) * (u - (r.1 : ℝ)) * (E.ap p) ^ 2 * wSmooth x_j p +
     ((u - (r.1 : ℝ)) / 2) * ((E.ap p) ^ 2 - 2) * wSmooth x_j (p ^ 2) +
     ((u - (r.1 : ℝ)) ^ 2 / 2) * (E.ap p) ^ 2 * (wSmooth x_j p) ^ 2 +
     ((E.cp p : ℝ) ^ (-(u * lam)) - 1))

/-- Leading `1/p` coefficient of `log expFactorSingle` WITHOUT smoothing weights (`w = 1`). -/
noncomputable def muTermUnsmooth (E : ShortEllipticCurve) (lam u : ℝ)
    (r : Fin 2) (p : ℕ) : ℝ :=
  ((u - (r.1 : ℝ)) * (u + (r.1 : ℝ) + 1) / 2) * ((E.ap p) ^ 2 / (p : ℝ)) -
    (u - (r.1 : ℝ)) / (p : ℝ) +
    ((E.cp p : ℝ) ^ (-(u * lam)) - 1) / (p : ℝ)

lemma expFactorSingle_bounds_small (E : ShortEllipticCurve) (r : Fin 2)
    {x_j K u lam : ℝ} (hxj : 2 ≤ x_j) (hK : 1 ≤ K)
    (hu0 : 0 ≤ u) (huK : u ≤ K) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {p : ℕ} (hp : 3 ≤ p) (hap : |E.ap p| ≤ 2)
    (hcp : E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4) :
    Real.exp (-(5 * (K + 1))) ≤ expFactorSingle E lam x_j u r p ∧
    expFactorSingle E lam x_j u r p ≤ Real.exp (5 * (K + 1)) := by
  have hlogcp_le : Real.log (E.cp p : ℝ) ≤ 2 := by
    have hle4 : (E.cp p : ℝ) ≤ 4 := by rcases hcp with h | h | h <;> rw [h] <;> norm_num
    have hcp_pos : (0 : ℝ) < (E.cp p : ℝ) := by rcases hcp with h | h | h <;> rw [h] <;> norm_num
    have h4_le : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h1; linarith
    simpa using Real.log_le_log hcp_pos (le_trans hle4 h4_le)
  have hlogcp_nn : 0 ≤ Real.log (E.cp p : ℝ) := by
    apply Real.log_nonneg; rcases hcp with h | h | h <;> rw [h] <;> norm_num
  have hur : |u - (r.1 : ℝ)| ≤ K + 1 := by
    have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := by fin_cases r <;> norm_num
    have hr1 : (r.1 : ℝ) ≤ 1 := by fin_cases r <;> norm_num
    rw [abs_le]; constructor <;> linarith
  have hpt : ∀ i : Fin 3,
      |u * sTerm E lam x_j p (val3 i) - (r.1 : ℝ) * pTerm E x_j p (val3 i)| ≤ 5 * (K + 1) := by
    intro i
    have hval : val3 i = 0 ∨ val3 i = 1 ∨ val3 i = -1 := by fin_cases i <;> simp [val3]
    have hrew : u * sTerm E lam x_j p (val3 i) - (r.1 : ℝ) * pTerm E x_j p (val3 i) =
        (u - (r.1 : ℝ)) * pTerm E x_j p (val3 i) - (u * lam) * dTerm E p (val3 i) := by
      unfold sTerm; ring
    rw [hrew]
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
    have hul : |u * lam| ≤ K + 1 := by
      rw [abs_of_nonneg (mul_nonneg hu0 hlam0)]
      nlinarith
    calc |(u - (r.1 : ℝ)) * pTerm E x_j p (val3 i) - u * lam * dTerm E p (val3 i)|
        ≤ |(u - (r.1 : ℝ)) * pTerm E x_j p (val3 i)| + |u * lam * dTerm E p (val3 i)| := abs_sub _ _
      _ = |u - (r.1 : ℝ)| * |pTerm E x_j p (val3 i)| + |u * lam| * |dTerm E p (val3 i)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (K + 1) * 3 + (K + 1) * 2 := by
          linarith [mul_le_mul hur hp_le3 (abs_nonneg _) (by linarith),
            mul_le_mul hul hd_abs (abs_nonneg _) (by linarith)]
      _ = 5 * (K + 1) := by ring
  unfold expFactorSingle indepExpSingle
  constructor
  · calc Real.exp (-(5 * (K + 1)))
        = (∑ i : Fin 3, probR E r p (val3 i)) * Real.exp (-(5 * (K + 1))) := by
          rw [probR_sum_one E r hp hap, one_mul]
      _ = ∑ i : Fin 3, probR E r p (val3 i) * Real.exp (-(5 * (K + 1))) := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin 3, probR E r p (val3 i) *
            Real.exp (u * sTerm E lam x_j p (val3 i) - (r.1 : ℝ) * pTerm E x_j p (val3 i)) := by
          apply Finset.sum_le_sum; intro i _
          apply mul_le_mul_of_nonneg_left _ (probR_nonneg E r hp hap _)
          exact Real.exp_le_exp.mpr (abs_le.mp (hpt i)).1
  · calc ∑ i : Fin 3, probR E r p (val3 i) *
            Real.exp (u * sTerm E lam x_j p (val3 i) - (r.1 : ℝ) * pTerm E x_j p (val3 i))
        ≤ ∑ i : Fin 3, probR E r p (val3 i) * Real.exp (5 * (K + 1)) := by
          apply Finset.sum_le_sum; intro i _
          apply mul_le_mul_of_nonneg_left _ (probR_nonneg E r hp hap _)
          exact Real.exp_le_exp.mpr (abs_le.mp (hpt i)).2
      _ = (∑ i : Fin 3, probR E r p (val3 i)) * Real.exp (5 * (K + 1)) := (Finset.sum_mul _ _ _).symm
      _ = Real.exp (5 * (K + 1)) := by rw [probR_sum_one E r hp hap, one_mul]

lemma expFactorSingle_pos (E : ShortEllipticCurve) (lam x_j u : ℝ) (r : Fin 2)
    {p : ℕ} (hp : 3 ≤ p) (hap : |E.ap p| ≤ 2) :
    0 < expFactorSingle E lam x_j u r p := by
  unfold expFactorSingle indepExpSingle
  -- At least one of probR (val3 i) is positive because they sum to 1
  have hsum1 := probR_sum_one E r hp hap
  by_contra hle
  push Not at hle
  have hzero : ∀ i : Fin 3, probR E r p (val3 i) *
      Real.exp (u * sTerm E lam x_j p (val3 i) - (r.1 : ℝ) * pTerm E x_j p (val3 i)) = 0 := by
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        0 ≤ probR E r p (val3 i) *
          Real.exp (u * sTerm E lam x_j p (val3 i) - (r.1 : ℝ) * pTerm E x_j p (val3 i)) :=
      fun i _ => mul_nonneg (probR_nonneg E r hp hap _) (Real.exp_pos _).le
    have hsum0 : ∑ i : Fin 3, probR E r p (val3 i) *
        Real.exp (u * sTerm E lam x_j p (val3 i) - (r.1 : ℝ) * pTerm E x_j p (val3 i)) = 0 :=
      le_antisymm hle (Finset.sum_nonneg hall)
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg hall).mp hsum0 i (Finset.mem_univ i)
  have hp0 : ∀ i : Fin 3, probR E r p (val3 i) = 0 := fun i =>
    (mul_eq_zero.mp (hzero i)).resolve_right (Real.exp_pos _).ne'
  have : ∑ i : Fin 3, probR E r p (val3 i) = 0 := Finset.sum_eq_zero fun i _ => hp0 i
  linarith

set_option maxHeartbeats 1200000 in
/-- Quantitative single-prime asymptotic for `expFactorSingle` at `p ≥ 40`:
`|expFactorSingle - (1 + muTermSmooth)| ≤ 1000 * exp(6 (K + 1)) / (p * √p)`. -/
lemma expFactorSingle_approx (E : ShortEllipticCurve) (r : Fin 2)
    {x_j K u lam : ℝ} (hxj : 2 ≤ x_j) (hK : 1 ≤ K)
    (hu0 : 0 ≤ u) (huK : u ≤ K) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {p : ℕ} (hp : 40 ≤ p) (hap : |E.ap p| ≤ 2)
    (hcp : E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4) :
    |expFactorSingle E lam x_j u r p - (1 + muTermSmooth E lam x_j u r p)| ≤
      1000 * Real.exp (6 * (K + 1)) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
  have hpR : (40 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsqp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsqp_ge6 : 6 ≤ Real.sqrt (p : ℝ) := by
    have : Real.sqrt 36 ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt (by linarith)
    have h36 : Real.sqrt 36 = 6 := by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hp_sq_eq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
  obtain ⟨hp0, hpm_sum, hpm_diff⟩ := probR_asymptotics E r hp hap
  let α : ℝ := u - (r.1 : ℝ)
  have hα_abs : |α| ≤ K + 1 := by
    have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := by fin_cases r <;> norm_num
    have hr1 : (r.1 : ℝ) ≤ 1 := by fin_cases r <;> norm_num
    rw [abs_le]; constructor <;> dsimp only [α] <;> linarith
  let A : ℝ := E.ap p / Real.sqrt (p : ℝ) * wSmooth x_j p
  let B2 : ℝ := ((E.ap p) ^ 2 - 2) / (2 * (p : ℝ)) * wSmooth x_j (p ^ 2)
  have hA_abs : |A| ≤ 2 / Real.sqrt (p : ℝ) := by
    dsimp only [A]
    have hwnn := wSmooth_nonneg x_j p
    have hwle := wSmooth_le_one (x := x_j) (by linarith) (by omega : 1 ≤ p)
    rw [abs_mul, abs_div, abs_of_pos hsqp_pos, abs_of_nonneg hwnn]
    calc |E.ap p| / Real.sqrt (p : ℝ) * wSmooth x_j p
        ≤ (2 / Real.sqrt (p : ℝ)) * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right hap hsqp_pos.le) hwle hwnn (by positivity)
      _ = 2 / Real.sqrt (p : ℝ) := mul_one _
  have hB2_abs : |B2| ≤ 1 / (p : ℝ) := by
    dsimp only [B2]
    have hwnn := wSmooth_nonneg x_j (p ^ 2)
    have hwle := wSmooth_le_one (x := x_j) (by linarith) (by nlinarith : 1 ≤ p ^ 2)
    have hapsq : |(E.ap p) ^ 2 - 2| ≤ 2 := by
      have h1 : (E.ap p) ^ 2 ≤ 4 := by
        have := sq_le_sq.mpr (show |E.ap p| ≤ |(2 : ℝ)| by simpa using hap); linarith
      rw [abs_le]; constructor <;> linarith [sq_nonneg (E.ap p)]
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * (p : ℝ)), abs_of_nonneg hwnn]
    calc |(E.ap p) ^ 2 - 2| / (2 * (p : ℝ)) * wSmooth x_j (p ^ 2)
        ≤ (2 / (2 * (p : ℝ))) * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right hapsq (by positivity)) hwle hwnn (by positivity)
      _ = 1 / (p : ℝ) := by field_simp [hp_pos.ne']
  have hp1_eq : pTerm E x_j p 1 = A + B2 := by simp [pTerm, A, B2]
  have hpm1_eq : pTerm E x_j p (-1) = -A + B2 := by simp [pTerm, A, B2]; ring
  -- Expand expFactorSingle over {0, 1, -1}
  have hv0 : val3 0 = 0 := rfl
  have hv1 : val3 1 = 1 := rfl
  have hv2 : val3 2 = -1 := rfl
  have hcp_pos : (0 : ℝ) < (E.cp p : ℝ) := by rcases hcp with h | h | h <;> rw [h] <;> norm_num
  have hcp_rpow : Real.exp (-(u * lam * Real.log (E.cp p : ℝ))) = (E.cp p : ℝ) ^ (-(u * lam)) := by
    rw [Real.rpow_def_of_pos hcp_pos]; congr 1; ring
  have hexp_expand : expFactorSingle E lam x_j u r p =
      probR E r p 0 * (E.cp p : ℝ) ^ (-(u * lam)) +
      probR E r p 1 * Real.exp (α * (A + B2)) +
      probR E r p (-1) * Real.exp (α * (-A + B2)) := by
    unfold expFactorSingle indepExpSingle sTerm
    rw [Fin.sum_univ_three, hv0, hv1, hv2]
    dsimp only
    rw [pTerm_zero, dTerm_zero,
      dTerm_pm E p (Or.inl rfl), dTerm_pm E p (Or.inr rfl), hp1_eq, hpm1_eq]
    have h0 : u * (0 - lam * Real.log (E.cp p : ℝ)) - (r.1 : ℝ) * 0 =
        -(u * lam * Real.log (E.cp p : ℝ)) := by ring
    have h1 : u * (A + B2 - lam * 0) - (r.1 : ℝ) * (A + B2) = α * (A + B2) := by
      dsimp only [α]; ring
    have hm1 : u * (-A + B2 - lam * 0) - (r.1 : ℝ) * (-A + B2) = α * (-A + B2) := by
      dsimp only [α]; ring
    rw [h0, h1, hm1, hcp_rpow]
  -- Cubic Taylor remainder on exp(t) = 1 + t + t^2/2 + R_3(t)
  have hexp_cub : ∀ t : ℝ, |t| ≤ 3 * (K + 1) / Real.sqrt (p : ℝ) →
      |Real.exp t - (1 + t + t ^ 2 / 2)| ≤ 5 * Real.exp (6 * (K + 1)) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    intro t ht
    have h1 := abs_taylorPoly_sub_exp_le 2 t
    have ht2 : taylorPoly 2 t = 1 + t + t ^ 2 / 2 := by
      simp [taylorPoly, Finset.sum_range_succ, Nat.factorial]
    rw [ht2, abs_sub_comm] at h1
    have h3f : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [h3f] at h1
    have ht_le : |t| ≤ 3 * (K + 1) := by
      calc |t| ≤ 3 * (K + 1) / Real.sqrt (p : ℝ) := ht
        _ ≤ 3 * (K + 1) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        _ = 3 * (K + 1) := div_one _
    have ht3 : |t| ^ 3 ≤ 27 * (K + 1) ^ 3 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      calc |t| ^ 3 ≤ (3 * (K + 1) / Real.sqrt (p : ℝ)) ^ 3 := pow_le_pow_left₀ (abs_nonneg t) ht 3
        _ = 27 * (K + 1) ^ 3 / (Real.sqrt (p : ℝ) ^ 2 * Real.sqrt (p : ℝ)) := by ring
        _ = 27 * (K + 1) ^ 3 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by rw [Real.sq_sqrt hp_pos.le]
    have hK3_le : (K + 1) ^ 3 ≤ Real.exp (3 * (K + 1)) := by
      have hK1 : K + 1 ≤ Real.exp (K + 1) := by linarith [Real.add_one_le_exp (K + 1)]
      calc (K + 1) ^ 3 ≤ (Real.exp (K + 1)) ^ 3 := pow_le_pow_left₀ (by linarith) hK1 3
        _ = Real.exp (3 * (K + 1)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    calc |Real.exp t - (1 + t + t ^ 2 / 2)|
        ≤ |t| ^ 3 / 6 * Real.exp |t| := h1
      _ ≤ (27 * (K + 1) ^ 3 / ((p : ℝ) * Real.sqrt (p : ℝ)) / 6) * Real.exp (3 * (K + 1)) :=
          mul_le_mul (div_le_div_of_nonneg_right ht3 (by norm_num))
            (Real.exp_le_exp.mpr ht_le) (Real.exp_pos _).le (by positivity)
      _ ≤ (5 * Real.exp (3 * (K + 1)) / ((p : ℝ) * Real.sqrt (p : ℝ))) * Real.exp (3 * (K + 1)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          have : 27 * (K + 1) ^ 3 / 6 ≤ 5 * Real.exp (3 * (K + 1)) := by
            linarith [hK3_le, Real.exp_pos (3 * (K + 1))]
          calc 27 * (K + 1) ^ 3 / ((p : ℝ) * Real.sqrt (p : ℝ)) / 6
              = (27 * (K + 1) ^ 3 / 6) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
            _ ≤ (5 * Real.exp (3 * (K + 1))) / ((p : ℝ) * Real.sqrt (p : ℝ)) :=
                div_le_div_of_nonneg_right this (by positivity)
      _ = 5 * Real.exp (6 * (K + 1)) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          have : Real.exp (3 * (K + 1)) * Real.exp (3 * (K + 1)) = Real.exp (6 * (K + 1)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc 5 * Real.exp (3 * (K + 1)) / ((p : ℝ) * Real.sqrt (p : ℝ)) * Real.exp (3 * (K + 1))
              = 5 * (Real.exp (3 * (K + 1)) * Real.exp (3 * (K + 1))) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
            _ = 5 * Real.exp (6 * (K + 1)) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by rw [this]
  have ht1_bd : |α * (A + B2)| ≤ 3 * (K + 1) / Real.sqrt (p : ℝ) := by
    rw [abs_mul]
    have hAB : |A + B2| ≤ 3 / Real.sqrt (p : ℝ) := by
      have h1 : 1 / (p : ℝ) ≤ 1 / Real.sqrt (p : ℝ) :=
        one_div_le_one_div_of_le hsqp_pos (by nlinarith)
      have hadd : 2 / Real.sqrt (p : ℝ) + 1 / Real.sqrt (p : ℝ) = 3 / Real.sqrt (p : ℝ) := by ring
      linarith [abs_add_le A B2]
    calc |α| * |A + B2| ≤ (K + 1) * (3 / Real.sqrt (p : ℝ)) :=
          mul_le_mul hα_abs hAB (abs_nonneg _) (by linarith)
      _ = 3 * (K + 1) / Real.sqrt (p : ℝ) := by ring
  have htm1_bd : |α * (-A + B2)| ≤ 3 * (K + 1) / Real.sqrt (p : ℝ) := by
    rw [abs_mul]
    have hAB : |-A + B2| ≤ 3 / Real.sqrt (p : ℝ) := by
      have h1 : 1 / (p : ℝ) ≤ 1 / Real.sqrt (p : ℝ) :=
        one_div_le_one_div_of_le hsqp_pos (by nlinarith)
      have h2 := abs_add_le (-A) B2
      rw [abs_neg] at h2
      have hadd : 2 / Real.sqrt (p : ℝ) + 1 / Real.sqrt (p : ℝ) = 3 / Real.sqrt (p : ℝ) := by ring
      linarith
    calc |α| * |-A + B2| ≤ (K + 1) * (3 / Real.sqrt (p : ℝ)) :=
          mul_le_mul hα_abs hAB (abs_nonneg _) (by linarith)
      _ = 3 * (K + 1) / Real.sqrt (p : ℝ) := by ring
  -- Write the quadratic approximation explicitly and split off the main term
  let Psum := probR E r p 1 + probR E r p (-1)
  let Pdiff := probR E r p 1 - probR E r p (-1)
  have hP1_nn := probR_nonneg E r (by omega : 3 ≤ p) hap 1
  have hPm1_nn := probR_nonneg E r (by omega : 3 ≤ p) hap (-1)
  have hPsum_le1 : Psum ≤ 1 := by
    have h0nn := probR_nonneg E r (by omega : 3 ≤ p) hap 0
    have hsum1 := probR_sum_one E r (by omega : 3 ≤ p) hap
    rw [Fin.sum_univ_three, hv0, hv1, hv2] at hsum1
    dsimp only [Psum]; linarith
  have hquad_alg :
      probR E r p 1 * (1 + α * (A + B2) + (α * (A + B2)) ^ 2 / 2) +
      probR E r p (-1) * (1 + α * (-A + B2) + (α * (-A + B2)) ^ 2 / 2) =
      Psum + α * Pdiff * A + α * Psum * B2 + (α ^ 2 / 2) * Psum * A ^ 2 +
      α ^ 2 * Pdiff * A * B2 + (α ^ 2 / 2) * Psum * B2 ^ 2 := by
    dsimp only [Psum, Pdiff]; ring
  have hmu_eq :
      1 + muTermSmooth E lam x_j u r p =
        (1 / (p : ℝ)) * (E.cp p : ℝ) ^ (-(u * lam)) + (1 - 1 / (p : ℝ)) +
        α * ((r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ)) * A +
        α * B2 + (α ^ 2 / 2) * A ^ 2 := by
    have hAsq : A ^ 2 = (E.ap p) ^ 2 / (p : ℝ) * (wSmooth x_j p) ^ 2 := by
      dsimp only [A]; rw [mul_pow, div_pow, Real.sq_sqrt hp_pos.le]
    have hAprod : ((r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ)) * A =
        (r.1 : ℝ) * (E.ap p) ^ 2 / (p : ℝ) * wSmooth x_j p := by
      dsimp only [A]
      calc (r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ) * (E.ap p / Real.sqrt (p : ℝ) * wSmooth x_j p)
          = (r.1 : ℝ) * (E.ap p) ^ 2 / (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) * wSmooth x_j p := by ring
        _ = (r.1 : ℝ) * (E.ap p) ^ 2 / (p : ℝ) * wSmooth x_j p := by rw [hp_sq_eq]
    rw [hAsq, mul_assoc α, hAprod]
    unfold muTermSmooth
    dsimp only [α, B2]
    ring
  -- Bound each piece of the difference!
  have hK1_le_exp : K + 1 ≤ Real.exp (6 * (K + 1)) := by
    have := Real.add_one_le_exp (6 * (K + 1)); linarith
  have hK2_le_exp : (K + 1) ^ 2 ≤ Real.exp (6 * (K + 1)) := by
    have h1 : K + 1 ≤ Real.exp (K + 1) := by linarith [Real.add_one_le_exp (K + 1)]
    calc (K + 1) ^ 2 ≤ (Real.exp (K + 1)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
      _ = Real.exp (2 * (K + 1)) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ Real.exp (6 * (K + 1)) := Real.exp_le_exp.mpr (by linarith)
  have hinv_p2 : (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    apply one_div_le_one_div_of_le (mul_pos hp_pos hsqp_pos)
    rw [sq]; exact mul_le_mul_of_nonneg_left (by nlinarith) hp_pos.le
  have hcp_le1 : (E.cp p : ℝ) ^ (-(u * lam)) ≤ 1 := by
    have hcp1 : (1 : ℝ) ≤ (E.cp p : ℝ) := by rcases hcp with h | h | h <;> rw [h] <;> norm_num
    exact Real.rpow_le_one_of_one_le_of_nonpos hcp1 (by nlinarith)
  have hcp_nn : 0 ≤ (E.cp p : ℝ) ^ (-(u * lam)) := Real.rpow_nonneg hcp_pos.le _
  -- Term 1: Taylor error ≤ 5 exp(6(K+1)) / (p √p)
  have herr_tay :
      |probR E r p 1 * (Real.exp (α * (A + B2)) - (1 + α * (A + B2) + (α * (A + B2)) ^ 2 / 2)) +
       probR E r p (-1) * (Real.exp (α * (-A + B2)) - (1 + α * (-A + B2) + (α * (-A + B2)) ^ 2 / 2))| ≤
      5 * Real.exp (6 * (K + 1)) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    calc _ ≤ |probR E r p 1 * (Real.exp (α * (A + B2)) - (1 + α * (A + B2) + (α * (A + B2)) ^ 2 / 2))| +
             |probR E r p (-1) * (Real.exp (α * (-A + B2)) - (1 + α * (-A + B2) + (α * (-A + B2)) ^ 2 / 2))| :=
          abs_add_le _ _
      _ = probR E r p 1 * |Real.exp (α * (A + B2)) - (1 + α * (A + B2) + (α * (A + B2)) ^ 2 / 2)| +
          probR E r p (-1) * |Real.exp (α * (-A + B2)) - (1 + α * (-A + B2) + (α * (-A + B2)) ^ 2 / 2)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hP1_nn, abs_of_nonneg hPm1_nn]
      _ ≤ Psum * (5 * Real.exp (6 * (K + 1)) / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
          have h1 := hexp_cub _ ht1_bd
          have h2 := hexp_cub _ htm1_bd
          have m1 := mul_le_mul_of_nonneg_left h1 hP1_nn
          have m2 := mul_le_mul_of_nonneg_left h2 hPm1_nn
          dsimp only [Psum]
          linarith only [m1, m2]
      _ ≤ 1 * (5 * Real.exp (6 * (K + 1)) / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
          mul_le_mul_of_nonneg_right hPsum_le1 (by positivity)
      _ = 5 * Real.exp (6 * (K + 1)) / ((p : ℝ) * Real.sqrt (p : ℝ)) := one_mul _
  -- Term 2: (prob0 - 1/p) * c_p^{-uλ} + (Psum - (1 - 1/p)) ≤ 80 / (p √p)
  have herr_0 : |(probR E r p 0 - 1 / (p : ℝ)) * (E.cp p : ℝ) ^ (-(u * lam))| ≤
      40 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    rw [abs_mul, abs_of_nonneg hcp_nn]
    calc |probR E r p 0 - 1 / (p : ℝ)| * (E.cp p : ℝ) ^ (-(u * lam))
        ≤ (40 / (p : ℝ) ^ 2) * 1 := mul_le_mul hp0 hcp_le1 hcp_nn (by positivity)
      _ = 40 * (1 / (p : ℝ) ^ 2) := by ring
      _ ≤ 40 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := mul_le_mul_of_nonneg_left hinv_p2 (by norm_num)
      _ = 40 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
  have herr_sum : |Psum - (1 - 1 / (p : ℝ))| ≤ 40 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    calc |Psum - (1 - 1 / (p : ℝ))| ≤ 40 / (p : ℝ) ^ 2 := hpm_sum
      _ = 40 * (1 / (p : ℝ) ^ 2) := by ring
      _ ≤ 40 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := mul_le_mul_of_nonneg_left hinv_p2 (by norm_num)
      _ = 40 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
  -- Term 3: α * (Pdiff - r a_p / √p) * A ≤ 200 (K+1) / (p √p)
  have herr_diff : |α * (Pdiff - (r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ)) * A| ≤
      200 * (K + 1) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    rw [abs_mul, abs_mul]
    have hA_le2 : |A| ≤ 2 := le_trans hA_abs (by rw [div_le_iff₀ hsqp_pos]; linarith)
    calc |α| * |Pdiff - (r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ)| * |A|
        ≤ (K + 1) * (100 / ((p : ℝ) * Real.sqrt (p : ℝ))) * 2 := by
          apply mul_le_mul _ hA_le2 (abs_nonneg _) (by positivity)
          exact mul_le_mul hα_abs hpm_diff (abs_nonneg _) (by linarith)
      _ = 200 * (K + 1) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
  -- Term 4: α * (Psum - 1) * B2 ≤ 2 (K+1) / (p √p)
  have hPsum_sub1 : |Psum - 1| ≤ 2 / (p : ℝ) := by
    have heq : Psum - 1 = (Psum - (1 - 1 / (p : ℝ))) - 1 / (p : ℝ) := by ring
    rw [heq]
    have h1 : 40 / (p : ℝ) ^ 2 ≤ 1 / (p : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hp_pos) hp_pos]; nlinarith only [hpR, hp_pos]
    have hadd : 1 / (p : ℝ) + 1 / (p : ℝ) = 2 / (p : ℝ) := by ring
    have habs1 : |1 / (p : ℝ)| = 1 / (p : ℝ) := abs_of_pos (by positivity)
    have hsub := abs_sub (Psum - (1 - 1 / (p : ℝ))) (1 / (p : ℝ))
    linarith only [hsub, hpm_sum, h1, hadd, habs1]
  have herr_B2 : |α * (Psum - 1) * B2| ≤ 2 * (K + 1) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    rw [abs_mul, abs_mul]
    calc |α| * |Psum - 1| * |B2|
        ≤ (K + 1) * (2 / (p : ℝ)) * (1 / (p : ℝ)) := by
          apply mul_le_mul _ hB2_abs (abs_nonneg _) (by positivity)
          exact mul_le_mul hα_abs hPsum_sub1 (abs_nonneg _) (by linarith)
      _ = 2 * (K + 1) * (1 / (p : ℝ) ^ 2) := by ring
      _ ≤ 2 * (K + 1) * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv_p2 (by positivity)
      _ = 2 * (K + 1) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
  -- Term 5: (α²/2) * (Psum - 1) * A² ≤ 4 (K+1)² / (p √p)
  have herr_A2 : |(α ^ 2 / 2) * (Psum - 1) * A ^ 2| ≤
      4 * (K + 1) ^ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_pow]
    have hAsq : |A| ^ 2 ≤ 4 / (p : ℝ) := by
      calc |A| ^ 2 ≤ (2 / Real.sqrt (p : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg A) hA_abs 2
        _ = 4 / (p : ℝ) := by rw [div_pow, Real.sq_sqrt hp_pos.le]; norm_num
    calc |α| ^ 2 / 2 * |Psum - 1| * |A| ^ 2
        ≤ (K + 1) ^ 2 / 2 * (2 / (p : ℝ)) * (4 / (p : ℝ)) := by
          apply mul_le_mul _ hAsq (sq_nonneg _) (by positivity)
          exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hα_abs 2) (by norm_num))
            hPsum_sub1 (abs_nonneg _) (by positivity)
      _ = 4 * (K + 1) ^ 2 * (1 / (p : ℝ) ^ 2) := by ring
      _ ≤ 4 * (K + 1) ^ 2 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv_p2 (by positivity)
      _ = 4 * (K + 1) ^ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
  -- Term 6: α² * Pdiff * A * B2 + (α²/2) * Psum * B2² ≤ 5 (K+1)² / (p √p)
  have hPdiff_le1 : |Pdiff| ≤ 1 := by
    dsimp only [Pdiff]
    rw [abs_le]; constructor <;> linarith
  have herr_AB : |α ^ 2 * Pdiff * A * B2| ≤ 2 * (K + 1) ^ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow]
    calc |α| ^ 2 * |Pdiff| * |A| * |B2|
        ≤ (K + 1) ^ 2 * 1 * (2 / Real.sqrt (p : ℝ)) * (1 / (p : ℝ)) := by
          apply mul_le_mul _ hB2_abs (abs_nonneg _) (by positivity)
          apply mul_le_mul _ hA_abs (abs_nonneg _) (by positivity)
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hα_abs 2) hPdiff_le1 (abs_nonneg _) (by positivity)
      _ = 2 * (K + 1) ^ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
  have herr_B2sq : |(α ^ 2 / 2) * Psum * B2 ^ 2| ≤
      1 * (K + 1) ^ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_pow,
      abs_of_nonneg (a := Psum) (by dsimp only [Psum]; linarith)]
    have hBsq : |B2| ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
      calc |B2| ^ 2 ≤ (1 / (p : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg B2) hB2_abs 2
        _ = 1 / (p : ℝ) ^ 2 := by ring
    calc |α| ^ 2 / 2 * Psum * |B2| ^ 2
        ≤ (K + 1) ^ 2 / 2 * 1 * (1 / (p : ℝ) ^ 2) := by
          apply mul_le_mul _ hBsq (sq_nonneg _) (by positivity)
          exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hα_abs 2) (by norm_num))
            hPsum_le1 (by dsimp only [Psum]; linarith) (by positivity)
      _ = (K + 1) ^ 2 / 2 * (1 / (p : ℝ) ^ 2) := by ring
      _ ≤ (K + 1) ^ 2 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
          have h1 : (K + 1) ^ 2 / 2 ≤ (K + 1) ^ 2 := by linarith [sq_nonneg (K + 1)]
          exact mul_le_mul h1 hinv_p2 (by positivity) (by positivity)
      _ = 1 * (K + 1) ^ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
  -- Combine all 8 pieces!
  have hdecomp :
      expFactorSingle E lam x_j u r p - (1 + muTermSmooth E lam x_j u r p) =
        (probR E r p 1 * (Real.exp (α * (A + B2)) - (1 + α * (A + B2) + (α * (A + B2)) ^ 2 / 2)) +
         probR E r p (-1) * (Real.exp (α * (-A + B2)) - (1 + α * (-A + B2) + (α * (-A + B2)) ^ 2 / 2))) +
        (probR E r p 0 - 1 / (p : ℝ)) * (E.cp p : ℝ) ^ (-(u * lam)) +
        (Psum - (1 - 1 / (p : ℝ))) +
        α * (Pdiff - (r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ)) * A +
        α * (Psum - 1) * B2 +
        (α ^ 2 / 2) * (Psum - 1) * A ^ 2 +
        α ^ 2 * Pdiff * A * B2 +
        (α ^ 2 / 2) * Psum * B2 ^ 2 := by
    rw [hexp_expand, hmu_eq]
    linear_combination hquad_alg
  rw [hdecomp]
  have h1_le_exp : (1 : ℝ) ≤ Real.exp (6 * (K + 1)) := Real.one_le_exp (by positivity)
  have htri : |expFactorSingle E lam x_j u r p - (1 + muTermSmooth E lam x_j u r p)| ≤
      (5 * Real.exp (6 * (K + 1)) + 40 + 40 + 200 * (K + 1) + 2 * (K + 1) +
        4 * (K + 1) ^ 2 + 2 * (K + 1) ^ 2 + 1 * (K + 1) ^ 2) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
    rw [hdecomp]
    -- Apply abs_add_le 7 times
    have t1 := abs_add_le
      ((probR E r p 1 * (Real.exp (α * (A + B2)) - (1 + α * (A + B2) + (α * (A + B2)) ^ 2 / 2)) +
        probR E r p (-1) * (Real.exp (α * (-A + B2)) - (1 + α * (-A + B2) + (α * (-A + B2)) ^ 2 / 2))) +
       (probR E r p 0 - 1 / (p : ℝ)) * (E.cp p : ℝ) ^ (-(u * lam)) +
       (Psum - (1 - 1 / (p : ℝ))) +
       α * (Pdiff - (r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ)) * A +
       α * (Psum - 1) * B2 +
       (α ^ 2 / 2) * (Psum - 1) * A ^ 2 +
       α ^ 2 * Pdiff * A * B2)
      ((α ^ 2 / 2) * Psum * B2 ^ 2)
    have t2 := abs_add_le
      ((probR E r p 1 * (Real.exp (α * (A + B2)) - (1 + α * (A + B2) + (α * (A + B2)) ^ 2 / 2)) +
        probR E r p (-1) * (Real.exp (α * (-A + B2)) - (1 + α * (-A + B2) + (α * (-A + B2)) ^ 2 / 2))) +
       (probR E r p 0 - 1 / (p : ℝ)) * (E.cp p : ℝ) ^ (-(u * lam)) +
       (Psum - (1 - 1 / (p : ℝ))) +
       α * (Pdiff - (r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ)) * A +
       α * (Psum - 1) * B2 +
       (α ^ 2 / 2) * (Psum - 1) * A ^ 2)
      (α ^ 2 * Pdiff * A * B2)
    have t3 := abs_add_le
      ((probR E r p 1 * (Real.exp (α * (A + B2)) - (1 + α * (A + B2) + (α * (A + B2)) ^ 2 / 2)) +
        probR E r p (-1) * (Real.exp (α * (-A + B2)) - (1 + α * (-A + B2) + (α * (-A + B2)) ^ 2 / 2))) +
       (probR E r p 0 - 1 / (p : ℝ)) * (E.cp p : ℝ) ^ (-(u * lam)) +
       (Psum - (1 - 1 / (p : ℝ))) +
       α * (Pdiff - (r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ)) * A +
       α * (Psum - 1) * B2)
      ((α ^ 2 / 2) * (Psum - 1) * A ^ 2)
    have t4 := abs_add_le
      ((probR E r p 1 * (Real.exp (α * (A + B2)) - (1 + α * (A + B2) + (α * (A + B2)) ^ 2 / 2)) +
        probR E r p (-1) * (Real.exp (α * (-A + B2)) - (1 + α * (-A + B2) + (α * (-A + B2)) ^ 2 / 2))) +
       (probR E r p 0 - 1 / (p : ℝ)) * (E.cp p : ℝ) ^ (-(u * lam)) +
       (Psum - (1 - 1 / (p : ℝ))) +
       α * (Pdiff - (r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ)) * A)
      (α * (Psum - 1) * B2)
    have t5 := abs_add_le
      ((probR E r p 1 * (Real.exp (α * (A + B2)) - (1 + α * (A + B2) + (α * (A + B2)) ^ 2 / 2)) +
        probR E r p (-1) * (Real.exp (α * (-A + B2)) - (1 + α * (-A + B2) + (α * (-A + B2)) ^ 2 / 2))) +
       (probR E r p 0 - 1 / (p : ℝ)) * (E.cp p : ℝ) ^ (-(u * lam)) +
       (Psum - (1 - 1 / (p : ℝ))))
      (α * (Pdiff - (r.1 : ℝ) * E.ap p / Real.sqrt (p : ℝ)) * A)
    have t6 := abs_add_le
      ((probR E r p 1 * (Real.exp (α * (A + B2)) - (1 + α * (A + B2) + (α * (A + B2)) ^ 2 / 2)) +
        probR E r p (-1) * (Real.exp (α * (-A + B2)) - (1 + α * (-A + B2) + (α * (-A + B2)) ^ 2 / 2))) +
       (probR E r p 0 - 1 / (p : ℝ)) * (E.cp p : ℝ) ^ (-(u * lam)))
      (Psum - (1 - 1 / (p : ℝ)))
    have t7 := abs_add_le
      (probR E r p 1 * (Real.exp (α * (A + B2)) - (1 + α * (A + B2) + (α * (A + B2)) ^ 2 / 2)) +
       probR E r p (-1) * (Real.exp (α * (-A + B2)) - (1 + α * (-A + B2) + (α * (-A + B2)) ^ 2 / 2)))
      ((probR E r p 0 - 1 / (p : ℝ)) * (E.cp p : ℝ) ^ (-(u * lam)))
    have hsum_div :
        5 * Real.exp (6 * (K + 1)) / ((p : ℝ) * Real.sqrt (p : ℝ)) +
        40 / ((p : ℝ) * Real.sqrt (p : ℝ)) + 40 / ((p : ℝ) * Real.sqrt (p : ℝ)) +
        200 * (K + 1) / ((p : ℝ) * Real.sqrt (p : ℝ)) + 2 * (K + 1) / ((p : ℝ) * Real.sqrt (p : ℝ)) +
        4 * (K + 1) ^ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) + 2 * (K + 1) ^ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) +
        1 * (K + 1) ^ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) =
        (5 * Real.exp (6 * (K + 1)) + 40 + 40 + 200 * (K + 1) + 2 * (K + 1) +
          4 * (K + 1) ^ 2 + 2 * (K + 1) ^ 2 + 1 * (K + 1) ^ 2) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
    linarith only [t1, t2, t3, t4, t5, t6, t7, herr_tay, herr_0, herr_sum, herr_diff,
      herr_B2, herr_A2, herr_AB, herr_B2sq, hsum_div]
  rw [← hdecomp]
  refine le_trans htri (div_le_div_of_nonneg_right ?_ (by positivity))
  linarith only [h1_le_exp, hK1_le_exp, hK2_le_exp]

/-- Smoothing difference `|muTermSmooth - muTermUnsmooth| ≤ 32 (K + 1)² * log p / (p * log x_j)`. -/
lemma abs_muTermSmooth_sub_unsmooth_le (E : ShortEllipticCurve) (r : Fin 2)
    {x_j K u lam : ℝ} (hxj : 2 ≤ x_j) (hK : 1 ≤ K) (hu0 : 0 ≤ u) (huK : u ≤ K)
    {p : ℕ} (hp : 3 ≤ p) (hap : |E.ap p| ≤ 2) :
    |muTermSmooth E lam x_j u r p - muTermUnsmooth E lam u r p| ≤
      32 * (K + 1) ^ 2 * Real.log (p : ℝ) / ((p : ℝ) * Real.log x_j) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlogxj_pos : 0 < Real.log x_j := Real.log_pos (by linarith)
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := by fin_cases r <;> norm_num
  have hr1 : (r.1 : ℝ) ≤ 1 := by fin_cases r <;> norm_num
  have hα : |u - (r.1 : ℝ)| ≤ K + 1 := by rw [abs_le]; constructor <;> linarith
  have hap2 : (E.ap p) ^ 2 ≤ 4 := by
    have := sq_le_sq.mpr (show |E.ap p| ≤ |(2 : ℝ)| by simpa using hap); linarith
  have hap2_sub : |(E.ap p) ^ 2 - 2| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg (E.ap p)]
  obtain ⟨hw1_nn, hw1_le⟩ := one_sub_wSmooth_le hxj (by omega : 1 ≤ p)
  obtain ⟨hw2_nn, hw2_le⟩ := one_sub_wSmooth_le hxj (by nlinarith : 1 ≤ p ^ 2)
  obtain ⟨hwsq_nn, hwsq_le⟩ := one_sub_wSmooth_sq_le hxj (by omega : 1 ≤ p)
  have hlog_p2 : Real.log ((p ^ 2 : ℕ) : ℝ) = 2 * Real.log (p : ℝ) := by
    push_cast; rw [Real.log_pow]; push_cast; ring
  rw [hlog_p2] at hw2_le
  have hdiff_eq : muTermSmooth E lam x_j u r p - muTermUnsmooth E lam u r p =
      (1 / (p : ℝ)) *
        (-(r.1 : ℝ) * (u - (r.1 : ℝ)) * (E.ap p) ^ 2 * (1 - wSmooth x_j p) -
         ((u - (r.1 : ℝ)) / 2) * ((E.ap p) ^ 2 - 2) * (1 - wSmooth x_j (p ^ 2)) -
         ((u - (r.1 : ℝ)) ^ 2 / 2) * (E.ap p) ^ 2 * (1 - (wSmooth x_j p) ^ 2)) := by
    unfold muTermSmooth muTermUnsmooth
    ring
  rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (p : ℝ))]
  have h1 : |-(r.1 : ℝ) * (u - (r.1 : ℝ)) * (E.ap p) ^ 2 * (1 - wSmooth x_j p)| ≤
      8 * (K + 1) * Real.log (p : ℝ) / Real.log x_j := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hr0,
      abs_of_nonneg (a := (E.ap p) ^ 2) (sq_nonneg _), abs_of_nonneg hw1_nn]
    calc (r.1 : ℝ) * |u - (r.1 : ℝ)| * (E.ap p) ^ 2 * (1 - wSmooth x_j p)
        ≤ 1 * (K + 1) * 4 * (2 * Real.log (p : ℝ) / Real.log x_j) := by
          apply mul_le_mul _ hw1_le hw1_nn (by positivity)
          apply mul_le_mul _ hap2 (sq_nonneg _) (by positivity)
          exact mul_le_mul hr1 hα (abs_nonneg _) (by norm_num)
      _ = 8 * (K + 1) * Real.log (p : ℝ) / Real.log x_j := by ring
  have h2 : |((u - (r.1 : ℝ)) / 2) * ((E.ap p) ^ 2 - 2) * (1 - wSmooth x_j (p ^ 2))| ≤
      4 * (K + 1) * Real.log (p : ℝ) / Real.log x_j := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hw2_nn]
    calc |u - (r.1 : ℝ)| / 2 * |(E.ap p) ^ 2 - 2| * (1 - wSmooth x_j (p ^ 2))
        ≤ (K + 1) / 2 * 2 * (2 * (2 * Real.log (p : ℝ)) / Real.log x_j) := by
          apply mul_le_mul _ hw2_le hw2_nn (by positivity)
          exact mul_le_mul (div_le_div_of_nonneg_right hα (by norm_num)) hap2_sub (abs_nonneg _) (by positivity)
      _ = 4 * (K + 1) * Real.log (p : ℝ) / Real.log x_j := by ring
  have h3 : |((u - (r.1 : ℝ)) ^ 2 / 2) * (E.ap p) ^ 2 * (1 - (wSmooth x_j p) ^ 2)| ≤
      8 * (K + 1) ^ 2 * Real.log (p : ℝ) / Real.log x_j := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow,
      abs_of_nonneg (a := (E.ap p) ^ 2) (sq_nonneg _), abs_of_nonneg hwsq_nn]
    calc |u - (r.1 : ℝ)| ^ 2 / 2 * (E.ap p) ^ 2 * (1 - (wSmooth x_j p) ^ 2)
        ≤ (K + 1) ^ 2 / 2 * 4 * (4 * Real.log (p : ℝ) / Real.log x_j) := by
          apply mul_le_mul _ hwsq_le hwsq_nn (by positivity)
          exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hα 2) (by norm_num))
            hap2 (sq_nonneg _) (by positivity)
      _ = 8 * (K + 1) ^ 2 * Real.log (p : ℝ) / Real.log x_j := by ring
  have htri : |-(r.1 : ℝ) * (u - (r.1 : ℝ)) * (E.ap p) ^ 2 * (1 - wSmooth x_j p) -
      ((u - (r.1 : ℝ)) / 2) * ((E.ap p) ^ 2 - 2) * (1 - wSmooth x_j (p ^ 2)) -
      ((u - (r.1 : ℝ)) ^ 2 / 2) * (E.ap p) ^ 2 * (1 - (wSmooth x_j p) ^ 2)| ≤
      32 * (K + 1) ^ 2 * Real.log (p : ℝ) / Real.log x_j := by
    have t1 := abs_sub
      (-(r.1 : ℝ) * (u - (r.1 : ℝ)) * (E.ap p) ^ 2 * (1 - wSmooth x_j p) -
       ((u - (r.1 : ℝ)) / 2) * ((E.ap p) ^ 2 - 2) * (1 - wSmooth x_j (p ^ 2)))
      (((u - (r.1 : ℝ)) ^ 2 / 2) * (E.ap p) ^ 2 * (1 - (wSmooth x_j p) ^ 2))
    have t2 := abs_sub
      (-(r.1 : ℝ) * (u - (r.1 : ℝ)) * (E.ap p) ^ 2 * (1 - wSmooth x_j p))
      (((u - (r.1 : ℝ)) / 2) * ((E.ap p) ^ 2 - 2) * (1 - wSmooth x_j (p ^ 2)))
    have hK_le : K + 1 ≤ (K + 1) ^ 2 := by nlinarith
    have hcoeff : 8 * (K + 1) + 4 * (K + 1) + 8 * (K + 1) ^ 2 ≤ 32 * (K + 1) ^ 2 := by nlinarith
    have hcomb : 8 * (K + 1) * Real.log (p : ℝ) / Real.log x_j +
        4 * (K + 1) * Real.log (p : ℝ) / Real.log x_j +
        8 * (K + 1) ^ 2 * Real.log (p : ℝ) / Real.log x_j =
        (8 * (K + 1) + 4 * (K + 1) + 8 * (K + 1) ^ 2) * (Real.log (p : ℝ) / Real.log x_j) := by ring
    have hle_rhs : (8 * (K + 1) + 4 * (K + 1) + 8 * (K + 1) ^ 2) * (Real.log (p : ℝ) / Real.log x_j) ≤
        32 * (K + 1) ^ 2 * (Real.log (p : ℝ) / Real.log x_j) :=
      mul_le_mul_of_nonneg_right hcoeff (div_nonneg hlogp_nn hlogxj_pos.le)
    have heq_rhs : 32 * (K + 1) ^ 2 * (Real.log (p : ℝ) / Real.log x_j) =
        32 * (K + 1) ^ 2 * Real.log (p : ℝ) / Real.log x_j := by ring
    linarith
  calc 1 / (p : ℝ) * _ ≤ 1 / (p : ℝ) * (32 * (K + 1) ^ 2 * Real.log (p : ℝ) / Real.log x_j) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = 32 * (K + 1) ^ 2 * Real.log (p : ℝ) / ((p : ℝ) * Real.log x_j) := by ring

end ShaTwistTails.Proofs