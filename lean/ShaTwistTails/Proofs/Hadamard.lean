-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ShaTwistTails.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-!
# The real-ray Hadamard identity in Proposition 3.1

We evaluate the regularized genus-one expansion at two real points, one of
them the center. Subtraction precedes taking real parts, so there is no
reordering of zeros and no separate sum of reciprocal zeros.
-/

@[expose] public section

namespace ShaTwistTails

/-- The expansion together with the cancellation from the functional equation. -/
structure HadamardRayInput (F : ℂ → ℂ) (γ : ℕ → ℝ) : Prop extends HadamardExpansion F γ where
  deriv_center : deriv F (1 / 2) = 0

/-! ## Subtraction at the center -/

open Filter Topology

/-- The sign-`+1` functional equation forces the central derivative to vanish. -/
lemma hadamard_deriv_center_of_symm {F : ℂ → ℂ} (hsymm : ∀ z : ℂ, F (1 - z) = F z) :
    deriv F (1 / 2) = 0 := by
  have h := deriv_comp_const_sub F 1 (1 / 2)
  rw [funext hsymm, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num] at h
  linear_combination h / 2

/-- The regularized series converges by inverse-square summability.
After factoring out `ρ⁻²`, the multiplier tends to `-z`. -/
lemma summable_hadamard_regularized {ρ : ℕ → ℂ} (hρ : ∀ k, ρ k ≠ 0)
    (hsq : Summable (fun k => 1 / ‖ρ k‖ ^ 2)) (z : ℂ) :
    Summable (fun k => 1 / (z - ρ k) + 1 / ρ k) := by
  have hnorm : Summable (fun k => ‖((ρ k)⁻¹) ^ 2‖) := by
    simpa only [norm_pow, norm_inv, inv_pow, one_div] using hsq
  have hi : Tendsto (fun k => (ρ k)⁻¹) cofinite (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_pow, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      hnorm.tendsto_cofinite_zero.sqrt
  have hr : Tendsto (fun k => z / ρ k) cofinite (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hi.const_mul z
  have hm : Tendsto (fun k => z / (z / ρ k - 1)) cofinite (𝓝 (z / (0 - 1))) :=
    tendsto_const_nhds.div (hr.sub_const 1) (by norm_num)
  apply (hnorm.mul_tendsto_const hm).congr_cofinite
  filter_upwards [hr.eventually_ne zero_ne_one] with k hk
  have hn : z - ρ k ≠ 0 := sub_ne_zero.mpr fun he => hk (by rw [he, div_self (hρ k)])
  rw [div_sub_one (hρ k)]
  field_simp [hρ k]
  ring

private lemma hadamardZero_ne_zero (t : ℝ) : hadamardZero t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num [hadamardZero] at this

private lemma re_inv_sub_hadamardZero (s t : ℝ) :
    (1 / ((s : ℂ) - hadamardZero t)).re =
      (s - 1 / 2) / ((s - 1 / 2) ^ 2 + t ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply]
  simp [hadamardZero, sq]

namespace HadamardRayInput

variable {F : ℂ → ℂ} {γ : ℕ → ℝ}

/-- Subtract at the center to cancel both the unknown constant and the counterterms. -/
lemma hasSum_sub_center (h : HadamardRayInput F γ) (s : ℝ) (hs : 1 / 2 < s) :
    HasSum (fun k => 1 / ((s : ℂ) - hadamardZero (γ k)) -
      1 / (((1 / 2 : ℝ) : ℂ) - hadamardZero (γ k))) (logDeriv F (s : ℂ)) := by
  obtain ⟨b, hexp⟩ := h.expansion
  have hsum (x : ℝ) (hx : 1 / 2 ≤ x) :
      HasSum (fun k => 1 / ((x : ℂ) - hadamardZero (γ k)) + 1 / hadamardZero (γ k))
        (logDeriv F (x : ℂ) - b) := by
    rw [hexp x hx, add_sub_cancel_left]
    exact (summable_hadamard_regularized (fun k => hadamardZero_ne_zero (γ k))
      h.inv_sq x).hasSum
  have hcenter : logDeriv F ((1 / 2 : ℝ) : ℂ) = 0 := by
    push_cast
    rw [logDeriv_apply, h.deriv_center, zero_div]
  simpa only [hcenter, sub_sub_sub_cancel_right, sub_zero, add_sub_add_right_eq_sub] using
    (hsum s hs.le).sub (hsum (1 / 2) le_rfl)

/-- The real part of the center term vanishes root by root. -/
lemma real_hasSum (h : HadamardRayInput F γ) (s : ℝ) (hs : 1 / 2 < s) :
    HasSum (fun k => (s - 1 / 2) / ((s - 1 / 2) ^ 2 + (γ k) ^ 2))
      (logDeriv F (s : ℂ)).re := by
  apply (Complex.hasSum_re (h.hasSum_sub_center s hs)).congr_fun
  intro k
  rw [Complex.sub_re, re_inv_sub_hadamardZero, re_inv_sub_hadamardZero, sub_self, zero_div,
    sub_zero]

/-- The inverse squared distances are summable on the whole open ray. -/
lemma summable (h : HadamardRayInput F γ) (s : ℝ) (hs : 1 / 2 < s) :
    Summable (fun k => 1 / ((s - 1 / 2) ^ 2 + (γ k) ^ 2)) := by
  apply ((h.real_hasSum s hs).summable.div_const (s - 1 / 2)).congr
  intro k
  rw [div_right_comm, div_self (sub_pos.mpr hs).ne']

end HadamardRayInput

/-! ## The archimedean term -/

private lemma continuousAt_digamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt Complex.digamma z := by
  have hne := Complex.Gamma_ne_zero_of_re_pos hz
  have ha : AnalyticAt ℂ Complex.Gamma z := by
    have hi : AnalyticAt ℂ Complex.Gamma⁻¹ z := Complex.differentiable_one_div_Gamma.analyticAt z
    simpa only [inv_inv] using hi.inv (inv_ne_zero hne)
  exact ha.deriv.continuousAt.div ha.continuousAt hne

/-- One constant works simultaneously for every conductor and every twist. -/
lemma hadamard_digamma_bound :
    ∃ C_Γ : ℝ, 0 ≤ C_Γ ∧ ∀ s : ℝ, 1 / 2 < s → s ≤ 1 / 2 + 1 / Real.log 2 →
      |(Complex.digamma ((s : ℂ) + 1 / 2)).re| ≤ C_Γ := by
  have hc : ContinuousOn (fun s : ℝ => (Complex.digamma ((s : ℂ) + 1 / 2)).re)
      (Set.Icc (1 / 2) (1 / 2 + 1 / Real.log 2)) := by
    intro s hs
    have hz : 0 < ((s : ℂ) + 1 / 2).re := by
      simp
      linarith [hs.1]
    have hd := (continuousAt_digamma_of_re_pos hz).comp'
      (f := fun t : ℝ => (t : ℂ) + 1 / 2) (x := s)
      (Complex.continuous_ofReal.continuousAt.add_const (1 / 2))
    exact (Complex.continuous_re.continuousAt.comp' hd).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun s hs hs' => ?_⟩
  simpa only [Real.norm_eq_abs] using (hC s ⟨hs.le, hs'⟩).trans (le_max_left C 0)

/-! ## Uniform bound for the uncompleted logarithmic derivative -/

/-- Exact real-ray formula of Section 3, with a free logarithmic conductor scale. -/
lemma HadamardRayInput.ray_identity {F : ℂ → ℂ} {γ : ℕ → ℝ} {logQ : ℝ} {D_L : ℝ → ℝ}
    (h : HadamardRayInput F γ)
    (hlink : ∀ s : ℝ, 1 / 2 < s → (logDeriv F (s : ℂ)).re =
      logQ + (Complex.digamma ((s : ℂ) + 1 / 2)).re - D_L s)
    (s : ℝ) (hs : 1 / 2 < s) :
    D_L s = logQ + (Complex.digamma ((s : ℂ) + 1 / 2)).re -
      ∑' k : ℕ, (s - 1 / 2) / ((s - 1 / 2) ^ 2 + (γ k) ^ 2) := by
  rw [(h.real_hasSum s hs).tsum_eq, hlink s hs, sub_sub_cancel]

/-- Both Hadamard clauses of `EllipticRHExplicitInput.analytic_data`. The constant is
chosen before the completion, ordinates, conductor scale and logarithmic derivative. -/
theorem hadamard_analytic_data :
    ∃ C_Γ : ℝ, 0 ≤ C_Γ ∧
      ∀ {F : ℂ → ℂ} {γ : ℕ → ℝ} {logQ : ℝ} {D_L : ℝ → ℝ}, HadamardRayInput F γ →
        (∀ s : ℝ, 1 / 2 < s → (logDeriv F (s : ℂ)).re =
          logQ + (Complex.digamma ((s : ℂ) + 1 / 2)).re - D_L s) →
        (∀ s : ℝ, 1 / 2 < s →
          Summable (fun k : ℕ => 1 / ((s - 1 / 2) ^ 2 + (γ k) ^ 2))) ∧
        (∀ s : ℝ, 1 / 2 < s → s ≤ 1 / 2 + 1 / Real.log 2 →
          |D_L s - (logQ -
            ∑' k : ℕ, (s - 1 / 2) / ((s - 1 / 2) ^ 2 + (γ k) ^ 2))| ≤ C_Γ) := by
  obtain ⟨C, hC, hbound⟩ := hadamard_digamma_bound
  refine ⟨C, hC, ?_⟩
  intro F γ logQ D_L h hlink
  refine ⟨h.summable, fun s hs hs' => ?_⟩
  rw [h.ray_identity hlink s hs, sub_sub_sub_cancel_right, add_sub_cancel_left]
  exact hbound s hs hs'

end ShaTwistTails
