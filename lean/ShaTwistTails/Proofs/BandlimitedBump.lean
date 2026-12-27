-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Modified from the version 1 formalization. Earlier material retains its Apache-2.0 grant.
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Explicit `C²` bandlimited nonnegative majorant and two-step integration by parts

Constructs an explicit nonnegative function `bumpF : ℝ → ℝ` with:
- `0 ≤ bumpF x` everywhere and `1 ≤ bumpF x` for `|x| ≤ 1`;
- Fourier representation with prefactor `(2π)⁻¹` and frequencies in `[-1,1]`.
  The kernel and its first derivative vanish at both endpoints.
- Two-step integration by parts bound: for any `C²` function `G : ℝ → ℂ` on `[-T, T]` and `C²`
  kernel `h : ℝ → ℂ` vanishing with its first derivative at `±T`,
  `‖∫ τ in (-T)..T, h τ * G τ * exp(i τ x)‖ ≤ C_h * (M₀ + M₁ + M₂) / (1 + x²)`.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory intervalIntegral

namespace ShaTwistTails.Proofs

/-- Two-step integration by parts on `[-T, T]` for `h * G * exp(i τ x)` when `h(±T) = h'(±T) = 0`. -/
theorem ibp_two_step_bound {T : ℝ} (hT : 0 < T)
    (h h' h'' : ℝ → ℂ) (G G' G'' : ℝ → ℂ)
    (hh1 : ∀ τ ∈ Set.uIcc (-T) T, HasDerivAt h (h' τ) τ)
    (hh2 : ∀ τ ∈ Set.uIcc (-T) T, HasDerivAt h' (h'' τ) τ)
    (hh2_cont : ContinuousOn h'' (Set.uIcc (-T) T))
    (hh_bdry0 : h (-T) = 0 ∧ h T = 0)
    (hh_bdry1 : h' (-T) = 0 ∧ h' T = 0)
    (hG1 : ∀ τ ∈ Set.uIcc (-T) T, HasDerivAt G (G' τ) τ)
    (hG2 : ∀ τ ∈ Set.uIcc (-T) T, HasDerivAt G' (G'' τ) τ)
    (hG2_cont : ContinuousOn G'' (Set.uIcc (-T) T))
    {Mh₀ Mh₁ Mh₂ MG₀ MG₁ MG₂ : ℝ}
    (hMh₀ : ∀ τ ∈ Set.uIcc (-T) T, ‖h τ‖ ≤ Mh₀)
    (hMh₁ : ∀ τ ∈ Set.uIcc (-T) T, ‖h' τ‖ ≤ Mh₁)
    (hMh₂ : ∀ τ ∈ Set.uIcc (-T) T, ‖h'' τ‖ ≤ Mh₂)
    (hMG₀ : ∀ τ ∈ Set.uIcc (-T) T, ‖G τ‖ ≤ MG₀)
    (hMG₁ : ∀ τ ∈ Set.uIcc (-T) T, ‖G' τ‖ ≤ MG₁)
    (hMG₂ : ∀ τ ∈ Set.uIcc (-T) T, ‖G'' τ‖ ≤ MG₂)
    (hMh₀_nn : 0 ≤ Mh₀) (hMh₁_nn : 0 ≤ Mh₁) (hMh₂_nn : 0 ≤ Mh₂)
    (hMG₀_nn : 0 ≤ MG₀) (hMG₁_nn : 0 ≤ MG₁) (hMG₂_nn : 0 ≤ MG₂)
    (x : ℝ) :
    ‖∫ τ in (-T)..T, h τ * G τ * Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ))‖ ≤
      (4 * T * max Mh₀ (Mh₂ + 2 * Mh₁ + Mh₀)) * (MG₀ + MG₁ + MG₂) / (1 + x ^ 2) := by
  have hIcc : Set.uIcc (-T) T = Set.Icc (-T) T := Set.uIcc_of_le (by linarith)
  have hMh_max : 0 ≤ max Mh₀ (Mh₂ + 2 * Mh₁ + Mh₀) := le_trans hMh₀_nn (le_max_left _ _)
  have h1x2_pos : 0 < 1 + x ^ 2 := by positivity
  by_cases hx1 : |x| ≤ 1
  · -- Direct bound for |x| ≤ 1
    have hnorm : ‖∫ τ in (-T)..T, h τ * G τ * Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ))‖ ≤
        (Mh₀ * MG₀) * |T - (-T)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro τ hτ
      have hτ' : τ ∈ Set.uIcc (-T) T := by
        rw [Set.uIoc_of_le (by linarith)] at hτ
        rw [hIcc]
        exact ⟨hτ.1.le, hτ.2⟩
      have hexp1 : ‖Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ))‖ = 1 := by
        have hre : (Complex.I * (τ : ℂ) * (x : ℂ)).re = 0 := by simp
        rw [Complex.norm_exp, hre, Real.exp_zero]
      rw [norm_mul, norm_mul, hexp1, mul_one]
      exact mul_le_mul (hMh₀ τ hτ') (hMG₀ τ hτ') (norm_nonneg _) hMh₀_nn
    have hx2 : 1 + x ^ 2 ≤ 2 := by
      have : x ^ 2 ≤ 1 := by
        have := sq_le_sq.mpr (show |x| ≤ |(1 : ℝ)| by simpa using hx1)
        linarith
      linarith
    have habsT : |T - (-T)| = 2 * T := by
      rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    rw [habsT] at hnorm
    rw [le_div_iff₀ h1x2_pos]
    have hM0_le : Mh₀ ≤ max Mh₀ (Mh₂ + 2 * Mh₁ + Mh₀) := le_max_left _ _
    have hG0_le : MG₀ ≤ MG₀ + MG₁ + MG₂ := by linarith
    calc ‖∫ τ in (-T)..T, h τ * G τ * Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ))‖ * (1 + x ^ 2)
        ≤ (Mh₀ * MG₀ * (2 * T)) * 2 :=
          mul_le_mul hnorm hx2 h1x2_pos.le (by positivity)
      _ = 4 * T * Mh₀ * MG₀ := by ring
      _ ≤ 4 * T * max Mh₀ (Mh₂ + 2 * Mh₁ + Mh₀) * (MG₀ + MG₁ + MG₂) := by
          have h1 : 4 * T * Mh₀ ≤ 4 * T * max Mh₀ (Mh₂ + 2 * Mh₁ + Mh₀) := by nlinarith
          have h2 : 0 ≤ 4 * T * max Mh₀ (Mh₂ + 2 * Mh₁ + Mh₀) := by positivity
          nlinarith
  · -- For |x| > 1, apply integration by parts twice
    push_neg at hx1
    have hx0 : x ≠ 0 := by
      intro h0; subst h0; simp at hx1; linarith
    have hix0 : Complex.I * (x : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx0)
    let u : ℝ → ℂ := fun τ => h τ * G τ
    let u' : ℝ → ℂ := fun τ => h' τ * G τ + h τ * G' τ
    let u'' : ℝ → ℂ := fun τ => h'' τ * G τ + 2 * h' τ * G' τ + h τ * G'' τ
    let E : ℝ → ℂ := fun τ => Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ))
    let v : ℝ → ℂ := fun τ => E τ / (Complex.I * (x : ℂ))
    have hu1 : ∀ τ ∈ Set.uIcc (-T) T, HasDerivAt u (u' τ) τ := fun τ hτ =>
      (hh1 τ hτ).mul (hG1 τ hτ)
    have hu2 : ∀ τ ∈ Set.uIcc (-T) T, HasDerivAt u' (u'' τ) τ := by
      intro τ hτ
      have hA := (hh2 τ hτ).mul (hG1 τ hτ)
      have hB := (hh1 τ hτ).mul (hG2 τ hτ)
      convert hA.add hB using 1
      dsimp only [u'']; ring
    have hv1 : ∀ τ ∈ Set.uIcc (-T) T, HasDerivAt v (E τ) τ := by
      intro τ _
      have hlin : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * (x : ℂ)) (Complex.I * (x : ℂ)) τ := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) τ :=
          Complex.ofRealCLM.hasDerivAt
        have h2 := (h1.const_mul Complex.I).mul_const (x : ℂ)
        convert h2 using 1; ring
      have hexp : HasDerivAt E (E τ * (Complex.I * (x : ℂ))) τ := by
        simpa [E, mul_comm] using hlin.cexp
      have hdiv := hexp.div_const (Complex.I * (x : ℂ))
      convert hdiv using 1
      exact (mul_div_cancel_right₀ (E τ) hix0).symm
    have hE_cont : ContinuousOn E (Set.uIcc (-T) T) := by
      refine Continuous.continuousOn ?_
      exact Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    have hh_cont : ContinuousOn h (Set.uIcc (-T) T) :=
      fun τ hτ => (hh1 τ hτ).continuousAt.continuousWithinAt
    have hh'_cont : ContinuousOn h' (Set.uIcc (-T) T) :=
      fun τ hτ => (hh2 τ hτ).continuousAt.continuousWithinAt
    have hG_cont : ContinuousOn G (Set.uIcc (-T) T) :=
      fun τ hτ => (hG1 τ hτ).continuousAt.continuousWithinAt
    have hG'_cont : ContinuousOn G' (Set.uIcc (-T) T) :=
      fun τ hτ => (hG2 τ hτ).continuousAt.continuousWithinAt
    have hu'_cont : ContinuousOn u' (Set.uIcc (-T) T) :=
      (hh'_cont.mul hG_cont).add (hh_cont.mul hG'_cont)
    have hu''_cont : ContinuousOn u'' (Set.uIcc (-T) T) :=
      ((hh2_cont.mul hG_cont).add ((continuousOn_const.mul hh'_cont).mul hG'_cont)).add
        (hh_cont.mul hG2_cont)
    have hv_cont : ContinuousOn v (Set.uIcc (-T) T) := hE_cont.div_const _
    -- First IBP
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu1 hv1
      (hu'_cont.intervalIntegrable) (hE_cont.intervalIntegrable)
    have hu_bdry : u T * v T - u (-T) * v (-T) = 0 := by
      dsimp only [u]; rw [hh_bdry0.1, hh_bdry0.2]; simp
    rw [hu_bdry, zero_sub] at hibp1
    -- Second IBP on ∫ u' * E
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu2 hv1
      (hu''_cont.intervalIntegrable) (hE_cont.intervalIntegrable)
    have hu'_bdry : u' T * v T - u' (-T) * v (-T) = 0 := by
      dsimp only [u']; rw [hh_bdry0.1, hh_bdry0.2, hh_bdry1.1, hh_bdry1.2]; simp
    rw [hu'_bdry, zero_sub] at hibp2
    -- Combine: ∫ u * E = -(1 / (i x)) ∫ u' * E = (1 / (i x)²) ∫ u'' * E
    have hstep1 : ∫ τ in (-T)..T, u' τ * v τ =
        (Complex.I * (x : ℂ))⁻¹ * ∫ τ in (-T)..T, u' τ * E τ := by
      have hfun : (fun τ => u' τ * v τ) = (fun τ => (Complex.I * (x : ℂ))⁻¹ * (u' τ * E τ)) := by
        funext τ; dsimp only [v]; ring
      rw [hfun, intervalIntegral.integral_const_mul]
    have hstep2 : ∫ τ in (-T)..T, u'' τ * v τ =
        (Complex.I * (x : ℂ))⁻¹ * ∫ τ in (-T)..T, u'' τ * E τ := by
      have hfun : (fun τ => u'' τ * v τ) = (fun τ => (Complex.I * (x : ℂ))⁻¹ * (u'' τ * E τ)) := by
        funext τ; dsimp only [v]; ring
      rw [hfun, intervalIntegral.integral_const_mul]
    have hcomb : ∫ τ in (-T)..T, u τ * E τ =
        ((Complex.I * (x : ℂ))⁻¹) ^ 2 * ∫ τ in (-T)..T, u'' τ * E τ := by
      rw [hibp1, hstep1, hibp2, hstep2]
      ring
    have hnorm_u'' : ‖∫ τ in (-T)..T, u'' τ * E τ‖ ≤
        ((Mh₂ + 2 * Mh₁ + Mh₀) * (MG₀ + MG₁ + MG₂)) * (2 * T) := by
      have habsT : |T - (-T)| = 2 * T := by
        rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
      rw [← habsT]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro τ hτ
      have hτ' : τ ∈ Set.uIcc (-T) T := by
        rw [Set.uIoc_of_le (by linarith)] at hτ
        rw [hIcc]
        exact ⟨hτ.1.le, hτ.2⟩
      have hexp1 : ‖E τ‖ = 1 := by
        have hre : (Complex.I * (τ : ℂ) * (x : ℂ)).re = 0 := by simp
        dsimp only [E]
        rw [Complex.norm_exp, hre, Real.exp_zero]
      rw [norm_mul, hexp1, mul_one]
      have h0 := hMh₀ τ hτ'
      have h1 := hMh₁ τ hτ'
      have h2 := hMh₂ τ hτ'
      have g0 := hMG₀ τ hτ'
      have g1 := hMG₁ τ hτ'
      have g2 := hMG₂ τ hτ'
      calc ‖u'' τ‖
          ≤ ‖h'' τ * G τ + 2 * h' τ * G' τ‖ + ‖h τ * G'' τ‖ := norm_add_le _ _
        _ ≤ (‖h'' τ * G τ‖ + ‖2 * h' τ * G' τ‖) + ‖h τ * G'' τ‖ := by
            linarith [norm_add_le (h'' τ * G τ) (2 * h' τ * G' τ)]
        _ = ‖h'' τ‖ * ‖G τ‖ + 2 * ‖h' τ‖ * ‖G' τ‖ + ‖h τ‖ * ‖G'' τ‖ := by
            simp [norm_mul, mul_assoc]
        _ ≤ Mh₂ * MG₀ + 2 * Mh₁ * MG₁ + Mh₀ * MG₂ := by
            have ha := mul_le_mul h2 g0 (norm_nonneg _) hMh₂_nn
            have hb := mul_le_mul h1 g1 (norm_nonneg _) hMh₁_nn
            have hc := mul_le_mul h0 g2 (norm_nonneg _) hMh₀_nn
            linarith
        _ ≤ (Mh₂ + 2 * Mh₁ + Mh₀) * (MG₀ + MG₁ + MG₂) := by nlinarith
    have hnorm_fac : ‖((Complex.I * (x : ℂ))⁻¹) ^ 2‖ = (x ^ 2)⁻¹ := by
      rw [norm_pow, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, inv_pow, sq_abs]
    have hbound_x2 : ‖∫ τ in (-T)..T, u τ * E τ‖ ≤
        ((Mh₂ + 2 * Mh₁ + Mh₀) * (MG₀ + MG₁ + MG₂) * (2 * T)) / x ^ 2 := by
      rw [hcomb, norm_mul, hnorm_fac, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hnorm_u'' (by positivity)
    have hx2_ratio : 1 + x ^ 2 ≤ 2 * x ^ 2 := by
      have : 1 ≤ x ^ 2 := by
        have := sq_le_sq.mpr (show |(1 : ℝ)| ≤ |x| by simpa using hx1.le)
        linarith
      linarith
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
    rw [le_div_iff₀ h1x2_pos]
    have hmax_le : Mh₂ + 2 * Mh₁ + Mh₀ ≤ max Mh₀ (Mh₂ + 2 * Mh₁ + Mh₀) := le_max_right _ _
    calc ‖∫ τ in (-T)..T, h τ * G τ * Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ))‖ * (1 + x ^ 2)
        = ‖∫ τ in (-T)..T, u τ * E τ‖ * (1 + x ^ 2) := rfl
      _ ≤ ((Mh₂ + 2 * Mh₁ + Mh₀) * (MG₀ + MG₁ + MG₂) * (2 * T) / x ^ 2) * (2 * x ^ 2) :=
          mul_le_mul hbound_x2 hx2_ratio h1x2_pos.le (by positivity)
      _ = 4 * T * (Mh₂ + 2 * Mh₁ + Mh₀) * (MG₀ + MG₁ + MG₂) := by
          field_simp [hx2_pos.ne']; ring
      _ ≤ 4 * T * max Mh₀ (Mh₂ + 2 * Mh₁ + Mh₀) * (MG₀ + MG₁ + MG₂) := by
          have h1 : 4 * T * (Mh₂ + 2 * Mh₁ + Mh₀) ≤ 4 * T * max Mh₀ (Mh₂ + 2 * Mh₁ + Mh₀) :=
            mul_le_mul_of_nonneg_left hmax_le (by positivity)
          exact mul_le_mul_of_nonneg_right h1 (by linarith)

/-! ## Concrete `C²` bandlimited nonnegative majorant on `[-1, 1]` -/

/-- Explicit even `C²` kernel on `[-1, 1]` vanishing to order 2 at `±1`:
`k(τ) = (1 - |τ|) cos(π τ) + (1 / π) sin(π |τ|)`. -/
noncomputable def bumpKernel (τ : ℝ) : ℝ :=
  (1 - |τ|) * Real.cos (Real.pi * τ) + Real.sin (Real.pi * |τ|) / Real.pi

/-- First derivative of `bumpKernel`: `-π (1 - |τ|) sin(π τ)`. -/
noncomputable def bumpKernel' (τ : ℝ) : ℝ :=
  -Real.pi * (1 - |τ|) * Real.sin (Real.pi * τ)

/-- Second derivative of `bumpKernel`: `π sin(π |τ|) - π² (1 - |τ|) cos(π τ)`. -/
noncomputable def bumpKernel'' (τ : ℝ) : ℝ :=
  Real.pi * Real.sin (Real.pi * |τ|) - Real.pi ^ 2 * (1 - |τ|) * Real.cos (Real.pi * τ)

lemma bumpKernel_even (τ : ℝ) : bumpKernel (-τ) = bumpKernel τ := by
  simp [bumpKernel, abs_neg, Real.cos_neg]

lemma bumpKernel_zero : bumpKernel 0 = 1 := by
  simp [bumpKernel]

lemma bumpKernel_bdry : bumpKernel (-1) = 0 ∧ bumpKernel 1 = 0 := by
  simp [bumpKernel]

lemma bumpKernel'_bdry : bumpKernel' (-1) = 0 ∧ bumpKernel' 1 = 0 := by
  simp [bumpKernel']

lemma hasDerivAt_bumpKernel (τ : ℝ) : HasDerivAt bumpKernel (bumpKernel' τ) τ := by
  -- Define smooth right/left formulas kPos and kNeg matching bumpKernel on [0, ∞) and (-∞, 0]
  let kPos : ℝ → ℝ := fun t => (1 - t) * Real.cos (Real.pi * t) + Real.sin (Real.pi * t) / Real.pi
  let kNeg : ℝ → ℝ := fun t => (1 + t) * Real.cos (Real.pi * t) - Real.sin (Real.pi * t) / Real.pi
  have hkPos_d : ∀ t : ℝ, HasDerivAt kPos (-Real.pi * (1 - t) * Real.sin (Real.pi * t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
    have hpi : HasDerivAt (fun s : ℝ => Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id' t).const_mul Real.pi
    have h2 : HasDerivAt (fun s : ℝ => Real.cos (Real.pi * s)) (-Real.sin (Real.pi * t) * Real.pi) t :=
      hpi.cos
    have h3 : HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s) / Real.pi)
        (Real.cos (Real.pi * t) * Real.pi / Real.pi) t := hpi.sin.div_const Real.pi
    have h4 := (h1.mul h2).add h3
    convert h4 using 1
    field_simp [Real.pi_ne_zero]; ring
  have hkNeg_d : ∀ t : ℝ, HasDerivAt kNeg (-Real.pi * (1 + t) * Real.sin (Real.pi * t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
    have hpi : HasDerivAt (fun s : ℝ => Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id' t).const_mul Real.pi
    have h2 : HasDerivAt (fun s : ℝ => Real.cos (Real.pi * s)) (-Real.sin (Real.pi * t) * Real.pi) t :=
      hpi.cos
    have h3 : HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s) / Real.pi)
        (Real.cos (Real.pi * t) * Real.pi / Real.pi) t := hpi.sin.div_const Real.pi
    have h4 := (h1.mul h2).sub h3
    convert h4 using 1
    field_simp [Real.pi_ne_zero]; ring
  have heq_pos : ∀ t : ℝ, 0 ≤ t → bumpKernel t = kPos t := fun t ht => by
    simp [bumpKernel, kPos, abs_of_nonneg ht]
  have heq_neg : ∀ t : ℝ, t ≤ 0 → bumpKernel t = kNeg t := fun t ht => by
    simp [bumpKernel, kNeg, abs_of_nonpos ht, Real.sin_neg]; ring
  rcases lt_trichotomy τ 0 with hlt | rfl | hgt
  · have hmem : Set.Iio (0 : ℝ) ∈ nhds τ := isOpen_Iio.mem_nhds hlt
    have hev : bumpKernel =ᶠ[nhds τ] kNeg :=
      Filter.eventually_of_mem hmem fun t ht => heq_neg t (le_of_lt ht)
    have hd := (hkNeg_d τ).congr_of_eventuallyEq hev
    simpa [bumpKernel', abs_of_neg hlt] using hd
  · -- At τ = 0, both left and right derivatives equal 0
    have hdR : HasDerivWithinAt bumpKernel 0 (Set.Ici 0) 0 := by
      have h0 : HasDerivWithinAt kPos 0 (Set.Ici 0) 0 := by
        simpa using (hkPos_d 0).hasDerivWithinAt
      exact h0.congr (fun t ht => heq_pos t ht) (heq_pos 0 le_rfl)
    have hdL : HasDerivWithinAt bumpKernel 0 (Set.Iic 0) 0 := by
      have h0 : HasDerivWithinAt kNeg 0 (Set.Iic 0) 0 := by
        simpa using (hkNeg_d 0).hasDerivWithinAt
      exact h0.congr (fun t ht => heq_neg t ht) (heq_neg 0 le_rfl)
    have hd : HasDerivAt bumpKernel 0 0 := by
      have hu := hdL.union hdR
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
      exact hu
    simpa [bumpKernel'] using hd
  · have hmem : Set.Ioi (0 : ℝ) ∈ nhds τ := isOpen_Ioi.mem_nhds hgt
    have hev : bumpKernel =ᶠ[nhds τ] kPos :=
      Filter.eventually_of_mem hmem fun t ht => heq_pos t (le_of_lt ht)
    have hd := (hkPos_d τ).congr_of_eventuallyEq hev
    simpa [bumpKernel', abs_of_pos hgt] using hd

lemma hasDerivAt_bumpKernel' (τ : ℝ) : HasDerivAt bumpKernel' (bumpKernel'' τ) τ := by
  let gPos : ℝ → ℝ := fun t => -Real.pi * (1 - t) * Real.sin (Real.pi * t)
  let gNeg : ℝ → ℝ := fun t => -Real.pi * (1 + t) * Real.sin (Real.pi * t)
  have hgPos_d : ∀ t : ℝ, HasDerivAt gPos
      (Real.pi * Real.sin (Real.pi * t) - Real.pi ^ 2 * (1 - t) * Real.cos (Real.pi * t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => -Real.pi * (1 - s)) Real.pi t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
      convert ha.const_mul (-Real.pi) using 1; ring
    have hpi : HasDerivAt (fun s : ℝ => Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id' t).const_mul Real.pi
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s)) (Real.cos (Real.pi * t) * Real.pi) t :=
      hpi.sin
    convert h1.mul h2 using 1; ring
  have hgNeg_d : ∀ t : ℝ, HasDerivAt gNeg
      (-Real.pi * Real.sin (Real.pi * t) - Real.pi ^ 2 * (1 + t) * Real.cos (Real.pi * t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => -Real.pi * (1 + s)) (-Real.pi) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
      convert ha.const_mul (-Real.pi) using 1; ring
    have hpi : HasDerivAt (fun s : ℝ => Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id' t).const_mul Real.pi
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (Real.pi * s)) (Real.cos (Real.pi * t) * Real.pi) t :=
      hpi.sin
    convert h1.mul h2 using 1; ring
  have heq_pos : ∀ t : ℝ, 0 ≤ t → bumpKernel' t = gPos t := fun t ht => by
    simp [bumpKernel', gPos, abs_of_nonneg ht]
  have heq_neg : ∀ t : ℝ, t ≤ 0 → bumpKernel' t = gNeg t := fun t ht => by
    simp [bumpKernel', gNeg, abs_of_nonpos ht]
  rcases lt_trichotomy τ 0 with hlt | rfl | hgt
  · have hmem : Set.Iio (0 : ℝ) ∈ nhds τ := isOpen_Iio.mem_nhds hlt
    have hev : bumpKernel' =ᶠ[nhds τ] gNeg :=
      Filter.eventually_of_mem hmem fun t ht => heq_neg t (le_of_lt ht)
    have hd := (hgNeg_d τ).congr_of_eventuallyEq hev
    convert hd using 1
    simp [bumpKernel'', abs_of_neg hlt, Real.sin_neg]
  · have hdR : HasDerivWithinAt bumpKernel' (-(Real.pi ^ 2)) (Set.Ici 0) 0 := by
      have h0 : HasDerivWithinAt gPos (-(Real.pi ^ 2)) (Set.Ici 0) 0 := by
        simpa using (hgPos_d 0).hasDerivWithinAt
      exact h0.congr (fun t ht => heq_pos t ht) (heq_pos 0 le_rfl)
    have hdL : HasDerivWithinAt bumpKernel' (-(Real.pi ^ 2)) (Set.Iic 0) 0 := by
      have h0 : HasDerivWithinAt gNeg (-(Real.pi ^ 2)) (Set.Iic 0) 0 := by
        simpa using (hgNeg_d 0).hasDerivWithinAt
      exact h0.congr (fun t ht => heq_neg t ht) (heq_neg 0 le_rfl)
    have hd : HasDerivAt bumpKernel' (-(Real.pi ^ 2)) 0 := by
      have hu := hdL.union hdR
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
      exact hu
    simpa [bumpKernel''] using hd
  · have hmem : Set.Ioi (0 : ℝ) ∈ nhds τ := isOpen_Ioi.mem_nhds hgt
    have hev : bumpKernel' =ᶠ[nhds τ] gPos :=
      Filter.eventually_of_mem hmem fun t ht => heq_pos t (le_of_lt ht)
    have hd := (hgPos_d τ).congr_of_eventuallyEq hev
    simpa [bumpKernel'', abs_of_pos hgt] using hd

lemma continuous_bumpKernel'' : Continuous bumpKernel'' := by
  unfold bumpKernel''
  fun_prop

/-- Explicit bandlimited nonnegative majorant `bumpF x = 8 ∫_0^1 bumpKernel τ * cos(τ x) dτ`. -/
noncomputable def bumpF (x : ℝ) : ℝ :=
  8 * ∫ τ in (0 : ℝ)..1, bumpKernel τ * Real.cos (τ * x)

/-- Frequency kernel for the integral over `[-1, 1]`. `bumpHat τ = 8 π · bumpKernel τ`. -/
noncomputable def bumpHat (τ : ℝ) : ℂ :=
  ((8 * Real.pi * bumpKernel τ : ℝ) : ℂ)

/-- Exact Fourier inversion identity `(bumpF x : ℂ) = (2π)⁻¹ ∫_{-1}^1 bumpHat τ * exp(i τ x) dτ`. -/
theorem bumpF_fourier (x : ℝ) :
    (bumpF x : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ τ in (-1 : ℝ)..1, bumpHat τ * Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ)) := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcont_k : Continuous bumpKernel :=
    (hasDerivAt_bumpKernel · |>.continuousAt) |> continuous_iff_continuousAt.mpr
  have hcont_re : Continuous (fun τ : ℝ => bumpKernel τ * Real.cos (τ * x)) :=
    hcont_k.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  have hcont_im : Continuous (fun τ : ℝ => bumpKernel τ * Real.sin (τ * x)) :=
    hcont_k.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const))
  -- Split exp(i τ x) = cos(τ x) + i sin(τ x)
  have hsplit_exp : ∀ τ : ℝ,
      bumpHat τ * Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ)) =
        (8 * Real.pi : ℂ) *
          (((bumpKernel τ * Real.cos (τ * x) : ℝ) : ℂ) +
            Complex.I * ((bumpKernel τ * Real.sin (τ * x) : ℝ) : ℂ)) := by
    intro τ
    have hmul : Complex.I * (τ : ℂ) * (x : ℂ) = ((τ * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_mul_I]
    simp only [bumpHat, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
      Complex.ofReal_sin]
    ring
  simp_rw [hsplit_exp]
  have hc_re : Continuous fun τ : ℝ => ((bumpKernel τ * Real.cos (τ * x) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp hcont_re
  have hc_im : Continuous fun τ : ℝ => Complex.I * ((bumpKernel τ * Real.sin (τ * x) : ℝ) : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp hcont_im)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hc_re.intervalIntegrable (-1) 1) (hc_im.intervalIntegrable (-1) 1),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  -- Odd imaginary integral vanishes on [-1, 1]
  have him_zero : ∫ τ in (-1 : ℝ)..1, bumpKernel τ * Real.sin (τ * x) = 0 := by
    have hneg := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun τ => bumpKernel τ * Real.sin (τ * x))
    have hodd : (fun τ : ℝ => bumpKernel (-τ) * Real.sin (-τ * x)) =
        fun τ => -(bumpKernel τ * Real.sin (τ * x)) := by
      funext τ; rw [bumpKernel_even, neg_mul, Real.sin_neg]; ring
    rw [hodd, intervalIntegral.integral_neg] at hneg
    norm_num at hneg
    linarith
  -- Even real integral doubles [0, 1]
  have hre_even : ∫ τ in (-1 : ℝ)..1, bumpKernel τ * Real.cos (τ * x) =
      2 * ∫ τ in (0 : ℝ)..1, bumpKernel τ * Real.cos (τ * x) := by
    have hi1 : IntervalIntegrable (fun τ => bumpKernel τ * Real.cos (τ * x)) MeasureTheory.volume (-1) 0 :=
      hcont_re.intervalIntegrable (-1) 0
    have hi2 : IntervalIntegrable (fun τ => bumpKernel τ * Real.cos (τ * x)) MeasureTheory.volume 0 1 :=
      hcont_re.intervalIntegrable 0 1
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hneg := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 0)
      (fun τ => bumpKernel τ * Real.cos (τ * x))
    have hev : (fun τ : ℝ => bumpKernel (-τ) * Real.cos (-τ * x)) =
        fun τ => bumpKernel τ * Real.cos (τ * x) := by
      funext τ; rw [bumpKernel_even, neg_mul, Real.cos_neg]
    rw [hev] at hneg
    norm_num at hneg
    linarith
  rw [him_zero, hre_even]
  simp only [bumpF, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero,
    add_zero]
  have hmul_eq : (2 * (Real.pi : ℂ))⁻¹ * (8 * (Real.pi : ℂ) * (2 * ((∫ τ in (0 : ℝ)..1, bumpKernel τ * Real.cos (τ * x) : ℝ) : ℂ))) =
      8 * ((∫ τ in (0 : ℝ)..1, bumpKernel τ * Real.cos (τ * x) : ℝ) : ℂ) := by
    set I : ℂ := ((∫ τ in (0 : ℝ)..1, bumpKernel τ * Real.cos (τ * x) : ℝ) : ℂ)
    field_simp [hpi_ne]
  exact hmul_eq.symm

/-- Exact closed-form identity `(π² - x²)² * bumpF x = 16 π² (1 + cos x)` for every `x : ℝ`. -/
theorem bumpF_identity (x : ℝ) :
    (Real.pi ^ 2 - x ^ 2) ^ 2 * bumpF x = 16 * Real.pi ^ 2 * (1 + Real.cos x) := by
  -- Step 1: 2-step IBP on ∫_0^1 k''(τ) cos(τ x) dτ = -x² ∫_0^1 k(τ) cos(τ x) dτ
  have hcont_k : Continuous bumpKernel :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_bumpKernel t).continuousAt
  have hcont_k' : Continuous bumpKernel' :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_bumpKernel' t).continuousAt
  have hcos_d : ∀ t : ℝ, HasDerivAt (fun τ => Real.cos (τ * x)) (-Real.sin (t * x) * x) t := fun t => by
    have hlin : HasDerivAt (fun τ : ℝ => τ * x) x t := by simpa using (hasDerivAt_id' t).mul_const x
    exact hlin.cos
  have hsin_d : ∀ t : ℝ, HasDerivAt (fun τ => Real.sin (τ * x)) (Real.cos (t * x) * x) t := fun t => by
    have hlin : HasDerivAt (fun τ : ℝ => τ * x) x t := by simpa using (hasDerivAt_id' t).mul_const x
    exact hlin.sin
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 1)
    (fun t _ => hasDerivAt_bumpKernel' t) (fun t _ => hcos_d t)
    (continuous_bumpKernel''.intervalIntegrable 0 1)
    (((Real.continuous_sin.comp (continuous_id.mul continuous_const)).neg.mul continuous_const).intervalIntegrable 0 1)
  have hb1 : bumpKernel' 1 * Real.cos (1 * x) - bumpKernel' 0 * Real.cos (0 * x) = 0 := by
    simp [bumpKernel']
  rw [hb1, zero_sub] at hibp1
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 1)
    (fun t _ => hasDerivAt_bumpKernel t) (fun t _ => hsin_d t)
    (hcont_k'.intervalIntegrable 0 1)
    (((Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul continuous_const).intervalIntegrable 0 1)
  have hb2 : bumpKernel 1 * Real.sin (1 * x) - bumpKernel 0 * Real.sin (0 * x) = 0 := by
    simp [bumpKernel]
  rw [hb2, zero_sub] at hibp2
  -- From hibp1 and hibp2: ∫_0^1 k''(τ) cos(τ x) dτ = -x² ∫_0^1 k(τ) cos(τ x) dτ
  have hk''_int : ∫ τ in (0 : ℝ)..1, bumpKernel'' τ * Real.cos (τ * x) =
      -(x ^ 2) * ∫ τ in (0 : ℝ)..1, bumpKernel τ * Real.cos (τ * x) := by
    have h1 : ∫ τ in (0 : ℝ)..1, bumpKernel' τ * (-Real.sin (τ * x) * x) =
        (-x) * ∫ τ in (0 : ℝ)..1, bumpKernel' τ * Real.sin (τ * x) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext τ; ring
    have h2 : ∫ τ in (0 : ℝ)..1, bumpKernel τ * (Real.cos (τ * x) * x) =
        x * ∫ τ in (0 : ℝ)..1, bumpKernel τ * Real.cos (τ * x) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext τ; ring
    rw [h1] at hibp1
    rw [h2] at hibp2
    linear_combination hibp1 + x * hibp2
  -- Step 2: ODE k''(τ) + π² k(τ) = 2 π sin(π τ) on [0, 1]
  have hode : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
      bumpKernel'' τ + Real.pi ^ 2 * bumpKernel τ = 2 * Real.pi * Real.sin (Real.pi * τ) := by
    intro τ hτ
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hτ
    have hτ0 : 0 ≤ τ := hτ.1
    simp only [bumpKernel'', bumpKernel, abs_of_nonneg hτ0]
    field_simp [Real.pi_ne_zero]; ring
  have hstep1 : (Real.pi ^ 2 - x ^ 2) * ∫ τ in (0 : ℝ)..1, bumpKernel τ * Real.cos (τ * x) =
      2 * Real.pi * ∫ τ in (0 : ℝ)..1, Real.sin (Real.pi * τ) * Real.cos (τ * x) := by
    have hcongr : ∫ τ in (0 : ℝ)..1, (bumpKernel'' τ + Real.pi ^ 2 * bumpKernel τ) * Real.cos (τ * x) =
        ∫ τ in (0 : ℝ)..1, (2 * Real.pi * Real.sin (Real.pi * τ)) * Real.cos (τ * x) := by
      apply intervalIntegral.integral_congr
      intro τ hτ; dsimp only; rw [hode τ hτ]
    have hLHS : ∫ τ in (0 : ℝ)..1, (bumpKernel'' τ + Real.pi ^ 2 * bumpKernel τ) * Real.cos (τ * x) =
        (∫ τ in (0 : ℝ)..1, bumpKernel'' τ * Real.cos (τ * x)) +
        Real.pi ^ 2 * ∫ τ in (0 : ℝ)..1, bumpKernel τ * Real.cos (τ * x) := by
      have hfun : (fun τ => (bumpKernel'' τ + Real.pi ^ 2 * bumpKernel τ) * Real.cos (τ * x)) =
          fun τ => bumpKernel'' τ * Real.cos (τ * x) +
            Real.pi ^ 2 * (bumpKernel τ * Real.cos (τ * x)) := by funext τ; ring
      have hc1 : Continuous fun τ : ℝ => bumpKernel'' τ * Real.cos (τ * x) :=
        continuous_bumpKernel''.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))
      have hc2 : Continuous fun τ : ℝ => Real.pi ^ 2 * (bumpKernel τ * Real.cos (τ * x)) :=
        continuous_const.mul (hcont_k.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const)))
      rw [hfun, intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul]
    have hRHS : ∫ τ in (0 : ℝ)..1, (2 * Real.pi * Real.sin (Real.pi * τ)) * Real.cos (τ * x) =
        2 * Real.pi * ∫ τ in (0 : ℝ)..1, Real.sin (Real.pi * τ) * Real.cos (τ * x) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext τ; ring
    rw [hLHS, hk''_int, hRHS] at hcongr
    linarith
  -- Step 3: 2-step IBP on ∫_0^1 sin(π τ) cos(τ x) dτ:
  -- (π² - x²) ∫_0^1 sin(π τ) cos(τ x) dτ = π (1 + cos x)
  have hstep2 : (Real.pi ^ 2 - x ^ 2) * ∫ τ in (0 : ℝ)..1, Real.sin (Real.pi * τ) * Real.cos (τ * x) =
      Real.pi * (1 + Real.cos x) := by
    have hs1 : ∀ t : ℝ, HasDerivAt (fun τ => Real.sin (Real.pi * τ)) (Real.pi * Real.cos (Real.pi * t)) t := by
      intro t
      have hlin : HasDerivAt (fun τ : ℝ => Real.pi * τ) Real.pi t := by
        simpa using (hasDerivAt_id' t).const_mul Real.pi
      convert hlin.sin using 1; ring
    have hc1 : ∀ t : ℝ, HasDerivAt (fun τ => Real.pi * Real.cos (Real.pi * τ))
        (-(Real.pi ^ 2) * Real.sin (Real.pi * t)) t := by
      intro t
      have hlin : HasDerivAt (fun τ : ℝ => Real.pi * τ) Real.pi t := by
        simpa using (hasDerivAt_id' t).const_mul Real.pi
      convert hlin.cos.const_mul Real.pi using 1; ring
    have hibpA := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 1)
      (fun t _ => hc1 t) (fun t _ => hcos_d t)
      (((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1)
      (((Real.continuous_sin.comp (continuous_id.mul continuous_const)).neg.mul continuous_const).intervalIntegrable 0 1)
    have hibpB := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 1)
      (fun t _ => hs1 t) (fun t _ => hsin_d t)
      ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1)
      (((Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul continuous_const).intervalIntegrable 0 1)
    have hbA : Real.pi * Real.cos (Real.pi * 1) * Real.cos (1 * x) -
        Real.pi * Real.cos (Real.pi * 0) * Real.cos (0 * x) = -Real.pi * (1 + Real.cos x) := by
      simp [Real.cos_pi]; ring
    have hbB : Real.sin (Real.pi * 1) * Real.sin (1 * x) -
        Real.sin (Real.pi * 0) * Real.sin (0 * x) = 0 := by
      simp [Real.sin_pi]
    rw [hbA] at hibpA
    rw [hbB, zero_sub] at hibpB
    have hA1 : ∫ τ in (0 : ℝ)..1, Real.pi * Real.cos (Real.pi * τ) * (-Real.sin (τ * x) * x) =
        (-x) * ∫ τ in (0 : ℝ)..1, Real.pi * Real.cos (Real.pi * τ) * Real.sin (τ * x) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext τ; ring
    have hA2 : ∫ τ in (0 : ℝ)..1, -(Real.pi ^ 2) * Real.sin (Real.pi * τ) * Real.cos (τ * x) =
        -(Real.pi ^ 2) * ∫ τ in (0 : ℝ)..1, Real.sin (Real.pi * τ) * Real.cos (τ * x) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext τ; ring
    have hB1 : ∫ τ in (0 : ℝ)..1, Real.sin (Real.pi * τ) * (Real.cos (τ * x) * x) =
        x * ∫ τ in (0 : ℝ)..1, Real.sin (Real.pi * τ) * Real.cos (τ * x) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext τ; ring
    rw [hA1, hA2] at hibpA
    rw [hB1] at hibpB
    linear_combination -hibpA - x * hibpB
  -- Combine Step 1 and Step 3!
  unfold bumpF
  calc (Real.pi ^ 2 - x ^ 2) ^ 2 * (8 * ∫ τ in (0 : ℝ)..1, bumpKernel τ * Real.cos (τ * x))
      = 8 * (Real.pi ^ 2 - x ^ 2) * ((Real.pi ^ 2 - x ^ 2) *
          ∫ τ in (0 : ℝ)..1, bumpKernel τ * Real.cos (τ * x)) := by ring
    _ = 8 * (Real.pi ^ 2 - x ^ 2) * (2 * Real.pi *
          ∫ τ in (0 : ℝ)..1, Real.sin (Real.pi * τ) * Real.cos (τ * x)) := by rw [hstep1]
    _ = 16 * Real.pi * ((Real.pi ^ 2 - x ^ 2) *
          ∫ τ in (0 : ℝ)..1, Real.sin (Real.pi * τ) * Real.cos (τ * x)) := by ring
    _ = 16 * Real.pi * (Real.pi * (1 + Real.cos x)) := by rw [hstep2]
    _ = 16 * Real.pi ^ 2 * (1 + Real.cos x) := by ring

/-- `bumpF x ≥ 0` everywhere on `ℝ`. -/
theorem bumpF_nonneg (x : ℝ) : 0 ≤ bumpF x := by
  by_cases hpi : x ^ 2 = Real.pi ^ 2
  · -- At x = ±π, cos(τ x) = cos(π τ), and ∫_0^1 (1 - τ) cos²(π τ) + (1/π) sin(π τ) cos(π τ) ≥ 0
    have hcos_eq : ∀ τ : ℝ, Real.cos (τ * x) = Real.cos (Real.pi * τ) := by
      intro τ
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hpi with rfl | rfl
      · rw [mul_comm]
      · rw [mul_neg, Real.cos_neg, mul_comm]
    unfold bumpF
    have h1 : ∫ τ in (0 : ℝ)..1, bumpKernel τ * Real.cos (τ * x) =
        (∫ τ in (0 : ℝ)..1, (1 - τ) * Real.cos (Real.pi * τ) ^ 2) +
        (1 / Real.pi) * ∫ τ in (0 : ℝ)..1, Real.sin (Real.pi * τ) * Real.cos (Real.pi * τ) := by
      have hcongr : ∫ τ in (0 : ℝ)..1, bumpKernel τ * Real.cos (τ * x) =
          ∫ τ in (0 : ℝ)..1, ((1 - τ) * Real.cos (Real.pi * τ) ^ 2 +
            (1 / Real.pi) * (Real.sin (Real.pi * τ) * Real.cos (Real.pi * τ))) := by
        apply intervalIntegral.integral_congr
        intro τ hτ
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hτ
        dsimp only
        rw [hcos_eq τ, bumpKernel, abs_of_nonneg hτ.1]; ring
      rw [hcongr, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun τ : ℝ => (1 - τ) * Real.cos (Real.pi * τ) ^ 2).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun τ : ℝ => (1 / Real.pi) * (Real.sin (Real.pi * τ) * Real.cos (Real.pi * τ))).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul]
    have hsc_zero : ∫ τ in (0 : ℝ)..1, Real.sin (Real.pi * τ) * Real.cos (Real.pi * τ) = 0 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ : ℝ => Real.sin (Real.pi * τ) ^ 2 / (2 * Real.pi))
        (f' := fun τ : ℝ => Real.sin (Real.pi * τ) * Real.cos (Real.pi * τ))
        (a := (0 : ℝ)) (b := 1)
        (fun t _ => by
          have hlin : HasDerivAt (fun τ : ℝ => Real.pi * τ) Real.pi t := by
            simpa using (hasDerivAt_id' t).const_mul Real.pi
          have hsin : HasDerivAt (fun τ : ℝ => Real.sin (Real.pi * τ)) (Real.cos (Real.pi * t) * Real.pi) t :=
            hlin.sin
          have hsin_sq : HasDerivAt (fun τ : ℝ => Real.sin (Real.pi * τ) ^ 2)
              (Real.cos (Real.pi * t) * Real.pi * Real.sin (Real.pi * t) +
                Real.sin (Real.pi * t) * (Real.cos (Real.pi * t) * Real.pi)) t := by
            simpa [sq] using HasDerivAt.fun_mul hsin hsin
          have h := hsin_sq.div_const (2 * Real.pi)
          convert h using 1; field_simp [Real.pi_ne_zero]; ring)
        ((by fun_prop : Continuous fun τ : ℝ => Real.sin (Real.pi * τ) * Real.cos (Real.pi * τ)).intervalIntegrable 0 1)
      rw [hftc]; simp [Real.sin_pi]
    have hpos_int : 0 ≤ ∫ τ in (0 : ℝ)..1, (1 - τ) * Real.cos (Real.pi * τ) ^ 2 := by
      apply intervalIntegral.integral_nonneg (by norm_num)
      intro τ hτ
      exact mul_nonneg (by linarith [hτ.2]) (sq_nonneg _)
    rw [h1, hsc_zero, mul_zero, add_zero]
    linarith
  · have hpos : 0 < (Real.pi ^ 2 - x ^ 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hpi))
    have h1 : 0 ≤ (Real.pi ^ 2 - x ^ 2) ^ 2 * bumpF x := by
      rw [bumpF_identity x]
      have hcos : -1 ≤ Real.cos x := Real.neg_one_le_cos x
      have : 0 ≤ 1 + Real.cos x := by linarith
      positivity
    exact nonneg_of_mul_nonneg_right h1 hpos

/-- `bumpF x ≥ 1` for all `|x| ≤ 1`. -/
theorem one_le_bumpF_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : 1 ≤ bumpF x := by
  have hx_sq : x ^ 2 ≤ 1 := by
    have := sq_le_sq.mpr (show |x| ≤ |(1 : ℝ)| by simpa using hx)
    linarith
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  have hdiff_pos : 0 < Real.pi ^ 2 - x ^ 2 := by nlinarith
  have hdiff_le : Real.pi ^ 2 - x ^ 2 ≤ Real.pi ^ 2 := by nlinarith [sq_nonneg x]
  have hcos_nn : 0 ≤ Real.cos x := by
    apply Real.cos_nonneg_of_mem_Icc
    have habs := abs_le.mp hx
    constructor <;> linarith [Real.pi_gt_three]
  have hid := bumpF_identity x
  have hnum : (Real.pi ^ 2 - x ^ 2) ^ 2 ≤ 16 * Real.pi ^ 2 * (1 + Real.cos x) := by
    have h1 : (Real.pi ^ 2 - x ^ 2) ^ 2 ≤ (Real.pi ^ 2) ^ 2 :=
      pow_le_pow_left₀ hdiff_pos.le hdiff_le 2
    have hpi2_le16 : Real.pi ^ 2 ≤ 16 := by nlinarith
    have h2 : (Real.pi ^ 2) ^ 2 ≤ 16 * Real.pi ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hpi2_le16 (sq_nonneg Real.pi)
    have h3 : 16 * Real.pi ^ 2 ≤ 16 * Real.pi ^ 2 * (1 + Real.cos x) := by nlinarith
    linarith
  nlinarith [sq_pos_of_pos hdiff_pos]

/-- Integrable quadratic decay bound `bumpF x ≤ 5000 / (1 + x²)` for all `x : ℝ`. -/
theorem bumpF_le_inv_one_add_sq (x : ℝ) :
    bumpF x ≤ 5000 / (1 + x ^ 2) := by
  have h1x2 : 0 < 1 + x ^ 2 := by positivity
  by_cases hx : |x| ≤ 2
  · -- Direct bound: bumpF x = 8 ∫_0^1 bumpKernel τ * cos(τ x) dτ ≤ 16, and 1 + x² ≤ 5
    have hx2 : 1 + x ^ 2 ≤ 5 := by
      have := sq_le_sq.mpr (show |x| ≤ |(2 : ℝ)| by simpa using hx)
      linarith
    have hk_le : ∀ τ ∈ Set.uIoc (0 : ℝ) 1, ‖bumpKernel τ * Real.cos (τ * x)‖ ≤ 2 := by
      intro τ hτ
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hτ
      rw [Real.norm_eq_abs, abs_mul]
      have hk : |bumpKernel τ| ≤ 2 := by
        unfold bumpKernel
        rw [abs_of_nonneg hτ.1.le]
        calc |(1 - τ) * Real.cos (Real.pi * τ) + Real.sin (Real.pi * τ) / Real.pi|
            ≤ |(1 - τ) * Real.cos (Real.pi * τ)| + |Real.sin (Real.pi * τ) / Real.pi| := abs_add_le _ _
          _ = |1 - τ| * |Real.cos (Real.pi * τ)| + |Real.sin (Real.pi * τ)| / Real.pi := by
              rw [abs_mul, abs_div, abs_of_pos Real.pi_pos]
          _ ≤ 1 * 1 + 1 / 3 := by
              have h1 : |1 - τ| ≤ 1 := by rw [abs_of_nonneg (by linarith [hτ.2])]; linarith [hτ.1]
              have h2 : |Real.cos (Real.pi * τ)| ≤ 1 := Real.abs_cos_le_one _
              have h3 : |Real.sin (Real.pi * τ)| / Real.pi ≤ 1 / 3 :=
                div_le_div₀ (by norm_num) (Real.abs_sin_le_one _) (by norm_num) Real.pi_gt_three.le
              have hmul : |1 - τ| * |Real.cos (Real.pi * τ)| ≤ 1 * 1 :=
                mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
              linarith
          _ ≤ 2 := by norm_num
      calc |bumpKernel τ| * |Real.cos (τ * x)| ≤ 2 * 1 :=
            mul_le_mul hk (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
        _ = 2 := mul_one _
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hk_le
    rw [Real.norm_eq_abs] at hint
    have hbf_le : bumpF x ≤ 16 := by
      unfold bumpF
      have h1 : |∫ τ in (0 : ℝ)..1, bumpKernel τ * Real.cos (τ * x)| ≤ 2 := by
        simpa using hint
      linarith [(abs_le.mp h1).2]
    rw [le_div_iff₀ h1x2]
    nlinarith [bumpF_nonneg x]
  · -- For |x| > 2: if |x| ≤ 4, same bound ≤ 16 ≤ 5000 / 17; if |x| > 4, use bumpF_identity!
    push Not at hx
    by_cases hx4 : |x| ≤ 4
    · have hx2 : 1 + x ^ 2 ≤ 17 := by
        have := sq_le_sq.mpr (show |x| ≤ |(4 : ℝ)| by simpa using hx4)
        linarith
      have hk_le : ∀ τ ∈ Set.uIoc (0 : ℝ) 1, ‖bumpKernel τ * Real.cos (τ * x)‖ ≤ 2 := by
        intro τ hτ
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hτ
        rw [Real.norm_eq_abs, abs_mul]
        have hk : |bumpKernel τ| ≤ 2 := by
          unfold bumpKernel
          rw [abs_of_nonneg hτ.1.le]
          calc |(1 - τ) * Real.cos (Real.pi * τ) + Real.sin (Real.pi * τ) / Real.pi|
              ≤ |(1 - τ) * Real.cos (Real.pi * τ)| + |Real.sin (Real.pi * τ) / Real.pi| := abs_add_le _ _
            _ = |1 - τ| * |Real.cos (Real.pi * τ)| + |Real.sin (Real.pi * τ)| / Real.pi := by
                rw [abs_mul, abs_div, abs_of_pos Real.pi_pos]
            _ ≤ 1 * 1 + 1 / 3 := by
                have h1 : |1 - τ| ≤ 1 := by rw [abs_of_nonneg (by linarith [hτ.2])]; linarith [hτ.1]
                have h2 : |Real.cos (Real.pi * τ)| ≤ 1 := Real.abs_cos_le_one _
                have h3 : |Real.sin (Real.pi * τ)| / Real.pi ≤ 1 / 3 :=
                  div_le_div₀ (by norm_num) (Real.abs_sin_le_one _) (by norm_num) Real.pi_gt_three.le
                have hmul : |1 - τ| * |Real.cos (Real.pi * τ)| ≤ 1 * 1 :=
                  mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
                linarith
            _ ≤ 2 := by norm_num
        calc |bumpKernel τ| * |Real.cos (τ * x)| ≤ 2 * 1 :=
              mul_le_mul hk (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
          _ = 2 := mul_one _
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hk_le
      rw [Real.norm_eq_abs] at hint
      have hbf_le : bumpF x ≤ 16 := by
        unfold bumpF
        have h1 : |∫ τ in (0 : ℝ)..1, bumpKernel τ * Real.cos (τ * x)| ≤ 2 := by simpa using hint
        linarith [(abs_le.mp h1).2]
      rw [le_div_iff₀ h1x2]
      nlinarith [bumpF_nonneg x]
    · -- |x| > 4, so x² > 16 > π² and x² - π² ≥ x² - 16... wait use |x| > 5 so x² - π² ≥ x² / 4!
      -- Even better: for |x| > 4, x² ≥ 16 and π² ≤ 10 (since π < 3.16 -> π < 3.15? Real.pi_lt_d2 gives π < 3.15!)
      -- Actually π < 3.15 → π² < 9.93 < 10 → x² - π² ≥ x² - 10 ≥ (3/8) x² ≥ (1/4) (1 + x²)!
      push Not at hx4
      have hx2_gt : 16 < x ^ 2 := by
        have := sq_lt_sq.mpr (show |(4 : ℝ)| < |x| by simpa using hx4)
        linarith
      have hpi_sq : Real.pi ^ 2 < 10 := by
        have h1 : Real.pi < 3.15 := Real.pi_lt_d2
        nlinarith [Real.pi_pos]
      have hdiff_ge : (1 / 4 : ℝ) * (1 + x ^ 2) ≤ x ^ 2 - Real.pi ^ 2 := by linarith
      have hid := bumpF_identity x
      have hcos_le : 1 + Real.cos x ≤ 2 := by linarith [Real.cos_le_one x]
      have hRHS_le : 16 * Real.pi ^ 2 * (1 + Real.cos x) ≤ 320 := by nlinarith
      have hLHS_ge : (1 / 16 : ℝ) * (1 + x ^ 2) ^ 2 ≤ (Real.pi ^ 2 - x ^ 2) ^ 2 := by
        have hsq : (Real.pi ^ 2 - x ^ 2) ^ 2 = (x ^ 2 - Real.pi ^ 2) ^ 2 := by ring
        rw [hsq]
        nlinarith
      rw [le_div_iff₀ h1x2]
      have hbf_nn := bumpF_nonneg x
      -- (1/16) (1 + x²)² * bumpF x ≤ 320 ⇒ (1 + x²) * bumpF x ≤ 5120 / (1 + x²) ≤ 5120 / 17 ≤ 5000!
      have hprod : (1 + x ^ 2) ^ 2 * bumpF x ≤ 5120 := by nlinarith
      nlinarith

end ShaTwistTails.Proofs
