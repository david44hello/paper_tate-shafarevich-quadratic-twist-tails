-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ShaTwistTails.Defs
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.LSeries.Deriv
public import Mathlib.NumberTheory.LSeries.Injectivity

@[expose] public section

open scoped Topology
open Filter

namespace ShaTwistTails

/-- On the real axis a normalized L-series tends to one and its complex derivative
tends to zero. Absolute convergence at any one point suffices. -/
theorem LSeries_limits {f : ℕ → ℂ} {z : ℂ} (hs : LSeriesSummable f z) (h1 : f 1 = 1) :
    Tendsto (fun x : ℝ => LSeries f x) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ => deriv (LSeries f) (x : ℂ)) atTop (𝓝 0) := by
  have ha := hs.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  refine ⟨by simpa only [h1] using LSeries.tendsto_atTop ha, ?_⟩
  have hlog : LSeries.abscissaOfAbsConv (LSeries.logMul f) < ⊤ := by
    rwa [LSeries.abscissaOfAbsConv_logMul]
  have hd : Tendsto (fun x : ℝ => -LSeries (LSeries.logMul f) x) atTop (𝓝 0) := by
    simpa [LSeries.logMul] using (LSeries.tendsto_atTop hlog).neg
  refine hd.congr' ?_
  filter_upwards [eventually_gt_atTop z.re] with x hx
  exact (LSeries_deriv (s := (x : ℂ))
    (hs.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr hx))).symm

private theorem isMultiplicative_localSeries (k : Type*) [Field k] (P : PowerSeries ℤ)
    (hP : P.constantCoeff = 1) :
    (ArithmeticFunction.ofPowerSeries (Nat.card k) P).IsMultiplicative := by
  rcases finite_or_infinite k with h | h
  · let _ := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _
      (FiniteField.isPrimePow_card k) P hP
  · -- At base zero, ofPowerSeries returns the constant coefficient.
    rw [Nat.card_eq_zero_of_infinite]
    change (algebraMap ℤ (ArithmeticFunction ℤ) P.constantCoeff).IsMultiplicative
    rw [hP, map_one]
    exact ArithmeticFunction.isMultiplicative_one

/-- Each local inverse power series has constant coefficient one. -/
theorem ellipticLFunction_one (W : WeierstrassCurve ℚ) : W.LFunction 1 = 1 := by
  apply ArithmeticFunction.IsMultiplicative.map_one
  unfold WeierstrassCurve.LFunction
  apply ArithmeticFunction.isMultiplicative_eulerProduct
  intro p
  unfold WeierstrassCurve.localEulerFactor
  apply isMultiplicative_localSeries
  simp [WeierstrassCurve.localPowerSeries]

private theorem tendsto_rayValue {F : ℂ → ℂ} {c : ℂ}
    (h : Tendsto (fun x : ℝ => F x) atTop (𝓝 c)) :
    Tendsto (rayValue F) atTop (𝓝 c.re) := by
  have hshift : Tendsto (fun s : ℝ => s + 1 / 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  unfold rayValue
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto c).comp (h.comp hshift)

variable {W : WeierstrassCurve ℚ} {F : ℂ → ℂ}

/-- Transfer the two limits to the translated real restriction of the continuation. -/
theorem HasEllipticLContinuation.ray_limits_of_summable
    (hF : HasEllipticLContinuation W F) {z : ℂ}
    (hs : LSeriesSummable (fun n => (W.LFunction n : ℂ)) z) :
    Tendsto (rayValue F) atTop (𝓝 1) ∧ Tendsto (deriv (rayValue F)) atTop (𝓝 0) := by
  obtain ⟨hv, hd⟩ := LSeries_limits hs (by simp [ellipticLFunction_one])
  have heq : ∀ᶠ x : ℝ in atTop, F =ᶠ[𝓝 (x : ℂ)] W.LSeries := by
    filter_upwards [eventually_gt_atTop (3 / 2 : ℝ)] with x hx
    have h : ∀ᶠ s : ℂ in 𝓝 (x : ℂ), 3 / 2 < s.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hx)
    exact h.mono hF.2
  have hv' : Tendsto (fun x : ℝ => F x) atTop (𝓝 1) :=
    hv.congr' (heq.mono fun _ h => h.eq_of_nhds.symm)
  have hd' : Tendsto (fun x : ℝ => deriv F (x : ℂ)) atTop (𝓝 0) :=
    hd.congr' (heq.mono fun _ h => h.deriv_eq.symm)
  have hr : deriv (rayValue F) = rayValue (deriv F) := by
    funext s
    have h := (hF.1 ((s : ℂ) + 1 / 2)).hasDerivAt
    exact (h.comp_add_const (s : ℂ) (1 / 2)).real_of_complex.deriv
  rw [hr]
  exact ⟨tendsto_rayValue hv', tendsto_rayValue hd'⟩

namespace EllipticRayInput

variable {v : ℝ} (r : EllipticRayInput W v)

include r in
/-- At the unshifted argument 2 the continuation is nonzero. An unsummable
L-series would have value zero there by the definition of the infinite sum. -/
theorem summable_two : LSeriesSummable (fun n => (W.LFunction n : ℂ)) 2 := by
  have hne := r.rh (3 / 2) (by norm_num)
  rw [show ((↑(3 / 2 : ℝ) : ℂ) + 1 / 2) = 2 by push_cast; ring,
    r.continuation.2 2 (by norm_num)] at hne
  by_contra h
  exact hne (LSeries.eq_zero_of_not_LSeriesSummable _ _ h)

theorem value_lim : Tendsto (rayValue r.F) atTop (𝓝 1) :=
  (r.continuation.ray_limits_of_summable r.summable_two).1

theorem deriv_lim : Tendsto (deriv (rayValue r.F)) atTop (𝓝 0) :=
  (r.continuation.ray_limits_of_summable r.summable_two).2

end EllipticRayInput

end ShaTwistTails
