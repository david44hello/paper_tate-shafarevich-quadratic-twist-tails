-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.Reflection
public import ShaTwistTails.Proofs.SeriesLimits
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

open scoped ContDiff Topology
open Filter

namespace ShaTwistTails

/-- A continuous real function tending to one cannot be negative on a zero-free
open ray. The endpoint is allowed to be a zero. -/
theorem positive_right_of_limit {f : ℝ → ℝ} {a : ℝ}
    (hf : Continuous f) (hnz : ∀ s, a < s → f s ≠ 0)
    (hlim : Tendsto f atTop (𝓝 1)) :
    ∀ s, a < s → 0 < f s := by
  intro s hs
  by_contra! h
  obtain ⟨t, hst, ht⟩ := ((eventually_ge_atTop s).and
    (hlim.eventually (lt_mem_nhds zero_lt_one))).exists
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc hst hf.continuousOn (show
    (0 : ℝ) ∈ Set.Icc (f s) (f t) from ⟨h, le_of_lt ht⟩)
  exact hnz z (lt_of_lt_of_le hs hz.1) he

namespace EllipticRayInput

variable {W : WeierstrassCurve ℚ} {v : ℝ} (r : EllipticRayInput W v)

theorem smooth : ContDiff ℝ ∞ (rayValue r.F) := by
  have hF : ContDiff ℝ ∞ r.F := r.continuation.1.contDiff.restrict_scalars ℝ
  exact Complex.reCLM.contDiff.comp
    (hF.comp (Complex.ofRealCLM.contDiff.add (contDiff_const (c := (1 : ℂ) / 2))))

theorem center_value : rayValue r.F (1 / 2) = v := by
  unfold rayValue
  push_cast
  rw [show (1 : ℂ) / 2 + 1 / 2 = 1 by ring, r.central]

theorem positive : ∀ s, 1 / 2 < s → 0 < rayValue r.F s := by
  apply positive_right_of_limit r.smooth.continuous _ r.value_lim
  intro s hs hzero
  exact r.rh s hs (Complex.ext hzero (r.continuation.im_add_half s))

include r in
theorem nonneg : 0 ≤ v := by
  rw [← r.center_value]
  exact ge_of_tendsto (r.smooth.continuous.continuousWithinAt
    (x := 1 / 2) (s := Set.Ioi (1 / 2))) (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (r.positive s hs).le)

theorem regularD : ContDiffOn ℝ ∞ (rayD r.F) (Set.Ioi (1 / 2)) := by
  have hf' := (contDiff_infty_iff_deriv.mp r.smooth).2
  exact (hf'.contDiffOn.div r.smooth.contDiffOn fun s hs => (r.positive s hs).ne').neg

theorem log_cont (hv : 0 < v) :
    ContinuousOn (fun s => Real.log (rayValue r.F s)) (Set.Ici (1 / 2)) := by
  apply r.smooth.continuous.continuousOn.log
  intro s hs
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with h | h
  · rw [← h, r.center_value]
    exact hv.ne'
  · exact (r.positive s h).ne'

theorem log_deriv (s : ℝ) (hs : 1 / 2 < s) :
    HasDerivAt (fun t => Real.log (rayValue r.F t)) (-rayD r.F s) s := by
  rw [rayD, neg_neg]
  exact ((r.smooth.differentiable (by simp)) s).hasDerivAt.log (r.positive s hs).ne'

theorem D_deriv (s : ℝ) (hs : 1 / 2 < s) :
    HasDerivAt (rayD r.F) (deriv (rayD r.F) s) s :=
  ((r.regularD.differentiableOn (by simp) s hs).differentiableAt
    (isOpen_Ioi.mem_nhds hs)).hasDerivAt

theorem D'_cont : ContinuousOn (deriv (rayD r.F)) (Set.Ioi (1 / 2)) :=
  (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi |>.mp r.regularD).2.continuousOn

theorem log_lim : Tendsto (fun s => Real.log (rayValue r.F s)) atTop (𝓝 0) := by
  simpa only [Real.log_one] using r.value_lim.log one_ne_zero

theorem D_lim : Tendsto (rayD r.F) atTop (𝓝 0) := by
  have h := (r.deriv_lim.div r.value_lim one_ne_zero).neg
  rw [zero_div, neg_zero] at h
  exact h

/-- The complex logarithmic derivative restricts to the derivative used in
the real integrals. -/
theorem complexD_re (s : ℝ) :
    (complexD r.F (s : ℂ)).re = rayD r.F s := by
  let L : ℂ → ℂ := fun z => r.F (z + 1 / 2)
  have dL : DifferentiableAt ℂ L (s : ℂ) :=
    (r.continuation.1 _).comp _ ((hasDerivAt_id' (s : ℂ)).add_const (1 / 2)).differentiableAt
  have hd : deriv (rayValue r.F) s = (deriv L (s : ℂ)).re :=
    dL.hasDerivAt.real_of_complex.deriv
  have hv : L s = (rayValue r.F s : ℂ) := Complex.ext rfl (r.continuation.im_add_half s)
  change (-(logDeriv L (s : ℂ))).re = _
  rw [Complex.neg_re, rayD, hd, logDeriv_apply, hv, Complex.div_ofReal_re]

theorem complexD_diff (s : ℝ) (hs : 1 / 2 < s) :
    DifferentiableAt ℂ (complexD r.F) (s : ℂ) := by
  let L : ℂ → ℂ := fun z => r.F (z + 1 / 2)
  have dL : Differentiable ℂ L := r.continuation.1.comp (differentiable_id.add_const _)
  have d2 := (dL.analyticAt (s : ℂ)).deriv.differentiableAt
  exact (d2.div (dL _) (r.rh s hs)).neg

end EllipticRayInput

/-- On a nonvanishing ray the real part of the completed logarithmic derivative
splits into the conductor term, the gamma term and the logarithmic derivative of L. -/
theorem EllipticRayInput.completion_logDeriv {W : WeierstrassCurve ℚ} {v : ℝ}
    (r : EllipticRayInput W v) {Λ : ℂ → ℂ} {q : ℕ}
    (hΛ : IsTwistCompletion r.F Λ q) (s : ℝ) (hs : 1 / 2 < s) :
    (logDeriv Λ (s : ℂ)).re = Real.log (conductorScale q) +
      (Complex.digamma ((s : ℂ) + 1 / 2)).re - rayD r.F s := by
  let c := Real.log (conductorScale q)
  let A : ℂ → ℂ := fun z => Complex.exp (z * (c : ℂ))
  let G : ℂ → ℂ := fun z => Complex.Gamma (z + 1 / 2)
  let L : ℂ → ℂ := fun z => r.F (z + 1 / 2)
  have heq : Λ =ᶠ[𝓝 (s : ℂ)] A * G * L := by
    have hpos : ∀ᶠ z : ℂ in 𝓝 (s : ℂ), 0 < z.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by simp; linarith))
    filter_upwards [hpos] with z hz
    exact hΛ.2.2 z hz
  have hshift := (hasDerivAt_id' (s : ℂ)).add_const (1 / 2)
  have hz : 0 < ((s : ℂ) + 1 / 2).re := by simp; linarith
  have hA : A s ≠ 0 := Complex.exp_ne_zero _
  have hG : G s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz
  have hL : L s ≠ 0 := r.rh s hs
  have hGa : ∀ n : ℕ, (s : ℂ) + 1 / 2 ≠ -(n : ℂ) := by
    intro n he
    rw [he] at hz
    simp at hz
    exact (Nat.cast_nonneg n : (0 : ℝ) ≤ n).not_gt hz
  have dA : HasDerivAt A (A s * c) (s : ℂ) := by
    simpa only [one_mul] using
      ((hasDerivAt_id' (s : ℂ)).mul_const (c : ℂ)).cexp
  have dG : DifferentiableAt ℂ G (s : ℂ) :=
    (Complex.differentiableAt_Gamma _ hGa).comp (f := fun z : ℂ => z + 1 / 2) (s : ℂ) hshift.differentiableAt
  have dL : DifferentiableAt ℂ L (s : ℂ) :=
    (r.continuation.1 _).comp _ hshift.differentiableAt
  have la : logDeriv A (s : ℂ) = c := by
    rw [logDeriv_apply, dA.deriv, mul_div_cancel_left₀ _ hA]
  have lg : logDeriv G (s : ℂ) = Complex.digamma ((s : ℂ) + 1 / 2) := by
    simpa only [one_mul] using hshift.logDeriv_Gamma hGa
  have ll : (logDeriv L (s : ℂ)).re = -rayD r.F s := by
    have he := r.complexD_re s
    change (-(logDeriv L (s : ℂ))).re = _ at he
    rw [Complex.neg_re] at he
    exact neg_eq_iff_eq_neg.mp he
  rw [(logDeriv_congr_nhds heq).eq_of_nhds,
    logDeriv_mul (f := A * G) (g := L) (s : ℂ) (mul_ne_zero hA hG) hL (dA.differentiableAt.mul dG) dL,
    logDeriv_mul (f := A) (g := G) (s : ℂ) hA hG dA.differentiableAt dG, la, lg,
    Complex.add_re, Complex.add_re, Complex.ofReal_re, ll, sub_eq_add_neg]

/-- Conductor divisibility suffices even at primes common to the conductor and
the twisting discriminant. Equality of conductors is not needed. -/
lemma log_conductor_le {N q : ℕ} {d : ℤ} (hN : 0 < N) (hq : 0 < q) (hd : d ≠ 0)
    (hdiv : q ∣ N * d.natAbs ^ 2) :
    Real.log (conductorScale q) ≤
      Real.log (Real.sqrt (N : ℝ) * (|d| : ℝ) / (2 * Real.pi)) := by
  have hc : (q : ℝ) ≤ (N : ℝ) * (d.natAbs : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_of_dvd (by positivity) hdiv
  apply Real.log_le_log (by unfold conductorScale; positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hb := Real.sqrt_le_sqrt hc
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hb
  have hab : (d.natAbs : ℝ) = (|d| : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rwa [hab] at hb

end ShaTwistTails
