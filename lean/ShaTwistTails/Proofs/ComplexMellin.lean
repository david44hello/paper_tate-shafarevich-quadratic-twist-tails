-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.Mellin
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

namespace ShaTwistTails

/-! ## Transfer to the real ray -/

theorem re_complexSatakeCoeff (α β : ℕ → ℂ) (n : ℕ) :
    (complexSatakeCoeff α β n).re = satakeCoeff α β n := by
  unfold complexSatakeCoeff satakeCoeff
  split
  · exact Complex.re_mul_ofReal _ _
  · rfl

/-- Restriction to the open ray also identifies the derivative of the real part. -/
theorem ComplexMellinIdentity.toReal {α β : ℕ → ℂ} {D : ℂ → ℂ} {D_L : ℝ → ℝ} {γ : ℕ → ℝ}
    (hM : ComplexMellinIdentity α β D γ)
    (hD : ∀ s : ℝ, 1 / 2 < s → (D s).re = D_L s)
    (hdiff : ∀ s : ℝ, 1 / 2 < s → DifferentiableAt ℂ D (s : ℂ))
    (hγ : ∀ s : ℝ, 1 / 2 < s → Summable (fun k : ℕ => 1 / ((s - 1 / 2) ^ 2 + (γ k) ^ 2))) :
    MellinExplicitIdentity α β D_L (deriv D_L) γ := by
  intro x hx s hs hs1
  have heq : Filter.EventuallyEq (nhds s) D_L (fun t : ℝ => (D t).re) :=
    (eventually_gt_nhds hs).mono fun t ht => (hD t ht).symm
  have hd : deriv D_L s = (deriv D (s : ℂ)).re :=
    ((hdiff s hs).hasDerivAt.real_of_complex.congr_of_eventuallyEq heq).deriv
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_two hx
  simpa only [Complex.add_re, Complex.div_ofReal_re, Complex.re_sum, Complex.re_mul_ofReal,
    re_complexSatakeCoeff, Complex.neg_re, Complex.ofReal_re, re_tsum_mellinZeroTerm hx0 (hγ s hs),
    hD s hs, ← hd] using congrArg Complex.re (hM x hx s hs hs1)

end ShaTwistTails
