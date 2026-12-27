-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ShaTwistTails.Defs
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Conjugation symmetry of the entire elliptic L-function -/

@[expose] public section

open scoped ComplexConjugate

namespace ShaTwistTails

/-- The Dirichlet coefficients are integers. Conjugation commutes with the totalized
`tsum`, so this identity holds even at points where the series is not summable. -/
lemma conj_ellipticLSeries_conj (W : WeierstrassCurve ℚ) (z : ℂ) :
    conj (W.LSeries (conj z)) = W.LSeries z := by
  unfold WeierstrassCurve.LSeries LSeries
  rw [Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, LSeries.term_zero, map_zero]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀,
    Function.comp_apply, map_intCast,
    ← Complex.conj_cpow _ _ (by rw [Complex.natCast_arg]; exact Real.pi_pos.ne),
    map_natCast]

namespace HasEllipticLContinuation

variable {W : WeierstrassCurve ℚ} {F G : ℂ → ℂ}

/-- Agreement on the open half-plane gives agreement near 2, hence everywhere. -/
lemma unique (hF : HasEllipticLContinuation W F) (hG : HasEllipticLContinuation W G) :
    F = G := by
  have h₂ : (3 / 2 : ℝ) < (2 : ℂ).re := by norm_num
  exact (Complex.analyticOnNhd_univ_iff_differentiable.mpr hF.1).eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hG.1)
    (Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds h₂)
      fun z hz ↦ (hF.2 z hz).trans (hG.2 z hz).symm)

/-- Conjugating both argument and value gives another continuation of the same series. -/
lemma reflect (hF : HasEllipticLContinuation W F) :
    HasEllipticLContinuation W (fun z ↦ conj (F (conj z))) := by
  refine ⟨fun z ↦ differentiableAt_conj_conj_iff.mpr (hF.1 (conj z)), ?_⟩
  intro z hz
  change conj (F (conj z)) = W.LSeries z
  rw [hF.2 (conj z) hz, conj_ellipticLSeries_conj]

/-- The entire continuation commutes with complex conjugation. -/
lemma map_conj (hF : HasEllipticLContinuation W F) (z : ℂ) :
    F (conj z) = conj (F z) := by
  simpa using congrFun (hF.unique hF.reflect) (conj z)

/-- The continuation is real on the whole real axis. -/
lemma im_ofReal (hF : HasEllipticLContinuation W F) (s : ℝ) :
    (F (s : ℂ)).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← hF.map_conj, Complex.conj_ofReal]

/-- Reality in the normalization `L(s) = F(s + 1/2)` of the explicit formula. -/
lemma im_add_half (hF : HasEllipticLContinuation W F) (s : ℝ) :
    (F ((s : ℂ) + 1 / 2)).im = 0 := by
  simpa using hF.im_ofReal (s + 1 / 2)

end HasEllipticLContinuation

/-- Reality at the central point follows from the continuation of each twist. -/
lemma RankZeroBSDInput.L_one_im {E : ShortEllipticCurve} (bsd : RankZeroBSDInput E)
    (d : ℤ) (hd : Int.IsFundamentalDiscr d) : (bsd.LCont d 1).im = 0 := by
  simpa only [Complex.ofReal_one] using (bsd.has_cont d hd).im_ofReal 1

end ShaTwistTails
