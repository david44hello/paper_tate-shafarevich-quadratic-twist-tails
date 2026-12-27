-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.Hadamard
public import ShaTwistTails.Proofs.Conductor
public import ShaTwistTails.Proofs.ComplexMellin
public import ShaTwistTails.Proofs.Ray
public import ShaTwistTails.Proofs.Torsion

@[expose] public section

namespace ShaTwistTails

/-- Nonvanishing at the center rules out the negative sign of the functional equation. -/
theorem EllipticRayInput.completion_symm {W : WeierstrassCurve ℚ} {v : ℝ}
    (r : EllipticRayInput W v) (hv : 0 < v) {Λ : ℂ → ℂ} {q : ℕ}
    (hΛ : IsTwistCompletion r.F Λ q) : ∀ z, Λ (1 - z) = Λ z := by
  rcases hΛ.2.1 with h | h
  · exact h
  have he : Λ (1 / 2) ≠ 0 := by
    rw [hΛ.2.2 _ (by norm_num), show (1 : ℂ) / 2 + 1 / 2 = 1 by ring,
      Complex.Gamma_one, mul_one]
    apply mul_ne_zero (Complex.exp_ne_zero _)
    intro hf
    have := r.central
    rw [hf, Complex.zero_re] at this
    exact hv.ne this
  have ha := h (1 / 2)
  rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by ring] at ha
  exact (he (by linear_combination ha / 2)).elim

namespace Paper207CitedInputs

open scoped Classical

variable {E : ShortEllipticCurve} (inp : Paper207CitedInputs E)

/-- Nonnegativity for the entire enlarged family, even when the two
discriminants have a common prime. -/
theorem hLval_twist_nonneg (d₀ : ℤ) (hm : d₀ ∈ badDiscFactors inp.loc.B)
    (d' : ℤ) (hd' : Int.IsFundamentalDiscr d') : 0 ≤ inp.Lval_twist d₀ d' := by
  have hd : Int.IsFundamentalDiscr d₀ := (Finset.mem_filter.mp hm).2.1
  exact ((inp.rh_twist d₀ hm hd.ne_zero).ray d' hd' trivial).nonneg

/-- The two continuations arise from literally the same short rational model.
We need the product to be fundamental only to access the base BSD family. -/
theorem hLval_twist_eq (d₀ : ℤ) (hm : d₀ ∈ badDiscFactors inp.loc.B)
    (d' : ℤ) (hd' : Int.IsFundamentalDiscr d') (hprod : Int.IsFundamentalDiscr (d₀ * d')) :
    inp.Lval_twist d₀ d' = (inp.bsd.LCont (d₀ * d') 1).re := by
  have hd : Int.IsFundamentalDiscr d₀ := (Finset.mem_filter.mp hm).2.1
  let r := (inp.rh_twist d₀ hm hd.ne_zero).ray d' hd' trivial
  have hc := inp.bsd.has_cont _ hprod
  rw [← E.twistCurve_quadTwist d₀ d' hd.ne_zero] at hc
  rw [← r.continuation.unique hc]
  exact r.central.symm

theorem hLval_twist_one (hm : (1 : ℤ) ∈ badDiscFactors inp.loc.B)
    (d : ℤ) (hd : Int.IsFundamentalDiscr d) :
    inp.Lval_twist 1 d = (inp.bsd.LCont d 1).re := by
  simpa only [one_mul] using inp.hLval_twist_eq 1 hm d hd (by rwa [one_mul])

end Paper207CitedInputs

/-- The estimates used by Proposition 3.1, derived uniformly in the twist.
Only the upper side of the conductor comparison is needed. The explicit formula
has one exceptional point, which does not affect the interval integral. -/
theorem EllipticRHExplicitInput.analytic_data {E : ShortEllipticCurve} {B : Finset ℕ}
    {N : ℕ} {dom : ℤ → Prop} {Lval : ℤ → ℝ}
    (rh : EllipticRHExplicitInput E B N dom Lval) (hN : 0 < N) :
    ∃ C_Γ C_M : ℝ, 0 ≤ C_Γ ∧ 0 ≤ C_M ∧ ∀ d : ℤ, Int.IsFundamentalDiscr d → dom d → 0 < Lval d →
    ∃ (α β : ℕ → ℂ) (logL D_L D_L' : ℝ → ℝ) (γ : ℕ → ℝ),
      (∀ p : ℕ, p.Prime → ‖α p‖ ≤ 1 ∧ ‖β p‖ ≤ 1) ∧
      (∀ p : ℕ, p.Prime → p ∉ B →
        α p + β p = ((E.ap p * (chiQuad d p : ℝ) : ℝ) : ℂ) ∧
        α p * β p = (((chiQuad d p : ℝ) ^ 2 : ℝ) : ℂ)) ∧
      logL (1 / 2) = Real.log (Lval d) ∧
      ContinuousOn logL (Set.Ici (1 / 2 : ℝ)) ∧
      (∀ s : ℝ, 1 / 2 < s → HasDerivAt logL (-D_L s) s) ∧
      (∀ s : ℝ, 1 / 2 < s → HasDerivAt D_L (D_L' s) s) ∧
      ContinuousOn D_L' (Set.Ioi (1 / 2 : ℝ)) ∧
      Filter.Tendsto logL Filter.atTop (nhds 0) ∧
      Filter.Tendsto D_L Filter.atTop (nhds 0) ∧
      (∀ s : ℝ, 1 / 2 < s → Summable (fun k : ℕ => 1 / ((s - 1 / 2) ^ 2 + (γ k) ^ 2))) ∧
      (∀ s : ℝ, 1 / 2 < s → s ≤ 1 / 2 + 1 / Real.log 2 →
        D_L s - (Real.log (Real.sqrt (N : ℝ) * (|d| : ℝ) / (2 * Real.pi)) -
          ∑' k : ℕ, (s - 1 / 2) / ((s - 1 / 2) ^ 2 + (γ k) ^ 2)) ≤ C_Γ) ∧
      (∀ x : ℝ, 2 ≤ x → ∀ s : ℝ, 1 / 2 < s → s ≠ 1 →
        |(∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
            satakeCoeff α β n * (n : ℝ) ^ (-s) * Real.log (x / (n : ℝ))) -
          (D_L s * Real.log x + D_L' s)| ≤
          (x : ℝ) ^ ((1 / 2 : ℝ) - s) * (∑' k : ℕ, 1 / ((s - 1 / 2) ^ 2 + (γ k) ^ 2)) +
          C_M * (x : ℝ) ^ ((1 / 2 : ℝ) - s) * Real.log x) := by
  obtain ⟨C, hC, hdata⟩ := hadamard_analytic_data
  refine ⟨C, 2 / Real.log 2, hC, mellinCM_nonneg, ?_⟩
  intro d hd hdom hpos
  let r := rh.ray d hd hdom
  obtain ⟨α, β, q, Λ, γ, hab, hsat, hq, hdiv, hΛ, hexp, hM⟩ :=
    rh.explicit_formula d hd hdom hpos
  have hh : HadamardRayInput Λ γ :=
    ⟨hexp, hadamard_deriv_center_of_symm (r.completion_symm hpos hΛ)⟩
  obtain ⟨hγ, hb⟩ := hdata hh (r.completion_logDeriv hΛ)
  refine ⟨α, β, fun s => Real.log (rayValue r.F s), rayD r.F, deriv (rayD r.F), γ,
    hab, hsat, congrArg Real.log r.center_value, r.log_cont hpos, r.log_deriv,
    r.D_deriv, r.D'_cont, r.log_lim, r.D_lim, hγ, ?_, (hM.toReal (fun s _ => r.complexD_re s) r.complexD_diff hγ).bound hγ⟩
  intro s hs hs'
  have hupper := (abs_le.mp (hb s hs hs')).2
  have hlog := log_conductor_le hN hq hd.ne_zero (hdiv.dvd hN hq hd.ne_zero)
  linarith only [hupper, hlog]

end ShaTwistTails
