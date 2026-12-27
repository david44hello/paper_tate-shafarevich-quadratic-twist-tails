-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Modified from the version 1 formalization. Earlier material retains its Apache-2.0 grant.
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.BandlimitedBump
public import ShaTwistTails.Proofs.BlockExpNorm
public import ShaTwistTails.Proofs.BlockMGF
public import ShaTwistTails.Proofs.BlockTiltCF
public import ShaTwistTails.Proofs.BlockTilted
public import ShaTwistTails.Proofs.BlockWeights
public import ShaTwistTails.Proofs.CharPolyAlg
public import ShaTwistTails.Proofs.PsiCalculus
public import ShaTwistTails.Proofs.TaylorBlock
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Proof of Lemma 4.1 (`lem:independent`, Independent estimates)

Combines `BlockWeights`, `BlockTiltCF`, `BandlimitedBump`, and the exact Gaussian Fourier
transform to prove all four parts of Lemma 4.1 (`lem_4_1_independent_proof`):
1. `δ`-uniform two-sided normalizer bounds `∏_{i ≤ n} Z_i ≍ exp(H_n Ψ_λ(u))`;
2. `δ`-uniform unweighted and tilted exponential moments for `exp(A (|P_i| + D_i))`;
3. `δ`-uniform unit-interval anti-concentration `E_r[W^{[n]} 1_{|S^{[n]}-y| ≤ 1}] ≤ CU / √H`;
4. Local CLT `\eqref{eq:localclt}` for real functions `F` given pointwise by the inverse
   Fourier integral of a kernel `h` continuous on `[-T, T]`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace ShaTwistTails.Proofs

/-! ## 1. Exact Gaussian Fourier transform and elementary Gaussian tail bounds -/

/-- Exact Gaussian Fourier integral:
`(2 π)⁻¹ ∫_{-∞}^∞ exp(-a t² / 2 - i t ξ) dt = exp(-ξ² / (2 a)) / √(2 π a)` for `a > 0`. -/
lemma gaussian_fourier_integral {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ t : ℝ, Complex.exp (-((a * t ^ 2 / 2 : ℝ) : ℂ) - Complex.I * (t : ℂ) * (ξ : ℂ)) =
    ((Real.exp (-(ξ ^ 2 / (2 * a))) / Real.sqrt (2 * Real.pi * a) : ℝ) : ℂ) := by
  let b : ℂ := ((a / 2 : ℝ) : ℂ)
  have hb : 0 < b.re := by dsimp only [b]; simp; linarith
  let c : ℝ := ξ / a
  have hident : ∀ t : ℝ,
      Complex.exp (-((a * t ^ 2 / 2 : ℝ) : ℂ) - Complex.I * (t : ℂ) * (ξ : ℂ)) =
      Complex.exp (-((ξ ^ 2 / (2 * a) : ℝ) : ℂ)) * Complex.exp (-b * ((t : ℂ) + (c : ℂ) * Complex.I) ^ 2) := by
    intro t
    rw [← Complex.exp_add]
    congr 1
    dsimp only [b, c]
    have ha_ne : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [ha_ne]
    linear_combination (ξ : ℂ) ^ 2 * hI2
  simp_rw [hident]
  rw [MeasureTheory.integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb c]
  -- Simplify (2 π)⁻¹ * exp(-ξ² / (2 a)) * (π / (a / 2)) ^ (1/2)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2pa_pos : 0 < 2 * Real.pi * a := by positivity
  have hsqrt_eq : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi / a) : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / b = ((2 * Real.pi / a : ℝ) : ℂ) := by
      dsimp only [b]; push_cast; field_simp [show (a : ℂ) ≠ 0 by exact_mod_cast ha.ne']
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hdiv, h12, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi / a), Real.sqrt_eq_rpow]
  rw [hsqrt_eq]
  have hreal_alg : (2 * Real.pi)⁻¹ * (Real.exp (-(ξ ^ 2 / (2 * a))) * Real.sqrt (2 * Real.pi / a)) =
      Real.exp (-(ξ ^ 2 / (2 * a))) / Real.sqrt (2 * Real.pi * a) := by
    have hsq : Real.sqrt (2 * Real.pi / a) = Real.sqrt (2 * Real.pi) / Real.sqrt a :=
      Real.sqrt_div (by positivity) a
    have hsq2 : Real.sqrt (2 * Real.pi * a) = Real.sqrt (2 * Real.pi) * Real.sqrt a :=
      Real.sqrt_mul (by positivity) a
    have hpi_sq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    rw [hsq, hsq2]
    have hs1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs2 : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hs1, hs2, h2pi_ne]
    exact Real.sq_sqrt (by positivity)
  have hcast :
      (2 * (Real.pi : ℂ))⁻¹ *
        (Complex.exp (-((ξ ^ 2 / (2 * a) : ℝ) : ℂ)) * ((Real.sqrt (2 * Real.pi / a) : ℝ) : ℂ)) =
      (((2 * Real.pi)⁻¹ * (Real.exp (-(ξ ^ 2 / (2 * a))) * Real.sqrt (2 * Real.pi / a)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]; push_cast; ring
  rw [hcast, hreal_alg]

/-- Elementary Gaussian tail bound on `[M, R]`:
for `a > 0` and `0 < M ≤ R`, `∫ t in M..R, exp(-a t² / 2) ≤ exp(-a M² / 2) / (a M)`. -/
lemma gaussian_tail_interval_le {a M R : ℝ} (ha : 0 < a) (hM : 0 < M) (hMR : M ≤ R) :
    ∫ t in M..R, Real.exp (-(a * t ^ 2 / 2)) ≤ Real.exp (-(a * M ^ 2 / 2)) / (a * M) := by
  have hcont1 : Continuous fun t : ℝ => Real.exp (-(a * t ^ 2 / 2)) := by fun_prop
  have hcont2 : Continuous fun t : ℝ => (t / M) * Real.exp (-(a * t ^ 2 / 2)) := by fun_prop
  have hmono : ∫ t in M..R, Real.exp (-(a * t ^ 2 / 2)) ≤
      ∫ t in M..R, (t / M) * Real.exp (-(a * t ^ 2 / 2)) := by
    apply intervalIntegral.integral_mono_on hMR (hcont1.intervalIntegrable M R) (hcont2.intervalIntegrable M R)
    intro t ht
    have h1 : 1 ≤ t / M := (one_le_div hM).mpr ht.1
    calc Real.exp (-(a * t ^ 2 / 2)) = 1 * Real.exp (-(a * t ^ 2 / 2)) := (one_mul _).symm
      _ ≤ (t / M) * Real.exp (-(a * t ^ 2 / 2)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hftc : ∫ t in M..R, (t / M) * Real.exp (-(a * t ^ 2 / 2)) =
      (-(Real.exp (-(a * R ^ 2 / 2)) / (a * M))) - (-(Real.exp (-(a * M ^ 2 / 2)) / (a * M))) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -(Real.exp (-(a * t ^ 2 / 2)) / (a * M)))
    · intro t _
      have hsq : HasDerivAt (fun x : ℝ => -(a * x ^ 2 / 2)) (-(a * t)) t := by
        have h1 := (((hasDerivAt_id' t).pow 2).const_mul a).div_const 2 |>.neg
        convert h1 using 1; ring
      have hexp := (hsq.exp.div_const (a * M)).neg
      convert hexp using 1
      have haM : a * M ≠ 0 := (mul_pos ha hM).ne'
      field_simp [ha.ne', hM.ne', haM]
    · exact hcont2.intervalIntegrable M R
  rw [hftc] at hmono
  linarith [div_pos (Real.exp_pos (-(a * R ^ 2 / 2))) (mul_pos ha hM)]

/-- Elementary Gaussian full-interval bound `∫_{-R}^R exp(-a t² / 2) dt ≤ √(2 π / a)` for `a > 0`, `R ≥ 0`. -/
lemma gaussian_interval_le_sqrt {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    ∫ t in (-R)..R, Real.exp (-(a * t ^ 2 / 2)) ≤ Real.sqrt (2 * Real.pi / a) := by
  have hint_full : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(a / 2) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)
  have hfun : (fun t : ℝ => Real.exp (-(a * t ^ 2 / 2))) =
      fun t : ℝ => Real.exp (-(a / 2) * t ^ 2) := by funext t; congr 1; ring
  rw [hfun]
  have hle_set : ∫ t in (-R)..R, Real.exp (-(a / 2) * t ^ 2) ≤
      ∫ t : ℝ, Real.exp (-(a / 2) * t ^ 2) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact MeasureTheory.setIntegral_le_integral hint_full
      (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)
  have hexact : ∫ t : ℝ, Real.exp (-(a / 2) * t ^ 2) = Real.sqrt (Real.pi / (a / 2)) :=
    integral_gaussian (a / 2)
  have hdiv : Real.pi / (a / 2) = 2 * Real.pi / a := by field_simp [ha.ne']
  rw [hexact, hdiv] at hle_set
  exact hle_set

/-- Truncated Gaussian Fourier integral error on `[-M, M]`:
`‖(2 π)⁻¹ ∫_{-M}^M exp(-a t² / 2 - i t ξ) dt - exp(-ξ² / (2 a)) / √(2 π a)‖ ≤ exp(-a M² / 2) / (π a M)`. -/
lemma gaussian_fourier_trunc_error {a M : ℝ} (ha : 0 < a) (hM : 0 < M) (ξ : ℝ) :
    ‖(2 * (Real.pi : ℂ))⁻¹ *
        (∫ t in (-M)..M, Complex.exp (-((a * t ^ 2 / 2 : ℝ) : ℂ) - Complex.I * (t : ℂ) * (ξ : ℂ))) -
      ((Real.exp (-(ξ ^ 2 / (2 * a))) / Real.sqrt (2 * Real.pi * a) : ℝ) : ℂ)‖ ≤
    Real.exp (-(a * M ^ 2 / 2)) / (Real.pi * a * M) := by
  rw [← gaussian_fourier_integral ha ξ, ← mul_sub, norm_mul]
  have hinv_pi : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [hinv_pi]
  let g : ℝ → ℂ := fun t => Complex.exp (-((a * t ^ 2 / 2 : ℝ) : ℂ) - Complex.I * (t : ℂ) * (ξ : ℂ))
  have hnorm_g : ∀ t : ℝ, ‖g t‖ = Real.exp (-(a * t ^ 2 / 2)) := fun t => by
    dsimp only [g]
    have hrew : -((a * t ^ 2 / 2 : ℝ) : ℂ) - Complex.I * (t : ℂ) * (ξ : ℂ) =
        ((-(a * t ^ 2 / 2) : ℝ) : ℂ) + ((-(t * ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hrew, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hint_g : MeasureTheory.Integrable g := by
    have hint_r : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(a / 2) * t ^ 2)) :=
      integrable_exp_neg_mul_sq (by linarith)
    refine hint_r.mono' (by fun_prop : Continuous g).aestronglyMeasurable ?_
    filter_upwards with t
    rw [hnorm_g t]; exact le_of_eq (by congr 1; ring)
  -- Compare (∫_{-M}^M g) - (∫_ℝ g) by taking R → ∞ via Filter.Tendsto!
  have htend : Filter.Tendsto (fun R : ℝ => (∫ t in (-M)..M, g t) - (∫ t in (-R)..R, g t))
      Filter.atTop (nhds ((∫ t in (-M)..M, g t) - (∫ t : ℝ, g t))) :=
    tendsto_const_nhds.sub (MeasureTheory.intervalIntegral_tendsto_integral hint_g Filter.tendsto_neg_atTop_atBot Filter.tendsto_id)
  have hnorm_tend := htend.norm
  have hbd_R : ∀ᶠ R : ℝ in Filter.atTop,
      ‖(∫ t in (-M)..M, g t) - (∫ t in (-R)..R, g t)‖ ≤ 2 * Real.exp (-(a * M ^ 2 / 2)) / (a * M) := by
    filter_upwards [Filter.eventually_ge_atTop M] with R hMR
    have hcont_g : Continuous g := by fun_prop
    have hsplit : (∫ t in (-R)..R, g t) - (∫ t in (-M)..M, g t) =
        (∫ t in (-R)..(-M), g t) + (∫ t in M..R, g t) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hcont_g.intervalIntegrable (-R) (-M)) (hcont_g.intervalIntegrable (-M) M)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hcont_g.intervalIntegrable (-R) M) (hcont_g.intervalIntegrable M R)
      rw [← h1] at h2
      linear_combination -h2
    rw [norm_sub_rev, hsplit]
    have hpos_tail : ‖∫ t in M..R, g t‖ ≤ Real.exp (-(a * M ^ 2 / 2)) / (a * M) := by
      calc ‖∫ t in M..R, g t‖ ≤ ∫ t in M..R, ‖g t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hMR
        _ = ∫ t in M..R, Real.exp (-(a * t ^ 2 / 2)) := by
            apply intervalIntegral.integral_congr; intro t _; exact hnorm_g t
        _ ≤ Real.exp (-(a * M ^ 2 / 2)) / (a * M) := gaussian_tail_interval_le ha hM hMR
    have hneg_tail : ‖∫ t in (-R)..(-M), g t‖ ≤ Real.exp (-(a * M ^ 2 / 2)) / (a * M) := by
      calc ‖∫ t in (-R)..(-M), g t‖ ≤ ∫ t in (-R)..(-M), ‖g t‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ = ∫ t in (-R)..(-M), Real.exp (-(a * t ^ 2 / 2)) := by
            apply intervalIntegral.integral_congr; intro t _; exact hnorm_g t
        _ = ∫ t in M..R, Real.exp (-(a * t ^ 2 / 2)) := by
            have h := (intervalIntegral.integral_comp_neg (a := M) (b := R)
              (f := fun t : ℝ => Real.exp (-(a * t ^ 2 / 2)))).symm
            simp only [neg_sq] at h; exact h
        _ ≤ Real.exp (-(a * M ^ 2 / 2)) / (a * M) := gaussian_tail_interval_le ha hM hMR
    calc ‖(∫ t in (-R)..(-M), g t) + (∫ t in M..R, g t)‖
        ≤ ‖∫ t in (-R)..(-M), g t‖ + ‖∫ t in M..R, g t‖ := norm_add_le _ _
      _ ≤ Real.exp (-(a * M ^ 2 / 2)) / (a * M) + Real.exp (-(a * M ^ 2 / 2)) / (a * M) :=
          add_le_add hneg_tail hpos_tail
      _ = 2 * Real.exp (-(a * M ^ 2 / 2)) / (a * M) := by ring
  have hdiff_le : ‖(∫ t in (-M)..M, g t) - (∫ t : ℝ, g t)‖ ≤ 2 * Real.exp (-(a * M ^ 2 / 2)) / (a * M) :=
    le_of_tendsto hnorm_tend hbd_R
  calc (2 * Real.pi)⁻¹ * ‖(∫ t in (-M)..M, g t) - (∫ t : ℝ, g t)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.exp (-(a * M ^ 2 / 2)) / (a * M)) :=
        mul_le_mul_of_nonneg_left hdiff_le (by positivity)
    _ = Real.exp (-(a * M ^ 2 / 2)) / (Real.pi * a * M) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi, ha.ne', hM.ne']

/-! ## 2. Block-by-block tilted characteristic function `blockWCF` and factorization -/

/-- Complex tilted characteristic function of block `i` under normalized Taylor weight `W_i / Z_i`. -/
noncomputable def blockWCF (E : ShortEllipticCurve) (B : Finset ℕ) (X u lam : ℝ)
    (r : Fin 2) (j i : ℕ) (τ : ℝ) : ℂ :=
  let S := primeBlock B X i
  ∑ a : S → Fin 3,
    ((∏ p : S, probR E r p.1 (val3 (a p))) *
      blockWNorm E B X u lam r j i (extAssign S a) : ℂ) *
      Complex.exp (Complex.I * (τ : ℂ) * (blockS E B X lam j i (extAssign S a) : ℂ))

private lemma continuous_blockWCF (E : ShortEllipticCurve) (B : Finset ℕ) (X u lam : ℝ)
    (r : Fin 2) (j i : ℕ) : Continuous (blockWCF E B X u lam r j i) := by
  unfold blockWCF
  exact continuous_finset_sum _ fun a _ =>
    continuous_const.mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))

/-- Complex independent expectation of `f` on `S`. -/
noncomputable def indepExpC (E : ShortEllipticCurve) (r : Fin 2) (S : Finset ℕ)
    (f : (S → Fin 3) → ℂ) : ℂ :=
  ∑ a : S → Fin 3, ((∏ p : S, probR E r p.1 (val3 (a p)) : ℝ) : ℂ) * f a

/-- Complex factorization of `indepExpC` across a disjoint union `S₁ ∪ S₂`. -/
lemma indepExpC_union_disjoint (E : ShortEllipticCurve) (r : Fin 2)
    {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂)
    (f : (S₁ → Fin 3) → ℂ) (g : (S₂ → Fin 3) → ℂ) :
    indepExpC E r (S₁ ∪ S₂) (fun a =>
      f (fun p => a ⟨p.1, Finset.mem_union_left S₂ p.2⟩) *
      g (fun p => a ⟨p.1, Finset.mem_union_right S₁ p.2⟩)) =
      indepExpC E r S₁ f * indepExpC E r S₂ g := by
  let e : ((S₁ ∪ S₂ : Finset ℕ) → Fin 3) ≃ (S₁ → Fin 3) × (S₂ → Fin 3) :=
    { toFun := fun a =>
        (fun p => a ⟨p.1, Finset.mem_union_left S₂ p.2⟩,
         fun p => a ⟨p.1, Finset.mem_union_right S₁ p.2⟩)
      invFun := fun fg p =>
        if h1 : p.1 ∈ S₁ then fg.1 ⟨p.1, h1⟩
        else fg.2 ⟨p.1, (Finset.mem_union.mp p.2).resolve_left h1⟩
      left_inv := fun a => by
        funext ⟨p, hp⟩; by_cases h1 : p ∈ S₁ <;> simp [h1]
      right_inv := fun ⟨f1, g1⟩ => by
        ext ⟨p, hp⟩
        · simp [hp]
        · have hnot : p ∉ S₁ := Finset.disjoint_right.mp hdisj hp; simp [hnot] }
  unfold indepExpC
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a1 _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a2 _
  have hprod :
      ∏ p : (S₁ ∪ S₂ : Finset ℕ), probR E r p.1 (val3 (e.symm (a1, a2) p)) =
        (∏ p : S₁, probR E r p.1 (val3 (a1 p))) *
        (∏ p : S₂, probR E r p.1 (val3 (a2 p))) := by
    let w : ℕ → ℝ := fun p =>
      if h1 : p ∈ S₁ then probR E r p (val3 (a1 ⟨p, h1⟩))
      else if h2 : p ∈ S₂ then probR E r p (val3 (a2 ⟨p, h2⟩))
      else 1
    have hL : ∏ p : (S₁ ∪ S₂ : Finset ℕ), probR E r p.1 (val3 (e.symm (a1, a2) p)) = ∏ p ∈ S₁ ∪ S₂, w p := by
      rw [← Finset.prod_attach (S₁ ∪ S₂) w]
      apply Finset.prod_congr rfl; intro ⟨p, hp⟩ _
      dsimp only [e, w]
      by_cases h1 : p ∈ S₁
      · simp [h1]
      · have h2 : p ∈ S₂ := (Finset.mem_union.mp hp).resolve_left h1; simp [h1, h2]
    have hR1 : ∏ p : S₁, probR E r p.1 (val3 (a1 p)) = ∏ p ∈ S₁, w p := by
      rw [← Finset.prod_attach S₁ w]; apply Finset.prod_congr rfl; intro ⟨p, hp⟩ _; simp [w, hp]
    have hR2 : ∏ p : S₂, probR E r p.1 (val3 (a2 p)) = ∏ p ∈ S₂, w p := by
      rw [← Finset.prod_attach S₂ w]; apply Finset.prod_congr rfl; intro ⟨p, hp⟩ _
      have hnot : p ∉ S₁ := Finset.disjoint_right.mp hdisj hp; simp [w, hnot, hp]
    rw [hL, hR1, hR2, Finset.prod_union hdisj]
  have hf1 : (fun p : S₁ => e.symm (a1, a2) ⟨p.1, Finset.mem_union_left S₂ p.2⟩) = a1 := by
    funext ⟨p, hp⟩; simp [e, hp]
  have hg1 : (fun p : S₂ => e.symm (a1, a2) ⟨p.1, Finset.mem_union_right S₁ p.2⟩) = a2 := by
    funext ⟨p, hp⟩; have hnot : p ∉ S₁ := Finset.disjoint_right.mp hdisj hp; simp [e, hnot]
  dsimp only; rw [hprod, Complex.ofReal_mul, hf1, hg1]; ring

/-- Block functions depend only on coordinates in `primeBlock B X i`. -/
lemma blockS_congr_block (E : ShortEllipticCurve) (B : Finset ℕ) (X lam : ℝ) (j i : ℕ)
    {χ₁ χ₂ : ℕ → ℤ} (h : ∀ p ∈ primeBlock B X i, χ₁ p = χ₂ p) :
    blockS E B X lam j i χ₁ = blockS E B X lam j i χ₂ := by
  unfold blockS blockP blockD
  congr 1
  · apply Finset.sum_congr rfl; intro p hp; rw [h p hp]
  · congr 1; apply Finset.sum_congr rfl; intro p hp; rw [h p hp]

lemma blockWNorm_congr_block (E : ShortEllipticCurve) (B : Finset ℕ) (X u lam : ℝ)
    (r : Fin 2) (j i : ℕ) {χ₁ χ₂ : ℕ → ℤ} (h : ∀ p ∈ primeBlock B X i, χ₁ p = χ₂ p) :
    blockWNorm E B X u lam r j i χ₁ = blockWNorm E B X u lam r j i χ₂ := by
  unfold blockWNorm blockW
  have hP : blockP E B X j i χ₁ = blockP E B X j i χ₂ := by
    unfold blockP; apply Finset.sum_congr rfl; intro p hp; rw [h p hp]
  have hD : blockD E B X i χ₁ = blockD E B X i χ₂ := by
    unfold blockD; apply Finset.sum_congr rfl; intro p hp; rw [h p hp]
  rw [hP, hD]

/-- Factorization of the prefix tilted characteristic function across blocks `1, ..., n`. -/
lemma prefixWCF_eq_prod (E : ShortEllipticCurve) (B : Finset ℕ)
    {X : ℝ} (hX : 16 ≤ X) (hH : 240 ≤ logLog X) (u lam : ℝ) (r : Fin 2) (j n : ℕ) (τ : ℝ) :
    let S := (Finset.Icc 1 n).biUnion (primeBlock B X)
    indepExpC E r S (fun a =>
      (prefixWNorm E B X u lam r j n (extAssign S a) : ℂ) *
        Complex.exp (Complex.I * (τ : ℂ) * (prefixS E B X lam j n (extAssign S a) : ℂ))) =
      ∏ i ∈ Finset.Icc 1 n, blockWCF E B X u lam r j i τ := by
  induction n with
  | zero =>
      have hemp : (Finset.Icc 1 0).biUnion (primeBlock B X) = ∅ := by
        simp [Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0))]
      dsimp only
      rw [hemp, Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0)), Finset.prod_empty]
      unfold indepExpC prefixWNorm prefixS
      simp only [Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0)), Finset.prod_empty,
        Finset.sum_empty, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      have hprod1 : ∀ x : (∅ : Finset ℕ) → Fin 3,
          (∏ p : (∅ : Finset ℕ), probR E r p.1 (val3 (x p))) = 1 :=
        fun _ => Finset.prod_eq_one fun p _ => False.elim (Finset.notMem_empty p.1 p.2)
      simp only [hprod1, Complex.ofReal_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_coe, Finset.card_empty, pow_zero, one_smul]
  | succ m ih =>
      dsimp only at ih ⊢
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      let S₁ := (Finset.Icc 1 m).biUnion (primeBlock B X)
      let S₂ := primeBlock B X (m + 1)
      have hS_eq : (Finset.Icc 1 (m + 1)).biUnion (primeBlock B X) = S₁ ∪ S₂ := by
        rw [hIcc, Finset.biUnion_insert, Finset.union_comm]
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        obtain ⟨k, hk, hpk⟩ := Finset.mem_biUnion.mp hp1
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkne : k ≠ m + 1 := by have := (Finset.mem_Icc.mp hk).2; omega
        exact Finset.disjoint_left.mp (primeBlock_disjoint B hX hk1 (by omega) hkne) hpk hp2
      conv_rhs => rw [hIcc, Finset.prod_insert hnotmem, mul_comm, ← ih]
      rw [hS_eq]
      -- Rewrite LHS via S₁ ∪ S₂ and indepExpC_union_disjoint!
      have hLHS_congr :
          indepExpC E r (S₁ ∪ S₂) (fun a =>
            (prefixWNorm E B X u lam r j (m + 1) (extAssign (S₁ ∪ S₂) a) : ℂ) *
              Complex.exp (Complex.I * (τ : ℂ) *
                (prefixS E B X lam j (m + 1) (extAssign (S₁ ∪ S₂) a) : ℂ))) =
          indepExpC E r (S₁ ∪ S₂) (fun a =>
            ((prefixWNorm E B X u lam r j m (extAssign S₁ (fun p => a ⟨p.1, Finset.mem_union_left S₂ p.2⟩)) : ℂ) *
              Complex.exp (Complex.I * (τ : ℂ) *
                (prefixS E B X lam j m (extAssign S₁ (fun p => a ⟨p.1, Finset.mem_union_left S₂ p.2⟩)) : ℂ))) *
            ((blockWNorm E B X u lam r j (m + 1) (extAssign S₂ (fun p => a ⟨p.1, Finset.mem_union_right S₁ p.2⟩)) : ℂ) *
              Complex.exp (Complex.I * (τ : ℂ) *
                (blockS E B X lam j (m + 1) (extAssign S₂ (fun p => a ⟨p.1, Finset.mem_union_right S₁ p.2⟩)) : ℂ)))) := by
        unfold indepExpC
        apply Finset.sum_congr rfl; intro a _
        congr 1
        dsimp only
        have hW : prefixWNorm E B X u lam r j (m + 1) (extAssign (S₁ ∪ S₂) a) =
            prefixWNorm E B X u lam r j m (extAssign S₁ (fun p => a ⟨p.1, Finset.mem_union_left S₂ p.2⟩)) *
            blockWNorm E B X u lam r j (m + 1) (extAssign S₂ (fun p => a ⟨p.1, Finset.mem_union_right S₁ p.2⟩)) := by
          unfold prefixWNorm
          rw [hIcc, Finset.prod_insert hnotmem, mul_comm]
          congr 1
          · apply Finset.prod_congr rfl; intro k hk
            apply blockWNorm_congr_block; intro p hp
            have hp1 : p ∈ S₁ := Finset.mem_biUnion.mpr ⟨k, hk, hp⟩
            unfold extAssign
            rw [dif_pos (Finset.mem_union_left S₂ hp1), dif_pos hp1]
          · apply blockWNorm_congr_block; intro p hp
            unfold extAssign
            rw [dif_pos (Finset.mem_union_right S₁ hp), dif_pos hp]
        have hS : prefixS E B X lam j (m + 1) (extAssign (S₁ ∪ S₂) a) =
            prefixS E B X lam j m (extAssign S₁ (fun p => a ⟨p.1, Finset.mem_union_left S₂ p.2⟩)) +
            blockS E B X lam j (m + 1) (extAssign S₂ (fun p => a ⟨p.1, Finset.mem_union_right S₁ p.2⟩)) := by
          unfold prefixS
          rw [hIcc, Finset.sum_insert hnotmem, add_comm]
          congr 1
          · apply Finset.sum_congr rfl; intro k hk
            apply blockS_congr_block; intro p hp
            have hp1 : p ∈ S₁ := Finset.mem_biUnion.mpr ⟨k, hk, hp⟩
            unfold extAssign
            rw [dif_pos (Finset.mem_union_left S₂ hp1), dif_pos hp1]
          · apply blockS_congr_block; intro p hp
            unfold extAssign
            rw [dif_pos (Finset.mem_union_right S₁ hp), dif_pos hp]
        rw [hW, hS, Complex.ofReal_mul, Complex.ofReal_add, mul_add, Complex.exp_add]; ring
      rw [hLHS_congr, indepExpC_union_disjoint E r hdisj
        (f := fun a1 => (prefixWNorm E B X u lam r j m (extAssign S₁ a1) : ℂ) *
          Complex.exp (Complex.I * (τ : ℂ) * (prefixS E B X lam j m (extAssign S₁ a1) : ℂ)))
        (g := fun a2 => (blockWNorm E B X u lam r j (m + 1) (extAssign S₂ a2) : ℂ) *
          Complex.exp (Complex.I * (τ : ℂ) * (blockS E B X lam j (m + 1) (extAssign S₂ a2) : ℂ)))]
      congr 1
      unfold indepExpC blockWCF
      apply Finset.sum_congr rfl; intro a _
      rw [mul_assoc]

/-- `‖blockWCF E B X u lam r j i τ‖ ≤ 1` for every block `i` and frequency `τ`. -/
lemma norm_blockWCF_le_one (E : ShortEllipticCurve) (B : Finset ℕ) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (X u lam : ℝ) (r : Fin 2) (j i : ℕ) (τ : ℝ) :
    ‖blockWCF E B X u lam r j i τ‖ ≤ 1 := by
  let S := primeBlock B X i
  have hS_gd : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp => primeBlock_good h2B hhasse hp
  have hZ_pos := blockZ_pos E B h2B hhasse X u lam r j i
  unfold blockWCF
  calc ‖∑ a : S → Fin 3, _‖
      ≤ ∑ a : S → Fin 3, ‖((∏ p : S, probR E r p.1 (val3 (a p))) *
          blockWNorm E B X u lam r j i (extAssign S a) : ℂ) *
          Complex.exp (Complex.I * (τ : ℂ) * (blockS E B X lam j i (extAssign S a) : ℂ))‖ :=
        norm_sum_le _ _
    _ = ∑ a : S → Fin 3, (∏ p : S, probR E r p.1 (val3 (a p))) *
          blockWNorm E B X u lam r j i (extAssign S a) := by
        apply Finset.sum_congr rfl; intro a _
        have hnn : 0 ≤ (∏ p : S, probR E r p.1 (val3 (a p))) *
            blockWNorm E B X u lam r j i (extAssign S a) :=
          mul_nonneg (Finset.prod_nonneg fun p _ => probR_nonneg E r (hS_gd p.1 p.2).1 (hS_gd p.1 p.2).2 _)
            (div_nonneg (blockW_pos E B X u lam r j i _).le hZ_pos.le)
        have hph : ‖Complex.exp (Complex.I * (τ : ℂ) * (blockS E B X lam j i (extAssign S a) : ℂ))‖ = 1 := by
          have hrew : Complex.I * (τ : ℂ) * (blockS E B X lam j i (extAssign S a) : ℂ) =
              ((τ * blockS E B X lam j i (extAssign S a) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hrew, Complex.norm_exp_ofReal_mul_I]
        rw [← Complex.ofReal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn, hph, mul_one]
    _ = 1 := by
        unfold blockWNorm
        have hrew : ∀ a : S → Fin 3,
            (∏ p : S, probR E r p.1 (val3 (a p))) * (blockW E B X u lam r j i (extAssign S a) / blockZ E B X u lam r j i) =
            ((∏ p : S, probR E r p.1 (val3 (a p))) * blockW E B X u lam r j i (extAssign S a)) / blockZ E B X u lam r j i :=
          fun a => by ring
        simp_rw [hrew, ← Finset.sum_div]
        exact div_self hZ_pos.ne'

/-- Distance between `blockWCF` and the exponentially tilted block CF `∏_{p ∈ B_i} tiltCF_single`. -/
lemma norm_blockWCF_sub_expCF_le (E : ShortEllipticCurve) (B : Finset ℕ) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (X u lam : ℝ) (r : Fin 2) (j i : ℕ) (τ : ℝ) :
    ‖blockWCF E B X u lam r j i τ - ∏ p ∈ primeBlock B X i, tiltCF_single E lam (blockX X j) u r p τ‖ ≤
      indepExp E r (primeBlock B X i) (fun assign =>
        let χ := extAssign (primeBlock B X i) assign
        |blockWNorm E B X u lam r j i χ -
          Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ) /
            blockZExp E B X u lam r j i|) := by
  let S := primeBlock B X i
  have hS_gd : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp => primeBlock_good h2B hhasse hp
  rw [← blockExpCF_eq_prod E B X u lam r j i τ]
  unfold blockWCF indepExp
  rw [← Finset.sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  apply Finset.sum_le_sum; intro a _
  set pr : ℝ := ∏ p : S, probR E r p.1 (val3 (a p))
  set w1 : ℝ := blockWNorm E B X u lam r j i (extAssign S a)
  set w2 : ℝ := Real.exp (u * blockS E B X lam j i (extAssign S a) -
    (r.1 : ℝ) * blockP E B X j i (extAssign S a)) / blockZExp E B X u lam r j i
  set ph : ℂ := Complex.exp (Complex.I * (τ : ℂ) * (blockS E B X lam j i (extAssign S a) : ℂ))
  have hph : ‖ph‖ = 1 := by
    dsimp only [ph]
    have hrew : Complex.I * (τ : ℂ) * (blockS E B X lam j i (extAssign S a) : ℂ) =
        ((τ * blockS E B X lam j i (extAssign S a) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  have hpr_nn : 0 ≤ pr := Finset.prod_nonneg fun p _ => probR_nonneg E r (hS_gd p.1 p.2).1 (hS_gd p.1 p.2).2 _
  have hsub_eq : ((pr : ℂ) * (w1 : ℂ)) * ph - ((pr : ℂ) * (w2 : ℂ)) * ph = ((pr * (w1 - w2) : ℝ) : ℂ) * ph := by
    push_cast; ring
  dsimp only
  rw [← Complex.ofReal_div]
  change ‖((pr : ℂ) * (w1 : ℂ)) * ph - ((pr : ℂ) * (w2 : ℂ)) * ph‖ ≤ pr * |w1 - w2|
  rw [hsub_eq, norm_mul, hph, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpr_nn]

/-- For any block `i`, `‖blockWCF ... i τ - 1‖ ≤ |τ| * E_r[W_i/Z_i * exp(|P_i| + D_i)]`. -/
lemma norm_blockWCF_sub_one_le (E : ShortEllipticCurve) (B : Finset ℕ) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    {X u lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (r : Fin 2) (j i : ℕ) (τ : ℝ) :
    ‖blockWCF E B X u lam r j i τ - 1‖ ≤
      |τ| * indepExp E r (primeBlock B X i) (fun assign =>
        let χ := extAssign (primeBlock B X i) assign
        blockWNorm E B X u lam r j i χ *
          Real.exp (|blockP E B X j i χ| + blockD E B X i χ)) := by
  let S := primeBlock B X i
  have hS_gd : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp => primeBlock_good h2B hhasse hp
  have hZ_pos := blockZ_pos E B h2B hhasse X u lam r j i
  have hone : (1 : ℂ) = ∑ a : S → Fin 3,
      ((∏ p : S, probR E r p.1 (val3 (a p))) * blockWNorm E B X u lam r j i (extAssign S a) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]
    rw [← Complex.ofReal_sum]
    have h1 : ∑ a : S → Fin 3, (∏ p : S, probR E r p.1 (val3 (a p))) *
        blockWNorm E B X u lam r j i (extAssign S a) = 1 := by
      unfold blockWNorm
      have hrew : ∀ a : S → Fin 3,
          (∏ p : S, probR E r p.1 (val3 (a p))) * (blockW E B X u lam r j i (extAssign S a) / blockZ E B X u lam r j i) =
          ((∏ p : S, probR E r p.1 (val3 (a p))) * blockW E B X u lam r j i (extAssign S a)) / blockZ E B X u lam r j i :=
        fun a => by ring
      simp_rw [hrew, ← Finset.sum_div]; exact div_self hZ_pos.ne'
    rw [h1, Complex.ofReal_one]
  unfold blockWCF
  conv_lhs => arg 1; arg 2; rw [hone]
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ a : S → Fin 3, _‖
      ≤ ∑ a : S → Fin 3, ‖((∏ p : S, probR E r p.1 (val3 (a p))) *
            blockWNorm E B X u lam r j i (extAssign S a) : ℂ) *
            (Complex.exp (Complex.I * (τ : ℂ) * (blockS E B X lam j i (extAssign S a) : ℂ)) - 1)‖ := by
        have h1 := norm_sum_le (Finset.univ : Finset (S → Fin 3))
          (fun a => ((∏ p : S, probR E r p.1 (val3 (a p))) *
            blockWNorm E B X u lam r j i (extAssign S a) : ℂ) *
            Complex.exp (Complex.I * (τ : ℂ) * (blockS E B X lam j i (extAssign S a) : ℂ)) -
            ((∏ p : S, probR E r p.1 (val3 (a p))) *
            blockWNorm E B X u lam r j i (extAssign S a) : ℂ))
        refine le_trans h1 (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
        congr 1; ring
    _ ≤ ∑ a : S → Fin 3, (∏ p : S, probR E r p.1 (val3 (a p))) *
          blockWNorm E B X u lam r j i (extAssign S a) *
          (|τ| * Real.exp (|blockP E B X j i (extAssign S a)| + blockD E B X i (extAssign S a))) := by
        apply Finset.sum_le_sum; intro a _
        have hnn : 0 ≤ (∏ p : S, probR E r p.1 (val3 (a p))) *
            blockWNorm E B X u lam r j i (extAssign S a) :=
          mul_nonneg (Finset.prod_nonneg fun p _ => probR_nonneg E r (hS_gd p.1 p.2).1 (hS_gd p.1 p.2).2 _)
            (div_nonneg (blockW_pos E B X u lam r j i _).le hZ_pos.le)
        rw [← Complex.ofReal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
        apply mul_le_mul_of_nonneg_left _ hnn
        have hrem0 : ‖Complex.exp (Complex.I * (τ : ℂ) * (blockS E B X lam j i (extAssign S a) : ℂ)) - 1‖ ≤
            |τ * blockS E B X lam j i (extAssign S a)| := by
          have h := norm_cexp_sub_taylorPolyC_I_le 0 (τ * blockS E B X lam j i (extAssign S a))
          have hrew : Complex.I * (τ : ℂ) * (blockS E B X lam j i (extAssign S a) : ℂ) =
              Complex.I * ((τ * blockS E B X lam j i (extAssign S a) : ℝ) : ℂ) := by push_cast; ring
          rw [hrew]; simpa [taylorPolyC, Nat.factorial] using h
        rw [abs_mul] at hrem0
        have hχ : ∀ p : ℕ, extAssign S a p = 0 ∨ extAssign S a p = 1 ∨ extAssign S a p = -1 := fun p => by
          unfold extAssign; split_ifs with hp
          · generalize a ⟨p, hp⟩ = v
            fin_cases v <;> simp [val3]
          · exact Or.inl rfl
        have hDnn := blockD_nonneg E B hcp X i (extAssign S a) hχ
        have hS_le : |blockS E B X lam j i (extAssign S a)| ≤
            Real.exp (|blockP E B X j i (extAssign S a)| + blockD E B X i (extAssign S a)) := by
          unfold blockS
          have h1 : |blockP E B X j i (extAssign S a) - lam * blockD E B X i (extAssign S a)| ≤
              |blockP E B X j i (extAssign S a)| + blockD E B X i (extAssign S a) := by
            have := abs_sub (blockP E B X j i (extAssign S a)) (lam * blockD E B X i (extAssign S a))
            rw [abs_mul, abs_of_nonneg hlam0, abs_of_nonneg hDnn] at this
            nlinarith
          linarith [Real.add_one_le_exp (|blockP E B X j i (extAssign S a)| + blockD E B X i (extAssign S a))]
        exact le_trans hrem0 (mul_le_mul_of_nonneg_left hS_le (abs_nonneg τ))
    _ = |τ| * indepExp E r S (fun assign =>
          let χ := extAssign S assign
          blockWNorm E B X u lam r j i χ * Real.exp (|blockP E B X j i χ| + blockD E B X i χ)) := by
        unfold indepExp; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring

/-- Exact Fourier inversion for a prefix independent expectation:
`(E_r[W^{[n]} F(S^{[n]} - y)] : ℂ) = (2 π)⁻¹ ∫_{-T}^T h(τ) e^{-i τ y} (∏_{i=1}^n blockWCF_i(τ)) dτ`. -/
lemma prefix_fourier_inversion (E : ShortEllipticCurve) (B : Finset ℕ)
    {X : ℝ} (hX : 16 ≤ X) (hH : 240 ≤ logLog X) (u lam : ℝ) (r : Fin 2) (j n : ℕ) (y : ℝ)
    {T : ℝ} (hT : 0 < T) (F : ℝ → ℝ) (h : ℝ → ℂ)
    (hh_cont : ContinuousOn h (Set.uIcc (-T) T))
    (hF_four : ∀ x : ℝ, (F x : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ τ in (-T)..T, h τ * Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ))) :
    let S := (Finset.Icc 1 n).biUnion (primeBlock B X)
    ((indepExp E r S (fun a =>
        let χ := extAssign S a
        prefixWNorm E B X u lam r j n χ * F (prefixS E B X lam j n χ - y)) : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ τ in (-T)..T, h τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
          ∏ i ∈ Finset.Icc 1 n, blockWCF E B X u lam r j i τ := by
  intro S
  unfold indepExp
  rw [Complex.ofReal_sum]
  have hterm : ∀ a : S → Fin 3,
      (((∏ p : S, probR E r p.1 (val3 (a p))) *
        (prefixWNorm E B X u lam r j n (extAssign S a) *
          F (prefixS E B X lam j n (extAssign S a) - y)) : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ τ in (-T)..T,
          h τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
            (((∏ p : S, probR E r p.1 (val3 (a p))) : ℂ) *
              ((prefixWNorm E B X u lam r j n (extAssign S a) : ℂ) *
                Complex.exp (Complex.I * (τ : ℂ) * (prefixS E B X lam j n (extAssign S a) : ℂ)))) := by
    intro a
    rw [Complex.ofReal_mul, Complex.ofReal_mul, hF_four]
    have hrearr :
        ((∏ p : S, probR E r p.1 (val3 (a p)) : ℝ) : ℂ) *
          ((prefixWNorm E B X u lam r j n (extAssign S a) : ℂ) *
            ((2 * (Real.pi : ℂ))⁻¹ *
              ∫ τ in (-T)..T, h τ * Complex.exp (Complex.I * (τ : ℂ) * ((prefixS E B X lam j n (extAssign S a) - y : ℝ) : ℂ)))) =
        (2 * (Real.pi : ℂ))⁻¹ *
          ((((∏ p : S, probR E r p.1 (val3 (a p)) : ℝ) : ℂ) *
            (prefixWNorm E B X u lam r j n (extAssign S a) : ℂ)) *
            ∫ τ in (-T)..T, h τ * Complex.exp (Complex.I * (τ : ℂ) * ((prefixS E B X lam j n (extAssign S a) - y : ℝ) : ℂ))) := by
      ring
    rw [hrearr, ← intervalIntegral.integral_const_mul]
    congr 1; apply intervalIntegral.integral_congr; intro τ _
    dsimp only
    have hexp : Complex.exp (Complex.I * (τ : ℂ) * ((prefixS E B X lam j n (extAssign S a) - y : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
        Complex.exp (Complex.I * (τ : ℂ) * (prefixS E B X lam j n (extAssign S a) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp, ← Complex.ofReal_prod]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  rw [← intervalIntegral.integral_finset_sum]
  · apply intervalIntegral.integral_congr; intro τ _
    dsimp only
    rw [← Finset.mul_sum]
    congr 1
    simpa [indepExpC] using prefixWCF_eq_prod E B hX hH u lam r j n τ
  · intro a _
    have hc : ContinuousOn (fun τ : ℝ =>
        h τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
          (((∏ p : S, probR E r p.1 (val3 (a p))) : ℂ) *
            ((prefixWNorm E B X u lam r j n (extAssign S a) : ℂ) *
              Complex.exp (Complex.I * (τ : ℂ) * (prefixS E B X lam j n (extAssign S a) : ℂ)))))
        (Set.uIcc (-T) T) :=
      (hh_cont.mul (by fun_prop : Continuous fun τ : ℝ => Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ))).continuousOn).mul
        (continuousOn_const.mul (continuousOn_const.mul
          (by fun_prop : Continuous fun τ : ℝ =>
            Complex.exp (Complex.I * (τ : ℂ) * (prefixS E B X lam j n (extAssign S a) : ℂ))).continuousOn))
    exact hc.intervalIntegrable

/-! ## 3. Full proof of Lemma 4.1 (`lem:independent`) -/

/-- Upper bound `blockJ H δ ≤ 1 + 6 * log H` for `H ≥ 240` and `0 < δ ≤ 1/4`. -/
lemma blockJ_le_log {H δ : ℝ} (hH : 240 ≤ H) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    (blockJ H δ : ℝ) ≤ 1 + 6 * Real.log H := by
  by_cases hJ0 : blockJ H δ = 0
  · rw [hJ0]; simp; have : 0 ≤ Real.log H := Real.log_nonneg (by linarith); linarith
  · have hJ1 : 1 ≤ blockJ H δ := Nat.one_le_iff_ne_zero.mpr hJ0
    have h1 : blockTheta H (blockJ H δ) ≤ δ := blockTheta_blockJ_le (by linarith) hδ0 hJ1
    unfold blockTheta at h1
    have hpow : (2 : ℝ) ^ (blockJ H δ - 1) ≤ H ^ 4 := by
      have hH4 : 0 < H ^ 4 := by positivity
      have heq : (2 : ℝ) ^ (blockJ H δ - 1) * H ^ (-(4 : ℤ)) = (2 : ℝ) ^ (blockJ H δ - 1) / H ^ 4 := by
        rw [zpow_neg, ← div_eq_mul_inv]; norm_cast
      rw [heq, div_le_iff₀ hH4] at h1
      nlinarith
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hsub : ((blockJ H δ - 1 : ℕ) : ℝ) = (blockJ H δ : ℝ) - 1 := by
      rw [Nat.cast_sub hJ1, Nat.cast_one]
    rw [hsub] at hlog
    push_cast at hlog
    have hlogH : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
    have hJ1_R : (0 : ℝ) ≤ (blockJ H δ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (blockJ H δ : ℝ) := by exact_mod_cast hJ1
      linarith
    nlinarith

private lemma continuous_bumpHat : Continuous bumpHat := by
  unfold bumpHat
  have hk : Continuous bumpKernel := continuous_iff_continuousAt.mpr fun τ =>
    (hasDerivAt_bumpKernel τ).continuousAt
  exact Complex.continuous_ofReal.comp (continuous_const.mul hk)

private lemma norm_bumpHat_le_16pi {τ : ℝ} (hτ : |τ| ≤ 1) : ‖bumpHat τ‖ ≤ 16 * Real.pi := by
  unfold bumpHat bumpKernel
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 8 * Real.pi)]
  have h1m : |(1 - |τ|)| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith [abs_nonneg τ]
  have t1 : |(1 - |τ|) * Real.cos (Real.pi * τ)| ≤ 1 := by
    rw [abs_mul]; calc _ ≤ 1 * 1 := mul_le_mul h1m (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  have t2 : |Real.sin (Real.pi * |τ|) / Real.pi| ≤ 1 := by
    rw [abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
    linarith [Real.abs_sin_le_one (Real.pi * |τ|), Real.pi_gt_three]
  have hker : |(1 - |τ|) * Real.cos (Real.pi * τ) + Real.sin (Real.pi * |τ|) / Real.pi| ≤ 2 :=
    le_trans (abs_add_le _ _) (by linarith)
  nlinarith [Real.pi_pos]

private lemma integral_split_three {f : ℝ → ℂ} {A M : ℝ} (hM : 0 ≤ M) (hMA : M ≤ A)
    (hf : ContinuousOn f (Set.uIcc (-A) A)) :
    ∫ t in (-A)..A, f t =
      (∫ t in (-A)..(-M), f t) + (∫ t in (-M)..M, f t) + (∫ t in M..A, f t) := by
  have hsub1 : Set.uIcc (-A) (-M) ⊆ Set.uIcc (-A) A := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_right (by linarith)
  have hsub2 : Set.uIcc (-M) M ⊆ Set.uIcc (-A) A := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc (by linarith) hMA
  have hsub3 : Set.uIcc M A ⊆ Set.uIcc (-A) A := by
    rw [Set.uIcc_of_le hMA, Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_left (by linarith)
  have hsub12 : Set.uIcc (-A) M ⊆ Set.uIcc (-A) A := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_right hMA
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hf.mono hsub1).intervalIntegrable (hf.mono hsub2).intervalIntegrable
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hf.mono hsub12).intervalIntegrable (hf.mono hsub3).intervalIntegrable
  rw [← h1] at h2; exact h2.symm

private lemma integral_rescale_sqrt {g : ℝ → ℂ} {T s : ℝ} (hs : 0 < s) :
    ∫ τ in (-T)..T, g τ = (s : ℂ)⁻¹ * ∫ t in (-(T * s))..(T * s), g (t / s) := by
  have hc : s⁻¹ ≠ 0 := inv_ne_zero hs.ne'
  have hsub := intervalIntegral.integral_comp_mul_right (f := g) (a := -(T * s)) (b := T * s) hc
  have ha_eq : -(T * s) * s⁻¹ = -T := by field_simp [hs.ne']
  have hb_eq : T * s * s⁻¹ = T := by field_simp [hs.ne']
  rw [ha_eq, hb_eq, inv_inv, Complex.real_smul] at hsub
  have hdiv : (fun t : ℝ => g (t * s⁻¹)) = fun t : ℝ => g (t / s) := by funext t; simp [div_eq_mul_inv]
  rw [hdiv] at hsub
  have hmul := congrArg (fun z : ℂ => (s : ℂ)⁻¹ * z) hsub.symm
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hs.ne'), one_mul] at hmul
  exact hmul

private lemma log_div_sqrt_le_of_pow4 {H D ε : ℝ} (hH : 0 < H) (hD : 0 < D) (hε : 0 < ε)
    (hpow : (32 * D / ε) ^ 4 ≤ H) : Real.log H / Real.sqrt H ≤ ε / (8 * D) := by
  have hH14_ge : 32 * D / ε ≤ H ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1; exact h1
  have hlog_le : Real.log H ≤ 4 * H ^ (1 / 4 : ℝ) := by
    have h1 : Real.log (H ^ (1 / 4 : ℝ)) ≤ H ^ (1 / 4 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hH (1 / 4 : ℝ))]
    rw [Real.log_rpow hH] at h1; linarith
  have hsq_eq : Real.sqrt H = H ^ (1 / 4 : ℝ) * H ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hH]; norm_num
  have hH14_pos : 0 < H ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hH _
  calc Real.log H / Real.sqrt H
      ≤ (4 * H ^ (1 / 4 : ℝ)) / (H ^ (1 / 4 : ℝ) * H ^ (1 / 4 : ℝ)) := by
        rw [← hsq_eq]; exact div_le_div_of_nonneg_right hlog_le (Real.sqrt_pos.mpr hH).le
    _ = 4 / H ^ (1 / 4 : ℝ) := by field_simp [hH14_pos.ne']
    _ ≤ 4 / (32 * D / ε) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hH14_ge
    _ = ε / (8 * D) := by field_simp [hε.ne', hD.ne']; ring

set_option maxHeartbeats 1200000 in
/-- Full proof of **Lemma 4.1 (`lem:independent`)**. -/
theorem lem_4_1_independent_proof (E : ShortEllipticCurve) (B : Finset ℕ)
    (hB_prime : ∀ p ∈ B, p.Prime) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    (primes : PrimeSumCitedInput E B)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ (δ₀ cZ CZ CU : ℝ), 0 < δ₀ ∧ 0 < cZ ∧ cZ ≤ CZ ∧ 0 < CU ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
          ∀ u lam : ℝ, 0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
          ∀ r : Fin 2,
          let J := blockJ (logLog X) δ
          ∀ j n : ℕ, 1 ≤ n → n ≤ j → j ≤ J →
            (cZ * Real.exp (blockH X n * Psi E lam u) ≤
                ∏ i ∈ Finset.Icc 1 n, blockZ E B X u lam r j i ∧
             ∏ i ∈ Finset.Icc 1 n, blockZ E B X u lam r j i ≤
                CZ * Real.exp (blockH X n * Psi E lam u)) ∧
            (∀ y : ℝ,
              let S := (Finset.Icc 1 n).biUnion (primeBlock B X)
              indepExp E r S (fun assign =>
                let χ := extAssign S assign
                if |prefixS E B X lam j n χ - y| ≤ 1 then
                  prefixWNorm E B X u lam r j n χ
                else 0) ≤ CU / Real.sqrt (logLog X))) ∧
      (∀ A : ℝ, 0 < A → ∃ C_A : ℝ, 0 < C_A ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
          ∀ u lam : ℝ, 0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
          ∀ r : Fin 2,
          let J := blockJ (logLog X) δ
          ∀ j i : ℕ, 1 ≤ i → i ≤ j → j ≤ J →
            let S := primeBlock B X i
            let expMom : ℝ := indepExp E r S (fun assign =>
              let χ := extAssign S assign
              Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)))
            let tiltMom : ℝ := indepExp E r S (fun assign =>
              let χ := extAssign S assign
              blockWNorm E B X u lam r j i χ *
                Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)))
            if i = 1 then
              expMom ≤ Real.exp (C_A * logLog X) ∧ tiltMom ≤ Real.exp (C_A * logLog X)
            else
              expMom ≤ C_A ∧ tiltMom ≤ C_A) ∧
      (∀ (T C₁ ε : ℝ) (F : ℝ → ℝ) (h : ℝ → ℂ),
        0 < T → 0 < C₁ → 0 < ε →
        ContinuousOn h (Set.uIcc (-T) T) →
        (∀ x : ℝ, (F x : ℂ) =
          (2 * Real.pi : ℂ)⁻¹ * ∫ τ in (-T)..T, h τ * Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ))) →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
          ∀ u lam : ℝ, 0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
          ∀ r : Fin 2,
          let H := logLog X
          let J := blockJ H δ
          ∀ j n : ℕ, 1 ≤ n → n ≤ j → j ≤ J →
          ∀ y : ℝ, |y - blockH X n * PsiDeriv E lam u| ≤ C₁ * Real.sqrt H →
            let S := (Finset.Icc 1 n).biUnion (primeBlock B X)
            |indepExp E r S (fun assign =>
                let χ := extAssign S assign
                prefixWNorm E B X u lam r j n χ * F (prefixS E B X lam j n χ - y)) -
              ((h 0).re / Real.sqrt (2 * Real.pi * H * PsiDeriv2 E lam u)) *
                Real.exp (-((y - blockH X n * PsiDeriv E lam u) ^ 2) /
                  (2 * H * PsiDeriv2 E lam u))| ≤ ε / Real.sqrt H) := by
  obtain ⟨δ₀, cZ, CZ, hδ0_pos, hδ0_le14, hcZ_pos, hcZ_le, hpart1_L1, hpart2⟩ :=
    lem_4_1_parts_1_2 E B h2B hhasse hcp primes hK
  obtain ⟨C_cf1, hCcf1_pos, hdecay1⟩ := block1_expCF_decay E B h2B hhasse hcp primes hK (by norm_num : (0 : ℝ) < 1)
  obtain ⟨C_1mom, hC1m_pos, h1mom_all⟩ := hpart2 1 (by norm_num)
  obtain ⟨C_clt, hCclt_pos, hclt1⟩ := block1_expCF_clt E B h2B hhasse hcp primes hK
  -- δ-uniform constant CU for Part 3 using bumpF with frequencies in [-1, 1] and ‖bumpHat‖ ≤ 16 π there
  let CU : ℝ := 8 * C_cf1 * Real.sqrt (4 * Real.pi) + 400
  refine ⟨δ₀, cZ, CZ, CU, hδ0_pos, hcZ_pos, hcZ_le, by positivity, ?_, hpart2, ?_⟩
  · -- Parts 1 and 3 combined
    intro δ hδ_pos hδ_le
    obtain ⟨X₁, hX1_16, h1L1⟩ := hpart1_L1 δ hδ_pos hδ_le
    let X₀ : ℝ := max X₁ (Real.exp (Real.exp 240))
    refine ⟨X₀, le_trans hX1_16 (le_max_left _ _), ?_⟩
    intro X hX u lam hu0 huK hlam0 hlam1 r J j n hn hnj hjJ
    have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
    have hX16 : 16 ≤ X := le_trans hX1_16 hX1
    have hH240 : 240 ≤ logLog X := by
      have h1 : Real.exp (Real.exp 240) ≤ X := le_trans (le_max_right _ _) hX
      have h2 : Real.exp 240 ≤ Real.log X := by have := Real.log_le_log (Real.exp_pos _) h1; simpa using this
      have := Real.log_le_log (Real.exp_pos _) h2; simpa [logLog] using this
    obtain ⟨hZ_bd, hL1_bd⟩ := h1L1 X hX1 u lam hu0 huK hlam0 hlam1 r
    refine ⟨hZ_bd j n hn hnj hjJ, ?_⟩
    intro y S
    have hS_gd : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp => by
      obtain ⟨k, _, hpk⟩ := Finset.mem_biUnion.mp hp; exact primeBlock_good h2B hhasse hpk
    -- Dominate indicator by bumpF (from BandlimitedBump.lean!)
    have hdom : indepExp E r S (fun assign =>
        let χ := extAssign S assign
        if |prefixS E B X lam j n χ - y| ≤ 1 then prefixWNorm E B X u lam r j n χ else 0) ≤
        indepExp E r S (fun assign =>
          let χ := extAssign S assign
          prefixWNorm E B X u lam r j n χ * bumpF (prefixS E B X lam j n χ - y)) := by
      apply indepExp_mono E r S hS_gd; intro assign; dsimp only
      have hW_nn : 0 ≤ prefixWNorm E B X u lam r j n (extAssign S assign) :=
        Finset.prod_nonneg fun k _ => div_nonneg (blockW_pos E B X u lam r j k _).le
          (blockZ_pos E B h2B hhasse X u lam r j k).le
      split_ifs with hle
      · have h1 := one_le_bumpF_of_abs_le_one hle
        nlinarith
      · exact mul_nonneg hW_nn (bumpF_nonneg _)
    -- Apply prefix_fourier_inversion to bumpF / bumpHat on [-1, 1]
    have hfour := prefix_fourier_inversion E B hX16 hH240 u lam r j n y (by norm_num : (0 : ℝ) < 1)
      bumpF bumpHat (continuous_bumpHat.continuousOn) bumpF_fourier
    have hval_le_norm :
        indepExp E r S (fun assign =>
          let χ := extAssign S assign
          prefixWNorm E B X u lam r j n χ * bumpF (prefixS E B X lam j n χ - y)) ≤
        ‖((indepExp E r S (fun assign =>
          let χ := extAssign S assign
          prefixWNorm E B X u lam r j n χ * bumpF (prefixS E B X lam j n χ - y)) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    -- Bound the Fourier integral via ‖∏ blockWCF‖ ≤ ‖blockWCF_1‖ ≤ C_cf1 * exp(-H_1 τ² / 2) + 24 exp(-H³)
    have hH1_ge : logLog X / 2 ≤ blockH X 1 := by
      rw [blockH_eq hX16 le_rfl]
      unfold blockTheta; rw [Nat.sub_self, pow_zero, one_mul, Real.log_zpow]
      push_cast
      -- 4 * log H ≤ H / 2 for H ≥ 240: since log H = log(H/16) + log 16 ≤ H/16 + 4
      have hlogH : Real.log (logLog X) ≤ logLog X / 16 + 4 := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < logLog X / 16 by linarith)
        rw [Real.log_div (by linarith) (by norm_num)] at h1
        have h16 : Real.log 16 ≤ 4 := by
          have : (16 : ℝ) ≤ Real.exp 4 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 4
            simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
          simpa using Real.log_le_log (by norm_num) this
        linarith
      linarith
    have hm1_ge : (logLog X) ^ 3 ≤ (blockM (logLog X) 1 : ℝ) := blockM_one_ge (by linarith)
    have hprod_bd : ∀ τ : ℝ, |τ| ≤ 1 →
        ‖∏ i ∈ Finset.Icc 1 n, blockWCF E B X u lam r j i τ‖ ≤
          C_cf1 * Real.exp (-(logLog X / 2 * τ ^ 2 / 2)) + 24 * Real.exp (-((logLog X) ^ 3)) := by
      intro τ hτ
      have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
      have hsplit : ∏ i ∈ Finset.Icc 1 n, blockWCF E B X u lam r j i τ =
          blockWCF E B X u lam r j 1 τ * ∏ i ∈ (Finset.Icc 1 n).erase 1, blockWCF E B X u lam r j i τ :=
        (Finset.mul_prod_erase _ _ h1_mem).symm
      rw [hsplit, norm_mul]
      have hrest_le1 : ‖∏ i ∈ (Finset.Icc 1 n).erase 1, blockWCF E B X u lam r j i τ‖ ≤ 1 := by
        have hall : ∀ s : Finset ℕ, ‖∏ i ∈ s, blockWCF E B X u lam r j i τ‖ ≤ 1 := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              rw [Finset.prod_insert ha, norm_mul]
              exact mul_le_of_le_one_right (norm_nonneg _) ih |> le_trans <|
                norm_blockWCF_le_one E B h2B hhasse X u lam r j a τ
        exact hall _
      have hstep1 : ‖blockWCF E B X u lam r j 1 τ‖ *
          ‖∏ i ∈ (Finset.Icc 1 n).erase 1, blockWCF E B X u lam r j i τ‖ ≤
          ‖blockWCF E B X u lam r j 1 τ‖ := mul_le_of_le_one_right (norm_nonneg _) hrest_le1
      have htri : ‖blockWCF E B X u lam r j 1 τ‖ ≤
          ‖∏ p ∈ primeBlock B X 1, tiltCF_single E lam (blockX X j) u r p τ‖ +
          ‖blockWCF E B X u lam r j 1 τ - ∏ p ∈ primeBlock B X 1, tiltCF_single E lam (blockX X j) u r p τ‖ := by
        have := norm_add_le (∏ p ∈ primeBlock B X 1, tiltCF_single E lam (blockX X j) u r p τ)
          (blockWCF E B X u lam r j 1 τ - ∏ p ∈ primeBlock B X 1, tiltCF_single E lam (blockX X j) u r p τ)
        simpa using this
      have hdec := hdecay1 X u lam τ hX16 hH240 hu0 huK hlam0 hlam1 hτ r j (le_trans hn hnj)
      have hdec2 : C_cf1 * Real.exp (-(blockH X 1) * τ ^ 2 / 2) ≤
          C_cf1 * Real.exp (-(logLog X / 2 * τ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg τ])) hCcf1_pos.le
      have hL1 := le_trans (norm_blockWCF_sub_expCF_le E B h2B hhasse X u lam r j 1 τ)
        (hL1_bd j 1 le_rfl (le_trans hn hnj) hjJ)
      have hL1_2 : 24 * Real.exp (-(blockM (logLog X) 1 : ℝ)) ≤ 24 * Real.exp (-((logLog X) ^ 3)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      linarith
    have hint_bd :
        ‖(2 * (Real.pi : ℂ))⁻¹ *
          ∫ τ in (-1 : ℝ)..1, bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
            ∏ i ∈ Finset.Icc 1 n, blockWCF E B X u lam r j i τ‖ ≤
        CU / Real.sqrt (logLog X) := by
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      have hnorm_int :
          ‖∫ τ in (-1 : ℝ)..1, bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
            ∏ i ∈ Finset.Icc 1 n, blockWCF E B X u lam r j i τ‖ ≤
          ∫ τ in (-1 : ℝ)..1, (16 * Real.pi) *
            (C_cf1 * Real.exp (-(logLog X / 2 * τ ^ 2 / 2)) + 24 * Real.exp (-((logLog X) ^ 3))) := by
        calc _ ≤ ∫ τ in (-1 : ℝ)..1, ‖bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
              ∏ i ∈ Finset.Icc 1 n, blockWCF E B X u lam r j i τ‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by norm_num)
          _ ≤ ∫ τ in (-1 : ℝ)..1, (16 * Real.pi) *
              (C_cf1 * Real.exp (-(logLog X / 2 * τ ^ 2 / 2)) + 24 * Real.exp (-((logLog X) ^ 3))) := by
              have hc1 : Continuous fun τ : ℝ =>
                  ‖bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                    ∏ i ∈ Finset.Icc 1 n, blockWCF E B X u lam r j i τ‖ := by
                have hprod_c : Continuous fun τ : ℝ => ∏ i ∈ Finset.Icc 1 n, blockWCF E B X u lam r j i τ :=
                  continuous_finsetProd _ fun i _ => continuous_blockWCF E B X u lam r j i
                have hexp_c : Continuous fun τ : ℝ => Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) :=
                  Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
                exact ((continuous_bumpHat.mul hexp_c).mul hprod_c).norm
              have hc2 : Continuous fun τ : ℝ => (16 * Real.pi) *
                  (C_cf1 * Real.exp (-(logLog X / 2 * τ ^ 2 / 2)) + 24 * Real.exp (-((logLog X) ^ 3))) := by
                fun_prop
              apply intervalIntegral.integral_mono_on (by norm_num)
                (hc1.intervalIntegrable (-1) 1) (hc2.intervalIntegrable (-1) 1)
              intro τ hτ
              rw [norm_mul, norm_mul]
              have hph : ‖Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ))‖ = 1 := by
                have hrew : -Complex.I * (τ : ℂ) * (y : ℂ) = ((-(τ * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
                rw [hrew, Complex.norm_exp_ofReal_mul_I]
              rw [hph, mul_one]
              have hbh : ‖bumpHat τ‖ ≤ 16 * Real.pi :=
                norm_bumpHat_le_16pi (abs_le.mpr ⟨hτ.1, hτ.2⟩)
              exact mul_le_mul hbh (hprod_bd τ (abs_le.mpr ⟨hτ.1, hτ.2⟩)) (norm_nonneg _) (by positivity)
      have hgauss : ∫ τ in (-1 : ℝ)..1, Real.exp (-(logLog X / 2 * τ ^ 2 / 2)) ≤
          Real.sqrt (4 * Real.pi) / Real.sqrt (logLog X) := by
        have h1 := gaussian_interval_le_sqrt (a := logLog X / 2) (R := 1) (by linarith) (by norm_num)
        have h2 : Real.sqrt (2 * Real.pi / (logLog X / 2)) = Real.sqrt (4 * Real.pi) / Real.sqrt (logLog X) := by
          rw [show 2 * Real.pi / (logLog X / 2) = (4 * Real.pi) / logLog X by ring, Real.sqrt_div (by positivity)]
        rwa [h2] at h1
      have hint_eval :
          ∫ τ in (-1 : ℝ)..1, (16 * Real.pi) *
            (C_cf1 * Real.exp (-(logLog X / 2 * τ ^ 2 / 2)) + 24 * Real.exp (-((logLog X) ^ 3))) ≤
          (16 * Real.pi) * (C_cf1 * (Real.sqrt (4 * Real.pi) / Real.sqrt (logLog X)) +
            48 * Real.exp (-((logLog X) ^ 3))) := by
        rw [intervalIntegral.integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [intervalIntegral.integral_add
          ((by fun_prop : Continuous fun τ : ℝ => C_cf1 * Real.exp (-(logLog X / 2 * τ ^ 2 / 2))).intervalIntegrable (-1) 1)
          (intervalIntegrable_const),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [sub_neg_eq_add, smul_eq_mul]
        have h1 : C_cf1 * ∫ τ in (-1 : ℝ)..1, Real.exp (-(logLog X / 2 * τ ^ 2 / 2)) ≤
            C_cf1 * (Real.sqrt (4 * Real.pi) / Real.sqrt (logLog X)) :=
          mul_le_mul_of_nonneg_left hgauss hCcf1_pos.le
        linarith
      have hexp3_le : 48 * Real.exp (-((logLog X) ^ 3)) ≤ 50 / Real.sqrt (logLog X) := by
        have hH_pos : 0 < logLog X := by linarith
        have hsq_le : Real.sqrt (logLog X) ≤ Real.exp ((logLog X) ^ 3) := by
          have h1 : Real.sqrt (logLog X) ≤ logLog X := by
            have := Real.mul_self_sqrt hH_pos.le
            have hsq1 : 1 ≤ Real.sqrt (logLog X) := by simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ logLog X by linarith)
            nlinarith
          have h2 : logLog X ≤ (logLog X) ^ 3 := by
            have hsq : logLog X ≤ (logLog X) ^ 2 := by nlinarith
            nlinarith
          linarith [Real.add_one_le_exp ((logLog X) ^ 3)]
        rw [Real.exp_neg]
        have hinv : (Real.exp ((logLog X) ^ 3))⁻¹ ≤ 1 / Real.sqrt (logLog X) := by
          rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr hH_pos) hsq_le
        calc 48 * (Real.exp ((logLog X) ^ 3))⁻¹ ≤ 48 * (1 / Real.sqrt (logLog X)) :=
              mul_le_mul_of_nonneg_left hinv (by norm_num)
          _ = 48 / Real.sqrt (logLog X) := by ring
          _ ≤ 50 / Real.sqrt (logLog X) := div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
      calc (2 * Real.pi)⁻¹ * _
          ≤ (2 * Real.pi)⁻¹ * ((16 * Real.pi) * (C_cf1 * (Real.sqrt (4 * Real.pi) / Real.sqrt (logLog X)) +
              48 * Real.exp (-((logLog X) ^ 3)))) :=
            mul_le_mul_of_nonneg_left (le_trans hnorm_int hint_eval) (by positivity)
        _ = 8 * (C_cf1 * (Real.sqrt (4 * Real.pi) / Real.sqrt (logLog X)) +
              48 * Real.exp (-((logLog X) ^ 3))) := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp [hpi]; ring
        _ ≤ 8 * (C_cf1 * (Real.sqrt (4 * Real.pi) / Real.sqrt (logLog X)) +
              50 / Real.sqrt (logLog X)) := by linarith
        _ = CU / Real.sqrt (logLog X) := by dsimp only [CU]; ring
    linarith [hdom, hval_le_norm, hfour ▸ hint_bd]
  · -- Part 4: Local CLT
    intro T C₁ ε F h hT hC1 hε hh_cont hF_four δ hδ_pos hδ_le
    obtain ⟨X₁, hX1_16, h1L1⟩ := hpart1_L1 δ hδ_pos hδ_le
    obtain ⟨X₂, hX2_16, h1mom⟩ := h1mom_all δ hδ_pos hδ_le
    obtain ⟨C_cfT, hCcfT_pos, hdecayT⟩ := block1_expCF_decay E B h2B hhasse hcp primes hK hT
    -- Bound B_h = sup_{[-T, T]} ‖h τ‖ using compactness of Set.Icc (-T) T
    have hcomp : IsCompact (Set.Icc (-T) T) := isCompact_Icc
    have hne : (Set.Icc (-T) T).Nonempty := ⟨0, by linarith, by linarith⟩
    have hcont_norm : ContinuousOn (fun τ => ‖h τ‖) (Set.Icc (-T) T) := by
      rw [← Set.uIcc_of_le (by linarith : -T ≤ T)]; exact hh_cont.norm
    obtain ⟨τ_max, _, hτ_max⟩ := hcomp.exists_isMaxOn hne hcont_norm
    obtain ⟨B_h, hBh_ge1, hBh_pos, hh_bd⟩ :
        ∃ B_h : ℝ, 1 ≤ B_h ∧ 0 < B_h ∧ ∀ τ : ℝ, |τ| ≤ T → ‖h τ‖ ≤ B_h :=
      ⟨max 1 ‖h τ_max‖, le_max_left _ _, by positivity,
        fun τ hτ => le_trans (hτ_max (Set.mem_Icc.mpr (abs_le.mp hτ))) (le_max_right _ _)⟩
    -- Choose cutoff M ≥ 1 so that Gaussian & Block-1 tail integrals on |t| ≥ M are each ≤ ε / 8
    obtain ⟨M, hM_ge1, hM_pos, hM_big, hM_big2⟩ :
        ∃ M : ℝ, 1 ≤ M ∧ 0 < M ∧
          16 * B_h / (Real.pi * ε) ≤ M ∧ 32 * B_h * C_cfT / (Real.pi * ε) ≤ M :=
      ⟨max 1 (max (16 * B_h / (Real.pi * ε)) (32 * B_h * C_cfT / (Real.pi * ε))),
        le_max_left _ _, by positivity,
        le_trans (le_max_left _ _) (le_max_right _ _),
        le_trans (le_max_right _ _) (le_max_right _ _)⟩
    -- Continuity of h at 0 ∈ (-T, T): ∃ η > 0, |τ| ≤ η → ‖h τ - h 0‖ ≤ ε / (8 * (2 M + 1))
    have hcont0 : ContinuousAt h 0 := by
      have hmem : Set.Icc (-T) T ∈ nhds (0 : ℝ) := Icc_mem_nhds (by linarith) hT
      have hh_icc : ContinuousOn h (Set.Icc (-T) T) := by rwa [← Set.uIcc_of_le (by linarith : -T ≤ T)]
      exact hh_icc.continuousAt hmem
    obtain ⟨η, hη_pos, hη_bd⟩ := Metric.continuousAt_iff.mp hcont0
      (ε / (8 * (2 * M + 1))) (by positivity)
    obtain ⟨C_main, hCmain_eq, hCmain_nn⟩ :
        ∃ C_main : ℝ, C_main = B_h * M / Real.pi *
          (C_clt * (M ^ 3 + M ^ 4 + M + M ^ 2 + 1) + 6 * C_1mom * M + 24 * T + 50) ∧ 0 ≤ C_main :=
      ⟨_, rfl, by positivity⟩
    obtain ⟨H_min, hHmin_240, hHmin_η, hHmin_T, hHmin_M, hHmin_D⟩ :
        ∃ H_min : ℝ, 240 ≤ H_min ∧ (M / η + 1) ^ 2 ≤ H_min ∧ (M / T + 1) ^ 2 ≤ H_min ∧
          M ^ 2 + 1 ≤ H_min ∧ (32 * (C_main + B_h * T + 1) / ε) ^ 4 + 1 ≤ H_min :=
      ⟨max 240 (max ((M / η + 1) ^ 2) (max ((M / T + 1) ^ 2)
        (max (M ^ 2 + 1) ((32 * (C_main + B_h * T + 1) / ε) ^ 4 + 1)))),
        le_max_left _ _,
        le_trans (le_max_left _ _) (le_max_right _ _),
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))⟩
    let X₀ : ℝ := max (max X₁ X₂) (Real.exp (Real.exp H_min))
    refine ⟨X₀, le_trans hX1_16 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
    intro X hX u lam hu0 huK hlam0 hlam1 r H J j n hn hnj hjJ y hy S
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX16 : 16 ≤ X := le_trans hX1_16 hX1
    have hH_ge : H_min ≤ H := by
      have h1 : Real.exp (Real.exp H_min) ≤ X := le_trans (le_max_right _ _) hX
      have h2 : Real.exp H_min ≤ Real.log X := by have := Real.log_le_log (Real.exp_pos _) h1; simpa using this
      have := Real.log_le_log (Real.exp_pos _) h2; simpa [H, logLog] using this
    have hH240 : 240 ≤ H := le_trans hHmin_240 hH_ge
    have hH_pos : 0 < H := by linarith
    have hsqH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
    have hsqH_ge1 : 1 ≤ Real.sqrt H := by simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ H by linarith)
    have hM_le_sqH : M ≤ Real.sqrt H := by
      have h1 : M ^ 2 ≤ H := by linarith [le_trans hHmin_M hH_ge]
      calc M = Real.sqrt (M ^ 2) := (Real.sqrt_sq hM_pos.le).symm
        _ ≤ Real.sqrt H := Real.sqrt_le_sqrt h1
    have hM_le_TsqH : M ≤ T * Real.sqrt H := by
      have h1 : (M / T + 1) ^ 2 ≤ H := le_trans hHmin_T hH_ge
      have h2 : M / T + 1 ≤ Real.sqrt H := by
        calc M / T + 1 = Real.sqrt ((M / T + 1) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt H := Real.sqrt_le_sqrt h1
      have h3 := mul_le_mul_of_nonneg_left (show M / T ≤ Real.sqrt H by linarith) hT.le
      rw [mul_div_cancel₀ M hT.ne'] at h3; exact h3
    have hM_lt_ηsqH : M / Real.sqrt H < η := by
      have h1 : (M / η + 1) ^ 2 ≤ H := le_trans hHmin_η hH_ge
      have h2 : M / η + 1 ≤ Real.sqrt H := by
        calc M / η + 1 = Real.sqrt ((M / η + 1) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt H := Real.sqrt_le_sqrt h1
      rw [div_lt_iff₀ hsqH_pos]
      have h3 : M / η < Real.sqrt H := by linarith
      have h4 := (div_lt_iff₀ hη_pos).mp h3
      linarith
    have hlogH_div_sqH : Real.log H / Real.sqrt H ≤ ε / (8 * (C_main + B_h * T + 1)) := by
      have hH4_ge : (32 * (C_main + B_h * T + 1) / ε) ^ 4 ≤ H := by linarith [le_trans hHmin_D hH_ge]
      exact log_div_sqrt_le_of_pow4 hH_pos (by positivity) hε hH4_ge
    have hlogH_ge1 : 1 ≤ Real.log H := by
      have he : Real.exp 1 ≤ H := by linarith [Real.exp_one_lt_d9]
      simpa using Real.log_le_log (Real.exp_pos 1) he
    -- Express LHS via prefix_fourier_inversion and rescale τ = t / √H!
    let a : ℝ := PsiDeriv2 E lam u
    have ha_ge1 : 1 ≤ a := (psi_calculus_proof E hlam0 hlam1).2.2.2.2.2.1 u
    have ha_pos : 0 < a := by linarith
    let ξ : ℝ := (y - blockH X n * PsiDeriv E lam u) / Real.sqrt H
    let I_val : ℝ := indepExp E r S (fun assign =>
      let χ := extAssign S assign
      prefixWNorm E B X u lam r j n χ * F (prefixS E B X lam j n χ - y))
    let G_val : ℝ := ((h 0).re / Real.sqrt (2 * Real.pi * H * a)) *
      Real.exp (-((y - blockH X n * PsiDeriv E lam u) ^ 2) / (2 * H * a))
    have hG_re :
        G_val = (((h 0) * ((Real.exp (-(ξ ^ 2 / (2 * a))) / Real.sqrt (2 * Real.pi * a) : ℝ) : ℂ)) /
          (Real.sqrt H : ℂ)).re := by
      have hsq_eq : Real.sqrt (2 * Real.pi * H * a) = Real.sqrt (2 * Real.pi * a) * Real.sqrt H := by
        rw [show 2 * Real.pi * H * a = (2 * Real.pi * a) * H by ring, Real.sqrt_mul (by positivity)]
      have hexp_eq : -((y - blockH X n * PsiDeriv E lam u) ^ 2) / (2 * H * a) = -(ξ ^ 2 / (2 * a)) := by
        dsimp only [ξ]; rw [div_pow, Real.sq_sqrt hH_pos.le]
        field_simp [hH_pos.ne', ha_pos.ne']
      change ((h 0).re / Real.sqrt (2 * Real.pi * H * a)) *
          Real.exp (-((y - blockH X n * PsiDeriv E lam u) ^ 2) / (2 * H * a)) = _
      rw [hsq_eq, hexp_eq, Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      ring
    -- We bound ‖(I_val : ℂ) - ((h 0 * gauss) / √H)‖ ≤ ε / √H, then take .re!
    have hI_four := prefix_fourier_inversion E B hX16 hH240 u lam r j n y hT F h hh_cont hF_four
    let φ : ℝ → ℂ := fun τ => ∏ i ∈ Finset.Icc 1 n, blockWCF E B X u lam r j i τ
    -- Rescale ∫_{-T}^T g(τ) dτ = (√H)⁻¹ * ∫_{-T √H}^{T √H} g(t / √H) dt
    have hscale :
        ∫ τ in (-T)..T, h τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) * φ τ =
        ((Real.sqrt H : ℂ))⁻¹ *
          ∫ t in (-(T * Real.sqrt H))..(T * Real.sqrt H),
            h (t / Real.sqrt H) * Complex.exp (-Complex.I * ((t / Real.sqrt H : ℝ) : ℂ) * (y : ℂ)) *
              φ (t / Real.sqrt H) :=
      integral_rescale_sqrt (g := fun τ => h τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) * φ τ) hsqH_pos
    -- Rewrite (I_val : ℂ) - target_C as ((Real.sqrt H : ℂ))⁻¹ * (diff_rescaled)
    let g_res : ℝ → ℂ := fun t =>
      h (t / Real.sqrt H) * Complex.exp (-Complex.I * ((t / Real.sqrt H : ℝ) : ℂ) * (y : ℂ)) *
        φ (t / Real.sqrt H)
    let g_lim : ℝ → ℂ := fun t =>
      h 0 * Complex.exp (-((a * t ^ 2 / 2 : ℝ) : ℂ) - Complex.I * (t : ℂ) * (ξ : ℂ))
    have hcont_res : ContinuousOn g_res (Set.uIcc (-(T * Real.sqrt H)) (T * Real.sqrt H)) := by
      have hdiv_maps : Set.MapsTo (fun t : ℝ => t / Real.sqrt H)
          (Set.uIcc (-(T * Real.sqrt H)) (T * Real.sqrt H)) (Set.uIcc (-T) T) := by
        intro t ht
        rw [Set.uIcc_of_le (by nlinarith : -(T * Real.sqrt H) ≤ T * Real.sqrt H)] at ht
        rw [Set.uIcc_of_le (by linarith : -T ≤ T)]
        exact ⟨by rw [le_div_iff₀ hsqH_pos]; linarith [ht.1], by rw [div_le_iff₀ hsqH_pos]; linarith [ht.2]⟩
      have hφ_cont : Continuous φ :=
        continuous_finsetProd _ fun i _ => continuous_blockWCF E B X u lam r j i
      have hexp_c : Continuous fun t : ℝ => Complex.exp (-Complex.I * ((t / Real.sqrt H : ℝ) : ℂ) * (y : ℂ)) :=
        Complex.continuous_exp.comp ((continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.div_const _))).mul continuous_const)
      exact ((hh_cont.comp (continuous_id.div_const _).continuousOn hdiv_maps).mul
        hexp_c.continuousOn).mul (hφ_cont.comp (continuous_id.div_const _)).continuousOn
    have hcont_lim : Continuous g_lim := by
      dsimp only [g_lim]
      exact continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_pow 2)).div_const 2)).neg.sub
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))
    -- Split ∫_{-T√H}^{T√H} g_res = ∫_{-T√H}^{-M} g_res + ∫_{-M}^M g_res + ∫_M^{T√H} g_res
    have hsplit_res : ∫ t in (-(T * Real.sqrt H))..(T * Real.sqrt H), g_res t =
        (∫ t in (-(T * Real.sqrt H))..(-M), g_res t) + (∫ t in (-M)..M, g_res t) +
        (∫ t in M..(T * Real.sqrt H), g_res t) :=
      integral_split_three hM_pos.le hM_le_TsqH hcont_res
    -- Bound 1: Gaussian tail truncation error ≤ ε / 4
    have hbd_gauss :
        ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-M)..M, g_lim t) -
          h 0 * ((Real.exp (-(ξ ^ 2 / (2 * a))) / Real.sqrt (2 * Real.pi * a) : ℝ) : ℂ)‖ ≤ ε / 4 := by
      have hpull : (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-M)..M, g_lim t) =
          h 0 * ((2 * (Real.pi : ℂ))⁻¹ *
            ∫ t in (-M)..M, Complex.exp (-((a * t ^ 2 / 2 : ℝ) : ℂ) - Complex.I * (t : ℂ) * (ξ : ℂ))) := by
        dsimp only [g_lim]; rw [intervalIntegral.integral_const_mul]; ring
      rw [hpull, ← mul_sub, norm_mul]
      have h0_le : ‖h 0‖ ≤ B_h := hh_bd 0 (by simp [hT.le])
      have htr := gaussian_fourier_trunc_error ha_pos hM_pos ξ
      have hexp_le1 : Real.exp (-(a * M ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      calc ‖h 0‖ * _ ≤ B_h * (Real.exp (-(a * M ^ 2 / 2)) / (Real.pi * a * M)) :=
            mul_le_mul h0_le htr (norm_nonneg _) hBh_pos.le
        _ ≤ B_h * (1 / (Real.pi * 1 * M)) := by
            apply mul_le_mul_of_nonneg_left _ hBh_pos.le
            exact div_le_div₀ (by norm_num) hexp_le1 (by positivity)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_ge1 Real.pi_pos.le) hM_pos.le)
        _ = B_h / (Real.pi * M) := by ring
        _ ≤ ε / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have h1 := (div_le_iff₀ (by positivity : 0 < Real.pi * ε)).mp hM_big
            linarith
    -- Bound 2: Main-window error on [-M, M]: ‖(2 π)⁻¹ ∫_{-M}^M (g_res - g_lim)‖ ≤ ε / 2
    obtain ⟨_, hL1_bd⟩ := h1L1 X hX1 u lam hu0 huK hlam0 hlam1 r
    have hm1_ge : H ^ 3 ≤ (blockM H 1 : ℝ) := blockM_one_ge (by linarith)
    have hbd_main : ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-M)..M, g_res t) -
        (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-M)..M, g_lim t)‖ ≤ ε / 2 := by
      have hsub_M : Set.uIcc (-M) M ⊆ Set.uIcc (-(T * Real.sqrt H)) (T * Real.sqrt H) := by
        rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by nlinarith)]
        exact Set.Icc_subset_Icc (by linarith) hM_le_TsqH
      rw [← mul_sub, ← intervalIntegral.integral_sub ((hcont_res.mono hsub_M).intervalIntegrable)
        (hcont_lim.intervalIntegrable (-M) M), norm_mul, norm_inv, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      -- Pointwise bound on ‖g_res t - g_lim t‖ for t ∈ [-M, M]
      have hpt : ∀ t ∈ Set.Icc (-M) M,
          ‖g_res t - g_lim t‖ ≤ ε / (8 * (2 * M + 1)) +
            B_h * (C_clt * (M ^ 3 + M ^ 4 + M + M ^ 2 + 1) + 6 * C_1mom * M + 24) * (Real.log H / Real.sqrt H) := by
        intro t ht
        have ht_abs : |t| ≤ M := abs_le.mpr ⟨ht.1, ht.2⟩
        have hτ_le_T : |t / Real.sqrt H| ≤ T := by
          rw [abs_div, abs_of_pos hsqH_pos, div_le_iff₀ hsqH_pos]; linarith
        have hτ_lt_η : dist (t / Real.sqrt H) 0 < η := by
          rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hsqH_pos]
          exact lt_of_le_of_lt (div_le_div_of_nonneg_right ht_abs hsqH_pos.le) hM_lt_ηsqH
        have hh_diff : ‖h (t / Real.sqrt H) - h 0‖ ≤ ε / (8 * (2 * M + 1)) := by
          have := hη_bd hτ_lt_η
          rw [Complex.dist_eq] at this; exact this.le
        -- Rewrite g_res t and g_lim t with common phase exp(-i t ξ)!
        have hphase_eq : Complex.exp (-Complex.I * ((t / Real.sqrt H : ℝ) : ℂ) * (y : ℂ)) =
            Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ)) *
            Complex.exp (-Complex.I * ((t / Real.sqrt H : ℝ) : ℂ) * ((blockH X n * PsiDeriv E lam u : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; dsimp only [ξ]; push_cast
          field_simp [show (Real.sqrt H : ℂ) ≠ 0 by exact_mod_cast hsqH_pos.ne']; ring
        have hglim_eq : g_lim t = h 0 * Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ)) *
            Complex.exp (-((a * t ^ 2 / 2 : ℝ) : ℂ)) := by
          dsimp only [g_lim]; symm; rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
        have hφ_le1 : ‖φ (t / Real.sqrt H)‖ ≤ 1 := by
          dsimp only [φ]
          have hall : ∀ s : Finset ℕ, ‖∏ i ∈ s, blockWCF E B X u lam r j i (t / Real.sqrt H)‖ ≤ 1 := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | insert k s hk ih =>
                rw [Finset.prod_insert hk, norm_mul]
                exact le_trans (mul_le_of_le_one_right (norm_nonneg _) ih)
                  (norm_blockWCF_le_one E B h2B hhasse X u lam r j k _)
          exact hall _
        have hphξ_1 : ‖Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ))‖ = 1 := by
          have hrew : -Complex.I * (t : ℂ) * (ξ : ℂ) = ((-(t * ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hrew, Complex.norm_exp_ofReal_mul_I]
        have hph1_1 : ‖Complex.exp (-Complex.I * ((t / Real.sqrt H : ℝ) : ℂ) * (y : ℂ))‖ = 1 := by
          have hrew : -Complex.I * ((t / Real.sqrt H : ℝ) : ℂ) * (y : ℂ) =
              ((-(t / Real.sqrt H * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hrew, Complex.norm_exp_ofReal_mul_I]
        -- Compare exp(-i τ H_n Ψ'(u)) * φ(τ) with exp(-a t² / 2)
        have hcf_diff :
            ‖Complex.exp (-Complex.I * ((t / Real.sqrt H : ℝ) : ℂ) * ((blockH X n * PsiDeriv E lam u : ℝ) : ℂ)) *
              φ (t / Real.sqrt H) - Complex.exp (-((a * t ^ 2 / 2 : ℝ) : ℂ))‖ ≤
            (C_clt * (M ^ 3 + M ^ 4 + M + M ^ 2 + 1) + 6 * C_1mom * M + 24) * (Real.log H / Real.sqrt H) := by
          -- Split φ(τ) = blockWCF_1(τ) * ∏_{i=2}^n blockWCF_i(τ)
          have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
          have hφ_split : φ (t / Real.sqrt H) =
              blockWCF E B X u lam r j 1 (t / Real.sqrt H) *
              ∏ i ∈ (Finset.Icc 1 n).erase 1, blockWCF E B X u lam r j i (t / Real.sqrt H) :=
            (Finset.mul_prod_erase _ _ h1_mem).symm
          -- Error A: ∏_{i=2}^n blockWCF_i(τ) - 1 ≤ 6 C_1mom M log H / √H
          have hrest_diff :
              ‖(∏ i ∈ (Finset.Icc 1 n).erase 1, blockWCF E B X u lam r j i (t / Real.sqrt H)) - 1‖ ≤
                6 * C_1mom * M * (Real.log H / Real.sqrt H) := by
            have h1_prod : (1 : ℂ) = ∏ _i ∈ (Finset.Icc 1 n).erase 1, (1 : ℂ) := by simp
            rw [h1_prod]
            have htele := norm_prod_sub_prod_le ((Finset.Icc 1 n).erase 1)
              (fun i => blockWCF E B X u lam r j i (t / Real.sqrt H)) (fun _ => (1 : ℂ))
              (fun i _ => norm_blockWCF_le_one E B h2B hhasse X u lam r j i _)
              (fun _ _ => by simp)
            have hterm_i : ∀ i ∈ (Finset.Icc 1 n).erase 1,
                ‖blockWCF E B X u lam r j i (t / Real.sqrt H) - 1‖ ≤ C_1mom * M / Real.sqrt H := by
              intro i hi
              have hi_ne1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
              have hi_mem := Finset.mem_Icc.mp (Finset.mem_erase.mp hi).2
              have hsub1 := norm_blockWCF_sub_one_le E B h2B hhasse hcp (X := X) (u := u) hlam0 hlam1 r j i (t / Real.sqrt H)
              have hmom_i := h1mom X hX2 u lam hu0 huK hlam0 hlam1 r j i hi_mem.1 (le_trans hi_mem.2 hnj) hjJ
              rw [if_neg hi_ne1] at hmom_i
              have hmom_le : indepExp E r (primeBlock B X i) (fun assign =>
                  let χ := extAssign (primeBlock B X i) assign
                  blockWNorm E B X u lam r j i χ * Real.exp (|blockP E B X j i χ| + blockD E B X i χ)) ≤ C_1mom := by
                simpa [one_mul] using hmom_i.2
              have hτ_abs : |t / Real.sqrt H| ≤ M / Real.sqrt H := by
                rw [abs_div, abs_of_pos hsqH_pos]; exact div_le_div_of_nonneg_right ht_abs hsqH_pos.le
              have hmom_nn : 0 ≤ indepExp E r (primeBlock B X i) (fun assign =>
                  let χ := extAssign (primeBlock B X i) assign
                  blockWNorm E B X u lam r j i χ * Real.exp (|blockP E B X j i χ| + blockD E B X i χ)) :=
                Finset.sum_nonneg fun a _ => mul_nonneg
                  (Finset.prod_nonneg fun p _ => probR_nonneg E r (primeBlock_good h2B hhasse p.2).1 (primeBlock_good h2B hhasse p.2).2 _)
                  (mul_nonneg (div_nonneg (blockW_pos E B X u lam r j i _).le (blockZ_pos E B h2B hhasse X u lam r j i).le) (Real.exp_pos _).le)
              calc _ ≤ (M / Real.sqrt H) * C_1mom :=
                    le_trans hsub1 (mul_le_mul hτ_abs hmom_le hmom_nn (by positivity))
                _ = C_1mom * M / Real.sqrt H := by ring
            have hcard_le : (((Finset.Icc 1 n).erase 1).card : ℝ) ≤ 6 * Real.log H := by
              have h1 : ((Finset.Icc 1 n).erase 1).card = n - 1 := by
                rw [Finset.card_erase_of_mem h1_mem, Nat.card_Icc]; omega
              have h2 : (n - 1 : ℕ) ≤ J - 1 := by omega
              have h3 : (J : ℝ) ≤ 1 + 6 * Real.log H := blockJ_le_log hH240 hδ_pos (le_trans hδ_le hδ0_le14)
              have hJ1 : 1 ≤ J := le_trans hn (le_trans hnj hjJ)
              have h4 : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by rw [Nat.cast_sub hJ1, Nat.cast_one]
              rw [h1]
              have h5 : ((n - 1 : ℕ) : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := by exact_mod_cast h2
              linarith
            calc _ ≤ ∑ _i ∈ (Finset.Icc 1 n).erase 1, (C_1mom * M / Real.sqrt H) :=
                  le_trans htele (Finset.sum_le_sum hterm_i)
              _ = (((Finset.Icc 1 n).erase 1).card : ℝ) * (C_1mom * M / Real.sqrt H) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (6 * Real.log H) * (C_1mom * M / Real.sqrt H) :=
                  mul_le_mul_of_nonneg_right hcard_le (by positivity)
              _ = 6 * C_1mom * M * (Real.log H / Real.sqrt H) := by ring
          -- Error B: blockWCF_1 vs block1_expCF ≤ 24 exp(-H³) ≤ 24 * (log H / √H)
          have hblk1_diff :
              ‖blockWCF E B X u lam r j 1 (t / Real.sqrt H) -
                ∏ p ∈ primeBlock B X 1, tiltCF_single E lam (blockX X j) u r p (t / Real.sqrt H)‖ ≤
              24 * (Real.log H / Real.sqrt H) := by
            have h1 := le_trans (norm_blockWCF_sub_expCF_le E B h2B hhasse X u lam r j 1 (t / Real.sqrt H))
              (hL1_bd j 1 le_rfl (le_trans hn hnj) hjJ)
            have hexp3 : Real.exp (-(blockM H 1 : ℝ)) ≤ Real.log H / Real.sqrt H := by
              have hsq_le : Real.sqrt H ≤ Real.exp (H ^ 3) := by
                have hsq_H : Real.sqrt H ≤ H := by
                  calc Real.sqrt H = Real.sqrt H * 1 := (mul_one _).symm
                    _ ≤ Real.sqrt H * Real.sqrt H := mul_le_mul_of_nonneg_left hsqH_ge1 hsqH_pos.le
                    _ = H := Real.mul_self_sqrt hH_pos.le
                have hH_H3 : H ≤ H ^ 3 := by
                  have hH2 : 1 ≤ H ^ 2 := one_le_pow₀ (by linarith)
                  calc H = H * 1 := (mul_one H).symm
                    _ ≤ H * H ^ 2 := mul_le_mul_of_nonneg_left hH2 hH_pos.le
                    _ = H ^ 3 := by ring
                linarith [Real.add_one_le_exp (H ^ 3)]
              calc Real.exp (-(blockM H 1 : ℝ)) ≤ Real.exp (-(H ^ 3)) := Real.exp_le_exp.mpr (by linarith)
                _ = (Real.exp (H ^ 3))⁻¹ := Real.exp_neg _
                _ ≤ 1 / Real.sqrt H := by rw [one_div]; exact inv_anti₀ hsqH_pos hsq_le
                _ ≤ Real.log H / Real.sqrt H := div_le_div_of_nonneg_right hlogH_ge1 hsqH_pos.le
            linarith
          -- Error C: Block-1 Local CLT on |t| ≤ M ≤ √H
          have hthj1 : blockTheta H j ≤ 1 :=
            le_trans (blockTheta_mono (by linarith) hjJ)
              (le_trans (blockTheta_blockJ_le (by linarith) hδ_pos (by omega))
                (le_trans hδ_le (le_trans hδ0_le14 (by norm_num))))
          have hclt := hclt1 X u lam t hX16 hH240 hu0 huK hlam0 hlam1 (le_trans ht_abs hM_le_sqH) r j n hn hnj hthj1
          have hclt_M :
              C_clt * (|t| ^ 3 + t ^ 4 + |t| * Real.log H + t ^ 2 * Real.log H + 1) / Real.sqrt H ≤
              C_clt * (M ^ 3 + M ^ 4 + M + M ^ 2 + 1) * (Real.log H / Real.sqrt H) := by
            have ht2 : t ^ 2 ≤ M ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
            have ht3 : |t| ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (abs_nonneg t) ht_abs 3
            have ht4 : t ^ 4 ≤ M ^ 4 := by
              rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ← sq_abs t, ← pow_mul]
              exact pow_le_pow_left₀ (abs_nonneg t) ht_abs 4
            have hnum : |t| ^ 3 + t ^ 4 + |t| * Real.log H + t ^ 2 * Real.log H + 1 ≤
                (M ^ 3 + M ^ 4 + M + M ^ 2 + 1) * Real.log H := by
              have m1 : M ^ 3 ≤ M ^ 3 * Real.log H := le_mul_of_one_le_right (pow_nonneg hM_pos.le 3) hlogH_ge1
              have m2 : M ^ 4 ≤ M ^ 4 * Real.log H := le_mul_of_one_le_right (pow_nonneg hM_pos.le 4) hlogH_ge1
              have m3 : |t| * Real.log H ≤ M * Real.log H := mul_le_mul_of_nonneg_right ht_abs (by linarith)
              have m4 : t ^ 2 * Real.log H ≤ M ^ 2 * Real.log H := mul_le_mul_of_nonneg_right ht2 (by linarith)
              linarith
            calc _ ≤ C_clt * ((M ^ 3 + M ^ 4 + M + M ^ 2 + 1) * Real.log H) / Real.sqrt H :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hCclt_pos.le) hsqH_pos.le
              _ = _ := by ring
          -- Combine A, B, C via triangle inequality!
          set ph := Complex.exp (-Complex.I * ((t / Real.sqrt H : ℝ) : ℂ) * ((blockH X n * PsiDeriv E lam u : ℝ) : ℂ))
          have hph_norm : ‖ph‖ = 1 := by
            dsimp only [ph]
            have hrew : -Complex.I * ((t / Real.sqrt H : ℝ) : ℂ) * ((blockH X n * PsiDeriv E lam u : ℝ) : ℂ) =
                ((-(t / Real.sqrt H * (blockH X n * PsiDeriv E lam u)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [hrew, Complex.norm_exp_ofReal_mul_I]
          rw [hφ_split]
          set w1 := blockWCF E B X u lam r j 1 (t / Real.sqrt H)
          set wr := ∏ i ∈ (Finset.Icc 1 n).erase 1, blockWCF E B X u lam r j i (t / Real.sqrt H)
          set e1 := ∏ p ∈ primeBlock B X 1, tiltCF_single E lam (blockX X j) u r p (t / Real.sqrt H)
          set g0 := Complex.exp (-((a * t ^ 2 / 2 : ℝ) : ℂ))
          have hdecomp : ph * (w1 * wr) - g0 = ph * w1 * (wr - 1) + ph * (w1 - e1) + (ph * e1 - g0) := by ring
          rw [hdecomp]
          have hw1_le1 : ‖w1‖ ≤ 1 := norm_blockWCF_le_one E B h2B hhasse X u lam r j 1 _
          have hbA : ‖ph * w1 * (wr - 1)‖ ≤ 6 * C_1mom * M * (Real.log H / Real.sqrt H) := by
            rw [norm_mul, norm_mul, hph_norm, one_mul]
            exact le_trans (mul_le_of_le_one_left (norm_nonneg _) hw1_le1) hrest_diff
          have hbB : ‖ph * (w1 - e1)‖ ≤ 24 * (Real.log H / Real.sqrt H) := by
            rw [norm_mul, hph_norm, one_mul]; exact hblk1_diff
          have htri := norm_add_le (ph * w1 * (wr - 1) + ph * (w1 - e1)) (ph * e1 - g0)
          have htri2 := norm_add_le (ph * w1 * (wr - 1)) (ph * (w1 - e1))
          have hcomb :
              6 * C_1mom * M * (Real.log H / Real.sqrt H) + 24 * (Real.log H / Real.sqrt H) +
              C_clt * (M ^ 3 + M ^ 4 + M + M ^ 2 + 1) * (Real.log H / Real.sqrt H) =
              (C_clt * (M ^ 3 + M ^ 4 + M + M ^ 2 + 1) + 6 * C_1mom * M + 24) * (Real.log H / Real.sqrt H) := by ring
          linarith
        -- Combine h-difference and CF-difference!
        have hdecomp : g_res t - g_lim t =
            (h (t / Real.sqrt H) - h 0) * Complex.exp (-Complex.I * ((t / Real.sqrt H : ℝ) : ℂ) * (y : ℂ)) * φ (t / Real.sqrt H) +
            h 0 * Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ)) *
              (Complex.exp (-Complex.I * ((t / Real.sqrt H : ℝ) : ℂ) * ((blockH X n * PsiDeriv E lam u : ℝ) : ℂ)) *
                φ (t / Real.sqrt H) - Complex.exp (-((a * t ^ 2 / 2 : ℝ) : ℂ))) := by
          dsimp only [g_res]; rw [hglim_eq, hphase_eq]; ring
        rw [hdecomp]
        have hp1 : ‖(h (t / Real.sqrt H) - h 0) * Complex.exp (-Complex.I * ((t / Real.sqrt H : ℝ) : ℂ) * (y : ℂ)) * φ (t / Real.sqrt H)‖ ≤
            ε / (8 * (2 * M + 1)) := by
          rw [norm_mul, norm_mul, hph1_1, mul_one]
          exact le_trans (mul_le_of_le_one_right (norm_nonneg _) hφ_le1) hh_diff
        have hp2 : ‖h 0 * Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ)) *
            (Complex.exp (-Complex.I * ((t / Real.sqrt H : ℝ) : ℂ) * ((blockH X n * PsiDeriv E lam u : ℝ) : ℂ)) *
              φ (t / Real.sqrt H) - Complex.exp (-((a * t ^ 2 / 2 : ℝ) : ℂ)))‖ ≤
            B_h * (C_clt * (M ^ 3 + M ^ 4 + M + M ^ 2 + 1) + 6 * C_1mom * M + 24) * (Real.log H / Real.sqrt H) := by
          rw [norm_mul, norm_mul, hphξ_1, mul_one]
          have h0_le : ‖h 0‖ ≤ B_h := hh_bd 0 (by simp [hT.le])
          calc _ ≤ B_h * ((C_clt * (M ^ 3 + M ^ 4 + M + M ^ 2 + 1) + 6 * C_1mom * M + 24) * (Real.log H / Real.sqrt H)) :=
                mul_le_mul h0_le hcf_diff (norm_nonneg _) hBh_pos.le
            _ = _ := by ring
        linarith [norm_add_le
          ((h (t / Real.sqrt H) - h 0) * Complex.exp (-Complex.I * ((t / Real.sqrt H : ℝ) : ℂ) * (y : ℂ)) * φ (t / Real.sqrt H))
          (h 0 * Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ)) *
            (Complex.exp (-Complex.I * ((t / Real.sqrt H : ℝ) : ℂ) * ((blockH X n * PsiDeriv E lam u : ℝ) : ℂ)) *
              φ (t / Real.sqrt H) - Complex.exp (-((a * t ^ 2 / 2 : ℝ) : ℂ))))]
      have hint_le : ‖∫ t in (-M)..M, (g_res t - g_lim t)‖ ≤
          (2 * M) * (ε / (8 * (2 * M + 1)) +
            B_h * (C_clt * (M ^ 3 + M ^ 4 + M + M ^ 2 + 1) + 6 * C_1mom * M + 24) * (Real.log H / Real.sqrt H)) := by
        calc _ ≤ ∫ t in (-M)..M, ‖g_res t - g_lim t‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ ≤ ∫ _t in (-M)..M, (ε / (8 * (2 * M + 1)) +
              B_h * (C_clt * (M ^ 3 + M ^ 4 + M + M ^ 2 + 1) + 6 * C_1mom * M + 24) * (Real.log H / Real.sqrt H)) := by
              apply intervalIntegral.integral_mono_on (by linarith)
                ((hcont_res.mono hsub_M).sub hcont_lim.continuousOn).norm.intervalIntegrable
                intervalIntegrable_const
              exact hpt
          _ = (2 * M) * _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hterm1 : (2 * Real.pi)⁻¹ * ((2 * M) * (ε / (8 * (2 * M + 1)))) ≤ ε / 4 := by
        have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
        have h1 : 2 * M ≤ 2 * M + 1 := by linarith
        have h2 : (2 * Real.pi)⁻¹ * ((2 * M) * (ε / (8 * (2 * M + 1)))) =
            (M / (2 * M + 1)) * (ε / (8 * Real.pi)) := by
          have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
          have h2M_ne : 2 * M + 1 ≠ 0 := by positivity
          field_simp [hpi_ne, h2M_ne]
        rw [h2]
        have hm_le : M / (2 * M + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have hpi8 : ε / (8 * Real.pi) ≤ ε / 4 := div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
        calc (M / (2 * M + 1)) * (ε / (8 * Real.pi)) ≤ 1 * (ε / 4) :=
              mul_le_mul hm_le hpi8 (by positivity) (by norm_num)
          _ = ε / 4 := one_mul _
      have hterm2 : (2 * Real.pi)⁻¹ * ((2 * M) * (B_h * (C_clt * (M ^ 3 + M ^ 4 + M + M ^ 2 + 1) +
            6 * C_1mom * M + 24) * (Real.log H / Real.sqrt H))) ≤ ε / 4 := by
        have heq : (2 * Real.pi)⁻¹ * ((2 * M) * (B_h * (C_clt * (M ^ 3 + M ^ 4 + M + M ^ 2 + 1) +
              6 * C_1mom * M + 24) * (Real.log H / Real.sqrt H))) =
            (B_h * M / Real.pi * (C_clt * (M ^ 3 + M ^ 4 + M + M ^ 2 + 1) + 6 * C_1mom * M + 24)) *
              (Real.log H / Real.sqrt H) := by
          have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hpi_ne]
        rw [heq]
        have hle_Cm : B_h * M / Real.pi * (C_clt * (M ^ 3 + M ^ 4 + M + M ^ 2 + 1) + 6 * C_1mom * M + 24) ≤
            C_main + B_h * T + 1 := by
          rw [hCmain_eq]
          have h1 : B_h * M / Real.pi * (C_clt * (M ^ 3 + M ^ 4 + M + M ^ 2 + 1) + 6 * C_1mom * M + 24) ≤
              B_h * M / Real.pi * (C_clt * (M ^ 3 + M ^ 4 + M + M ^ 2 + 1) + 6 * C_1mom * M + 24 * T + 50) :=
            mul_le_mul_of_nonneg_left (by linarith [hT]) (by positivity)
          linarith [show 0 ≤ B_h * T + 1 by positivity]
        calc _ ≤ (C_main + B_h * T + 1) * (ε / (8 * (C_main + B_h * T + 1))) :=
              mul_le_mul hle_Cm hlogH_div_sqH (by positivity) (by positivity)
          _ = ε / 8 := by
              have hne : C_main + B_h * T + 1 ≠ 0 := by positivity
              field_simp [hne]
          _ ≤ ε / 4 := by linarith
      calc (2 * Real.pi)⁻¹ * ‖∫ t in (-M)..M, (g_res t - g_lim t)‖
          ≤ (2 * Real.pi)⁻¹ * ((2 * M) * (ε / (8 * (2 * M + 1)) +
              B_h * (C_clt * (M ^ 3 + M ^ 4 + M + M ^ 2 + 1) + 6 * C_1mom * M + 24) * (Real.log H / Real.sqrt H))) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = (2 * Real.pi)⁻¹ * ((2 * M) * (ε / (8 * (2 * M + 1)))) +
            (2 * Real.pi)⁻¹ * ((2 * M) * (B_h * (C_clt * (M ^ 3 + M ^ 4 + M + M ^ 2 + 1) +
              6 * C_1mom * M + 24) * (Real.log H / Real.sqrt H))) := by ring
        _ ≤ ε / 4 + ε / 4 := add_le_add hterm1 hterm2
        _ = ε / 2 := by ring
    -- Bound 3: Outer tail integrals on [M, T √H] and [-T √H, -M] are each ≤ ε / 8
    have hH1_ge : H / 2 ≤ blockH X 1 := by
      rw [blockH_eq hX16 le_rfl]
      unfold blockTheta; rw [Nat.sub_self, pow_zero, one_mul, Real.log_zpow]
      push_cast
      have hlogH : Real.log H ≤ H / 16 + 4 := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < H / 16 by linarith)
        rw [Real.log_div (by linarith) (by norm_num)] at h1
        have h16 : Real.log 16 ≤ 4 := by
          have : (16 : ℝ) ≤ Real.exp 4 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 4
            simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
          simpa using Real.log_le_log (by norm_num) this
        linarith
      linarith
    have hres_tail_pt : ∀ t : ℝ, |t| ≤ T * Real.sqrt H →
        ‖g_res t‖ ≤ B_h * (C_cfT * Real.exp (-(1 / 2 * t ^ 2 / 2)) + 24 * Real.exp (-(H ^ 3))) := by
      intro t ht
      have hτ_le : |t / Real.sqrt H| ≤ T := by
        rw [abs_div, abs_of_pos hsqH_pos, div_le_iff₀ hsqH_pos]; exact ht
      dsimp only [g_res]
      rw [norm_mul, norm_mul]
      have hph1 : ‖Complex.exp (-Complex.I * ((t / Real.sqrt H : ℝ) : ℂ) * (y : ℂ))‖ = 1 := by
        have hrew : -Complex.I * ((t / Real.sqrt H : ℝ) : ℂ) * (y : ℂ) =
            ((-(t / Real.sqrt H * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I]
      rw [hph1, mul_one]
      have hφ_bd : ‖φ (t / Real.sqrt H)‖ ≤ C_cfT * Real.exp (-(1 / 2 * t ^ 2 / 2)) + 24 * Real.exp (-(H ^ 3)) := by
        dsimp only [φ]
        have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
        rw [← Finset.mul_prod_erase _ _ h1_mem, norm_mul]
        have hrest_le1 : ‖∏ i ∈ (Finset.Icc 1 n).erase 1, blockWCF E B X u lam r j i (t / Real.sqrt H)‖ ≤ 1 := by
          have hall : ∀ s : Finset ℕ, ‖∏ i ∈ s, blockWCF E B X u lam r j i (t / Real.sqrt H)‖ ≤ 1 := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | insert k s hk ih =>
                rw [Finset.prod_insert hk, norm_mul]
                exact le_trans (mul_le_of_le_one_right (norm_nonneg _) ih)
                  (norm_blockWCF_le_one E B h2B hhasse X u lam r j k _)
          exact hall _
        have hstep1 := mul_le_of_le_one_right (norm_nonneg (blockWCF E B X u lam r j 1 (t / Real.sqrt H))) hrest_le1
        have htri : ‖blockWCF E B X u lam r j 1 (t / Real.sqrt H)‖ ≤
            ‖∏ p ∈ primeBlock B X 1, tiltCF_single E lam (blockX X j) u r p (t / Real.sqrt H)‖ +
            ‖blockWCF E B X u lam r j 1 (t / Real.sqrt H) -
              ∏ p ∈ primeBlock B X 1, tiltCF_single E lam (blockX X j) u r p (t / Real.sqrt H)‖ := by
          have := norm_add_le (∏ p ∈ primeBlock B X 1, tiltCF_single E lam (blockX X j) u r p (t / Real.sqrt H))
            (blockWCF E B X u lam r j 1 (t / Real.sqrt H) -
              ∏ p ∈ primeBlock B X 1, tiltCF_single E lam (blockX X j) u r p (t / Real.sqrt H))
          simpa using this
        have hdec := hdecayT X u lam (t / Real.sqrt H) hX16 hH240 hu0 huK hlam0 hlam1 hτ_le r j (le_trans hn hnj)
        have hdec2 : C_cfT * Real.exp (-(blockH X 1) * (t / Real.sqrt H) ^ 2 / 2) ≤
            C_cfT * Real.exp (-(1 / 2 * t ^ 2 / 2)) := by
          apply mul_le_mul_of_nonneg_left _ hCcfT_pos.le
          apply Real.exp_le_exp.mpr
          rw [div_pow, Real.sq_sqrt hH_pos.le]
          have h1 : (H / 2) * (t ^ 2 / H) = (1 / 2) * t ^ 2 := by field_simp [hH_pos.ne']
          have h2 := mul_le_mul_of_nonneg_right hH1_ge (show 0 ≤ t ^ 2 / H by positivity)
          linarith
        have hL1 := le_trans (norm_blockWCF_sub_expCF_le E B h2B hhasse X u lam r j 1 (t / Real.sqrt H))
          (hL1_bd j 1 le_rfl (le_trans hn hnj) hjJ)
        have hL1_2 : 24 * Real.exp (-(blockM H 1 : ℝ)) ≤ 24 * Real.exp (-(H ^ 3)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
        linarith
      exact mul_le_mul (hh_bd _ hτ_le) hφ_bd (norm_nonneg _) hBh_pos.le
    have htail_one :
        ∫ t in M..(T * Real.sqrt H), B_h * (C_cfT * Real.exp (-(1 / 2 * t ^ 2 / 2)) + 24 * Real.exp (-(H ^ 3))) ≤
          Real.pi * ε / 4 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        ((by fun_prop : Continuous fun t : ℝ => C_cfT * Real.exp (-(1 / 2 * t ^ 2 / 2))).intervalIntegrable _ _)
        intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      have hgt := gaussian_tail_interval_le (a := 1 / 2) (M := M) (R := T * Real.sqrt H) (by norm_num) hM_pos hM_le_TsqH
      have hgt_le : Real.exp (-(1 / 2 * M ^ 2 / 2)) / (1 / 2 * M) ≤ 2 / M := by
        have h1 : Real.exp (-(1 / 2 * M ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        calc _ ≤ 1 / (1 / 2 * M) := div_le_div_of_nonneg_right h1 (by positivity)
          _ = 2 / M := by ring
      have ht1 : B_h * (C_cfT * ∫ t in M..(T * Real.sqrt H), Real.exp (-(1 / 2 * t ^ 2 / 2))) ≤
          Real.pi * ε / 8 := by
        calc _ ≤ B_h * (C_cfT * (2 / M)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans hgt hgt_le) hCcfT_pos.le) hBh_pos.le
          _ = 2 * B_h * C_cfT / M := by ring
          _ ≤ Real.pi * ε / 8 := by
              rw [div_le_div_iff₀ hM_pos (by norm_num)]
              have := (div_le_iff₀ (by positivity : 0 < Real.pi * ε)).mp hM_big2
              have hBC_nn : 0 ≤ B_h * C_cfT := mul_nonneg hBh_pos.le hCcfT_pos.le
              linarith
      have ht2 : B_h * ((T * Real.sqrt H - M) * (24 * Real.exp (-(H ^ 3)))) ≤ Real.pi * ε / 8 := by
        have hexp_le : Real.exp (-(H ^ 3)) ≤ Real.log H / (100 * H) := by
          have h1 : 100 * H ≤ Real.exp (H ^ 3) := by
            have hH2 : 100 ≤ H ^ 2 := by
              have h10 : (10 : ℝ) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
              linarith
            have h100 : 100 * H ≤ H ^ 3 := by
              calc 100 * H = H * 100 := by ring
                _ ≤ H * H ^ 2 := mul_le_mul_of_nonneg_left hH2 hH_pos.le
                _ = H ^ 3 := by ring
            linarith [Real.add_one_le_exp (H ^ 3)]
          rw [Real.exp_neg]
          calc (Real.exp (H ^ 3))⁻¹ ≤ 1 / (100 * H) := by
                rw [one_div]; exact inv_anti₀ (by positivity) h1
            _ ≤ Real.log H / (100 * H) := div_le_div_of_nonneg_right hlogH_ge1 (by positivity)
        calc B_h * ((T * Real.sqrt H - M) * (24 * Real.exp (-(H ^ 3))))
            ≤ B_h * ((T * Real.sqrt H) * (24 * (Real.log H / (100 * H)))) := by
              apply mul_le_mul_of_nonneg_left _ hBh_pos.le
              apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
                (by positivity) (by positivity)
          _ = (24 / 100) * (B_h * T) * (Real.log H / Real.sqrt H) := by
              have hsq : Real.sqrt H / H = 1 / Real.sqrt H := by
                field_simp [hH_pos.ne', hsqH_pos.ne']; exact Real.sq_sqrt hH_pos.le
              calc B_h * (T * Real.sqrt H * (24 * (Real.log H / (100 * H))))
                  = (24 / 100) * (B_h * T) * (Real.log H * (Real.sqrt H / H)) := by ring
                _ = (24 / 100) * (B_h * T) * (Real.log H / Real.sqrt H) := by rw [hsq]; ring
          _ ≤ (24 / 100) * (C_main + B_h * T + 1) * (ε / (8 * (C_main + B_h * T + 1))) := by
              apply mul_le_mul _ hlogH_div_sqH (by positivity) (by positivity)
              have : B_h * T ≤ C_main + B_h * T + 1 := by linarith [show 0 ≤ C_main + 1 by positivity]
              linarith
          _ = 3 / 100 * ε := by
              have hne : C_main + B_h * T + 1 ≠ 0 := by positivity
              field_simp [hne]; ring
          _ ≤ Real.pi * ε / 8 := by
              calc 3 / 100 * ε ≤ 3 / 8 * ε := by linarith
                _ ≤ Real.pi / 8 * ε := mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) hε.le
                _ = Real.pi * ε / 8 := by ring
      linarith
    have hbd_tail_pos : ‖∫ t in M..(T * Real.sqrt H), g_res t‖ ≤ Real.pi * ε / 4 := by
      have hsub : Set.uIcc M (T * Real.sqrt H) ⊆ Set.uIcc (-(T * Real.sqrt H)) (T * Real.sqrt H) := by
        rw [Set.uIcc_of_le hM_le_TsqH, Set.uIcc_of_le (by nlinarith)]
        exact Set.Icc_subset_Icc_left (by linarith)
      calc _ ≤ ∫ t in M..(T * Real.sqrt H), ‖g_res t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hM_le_TsqH
        _ ≤ ∫ t in M..(T * Real.sqrt H), B_h * (C_cfT * Real.exp (-(1 / 2 * t ^ 2 / 2)) + 24 * Real.exp (-(H ^ 3))) := by
            apply intervalIntegral.integral_mono_on hM_le_TsqH
              (hcont_res.mono hsub).norm.intervalIntegrable
              ((by fun_prop : Continuous fun t : ℝ => B_h * (C_cfT * Real.exp (-(1 / 2 * t ^ 2 / 2)) + 24 * Real.exp (-(H ^ 3)))).intervalIntegrable _ _)
            intro t ht
            exact hres_tail_pt t (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
        _ ≤ Real.pi * ε / 4 := htail_one
    have hbd_tail_neg : ‖∫ t in (-(T * Real.sqrt H))..(-M), g_res t‖ ≤ Real.pi * ε / 4 := by
      have hsub : Set.uIcc (-(T * Real.sqrt H)) (-M) ⊆ Set.uIcc (-(T * Real.sqrt H)) (T * Real.sqrt H) := by
        rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by nlinarith)]
        exact Set.Icc_subset_Icc_right (by linarith)
      calc _ ≤ ∫ t in (-(T * Real.sqrt H))..(-M), ‖g_res t‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ t in (-(T * Real.sqrt H))..(-M), B_h * (C_cfT * Real.exp (-(1 / 2 * t ^ 2 / 2)) + 24 * Real.exp (-(H ^ 3))) := by
            apply intervalIntegral.integral_mono_on (by linarith)
              (hcont_res.mono hsub).norm.intervalIntegrable
              ((by fun_prop : Continuous fun t : ℝ => B_h * (C_cfT * Real.exp (-(1 / 2 * t ^ 2 / 2)) + 24 * Real.exp (-(H ^ 3)))).intervalIntegrable _ _)
            intro t ht
            exact hres_tail_pt t (abs_le.mpr ⟨ht.1, by linarith [ht.2]⟩)
        _ = ∫ t in M..(T * Real.sqrt H), B_h * (C_cfT * Real.exp (-(1 / 2 * t ^ 2 / 2)) + 24 * Real.exp (-(H ^ 3))) := by
            have h := (intervalIntegral.integral_comp_neg (a := M) (b := T * Real.sqrt H)
              (f := fun t : ℝ => B_h * (C_cfT * Real.exp (-(1 / 2 * t ^ 2 / 2)) + 24 * Real.exp (-(H ^ 3))))).symm
            simp only [neg_sq] at h; exact h
        _ ≤ Real.pi * ε / 4 := htail_one
    have hbd_tails :
        ‖(2 * (Real.pi : ℂ))⁻¹ *
          ((∫ t in (-(T * Real.sqrt H))..(-M), g_res t) + (∫ t in M..(T * Real.sqrt H), g_res t))‖ ≤ ε / 4 := by
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      have hsum : ‖(∫ t in (-(T * Real.sqrt H))..(-M), g_res t) + (∫ t in M..(T * Real.sqrt H), g_res t)‖ ≤
          Real.pi * ε / 2 :=
        le_trans (norm_add_le _ _) (by linarith)
      calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (Real.pi * ε / 2) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = ε / 4 := by field_simp [Real.pi_ne_zero]; ring
    -- Combine all 3 pieces to bound ‖(I_val : ℂ) - target_C‖ ≤ ε / √H, then take .re!
    let targetC : ℂ := h 0 * ((Real.exp (-(ξ ^ 2 / (2 * a))) / Real.sqrt (2 * Real.pi * a) : ℝ) : ℂ)
    have hres_tot :
        ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-(T * Real.sqrt H))..(T * Real.sqrt H), g_res t) - targetC‖ ≤ ε := by
      rw [hsplit_res]
      have hdecomp :
          (2 * (Real.pi : ℂ))⁻¹ *
              ((∫ t in (-(T * Real.sqrt H))..(-M), g_res t) + (∫ t in (-M)..M, g_res t) +
                (∫ t in M..(T * Real.sqrt H), g_res t)) - targetC =
          (2 * (Real.pi : ℂ))⁻¹ *
              ((∫ t in (-(T * Real.sqrt H))..(-M), g_res t) + (∫ t in M..(T * Real.sqrt H), g_res t)) +
          ((2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-M)..M, g_res t) - (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-M)..M, g_lim t)) +
          ((2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-M)..M, g_lim t) - targetC) := by ring
      rw [hdecomp]
      have t1 := norm_add_le
        ((2 * (Real.pi : ℂ))⁻¹ * ((∫ t in (-(T * Real.sqrt H))..(-M), g_res t) + (∫ t in M..(T * Real.sqrt H), g_res t)) +
         ((2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-M)..M, g_res t) - (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-M)..M, g_lim t)))
        ((2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-M)..M, g_lim t) - targetC)
      have t2 := norm_add_le
        ((2 * (Real.pi : ℂ))⁻¹ * ((∫ t in (-(T * Real.sqrt H))..(-M), g_res t) + (∫ t in M..(T * Real.sqrt H), g_res t)))
        ((2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-M)..M, g_res t) - (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-M)..M, g_lim t))
      linarith
    have hIC_eq : (I_val : ℂ) - targetC / (Real.sqrt H : ℂ) =
        ((Real.sqrt H : ℂ))⁻¹ *
          ((2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-(T * Real.sqrt H))..(T * Real.sqrt H), g_res t) - targetC) := by
      have h1 : (I_val : ℂ) = ((Real.sqrt H : ℂ))⁻¹ *
          ((2 * (Real.pi : ℂ))⁻¹ * (∫ t in (-(T * Real.sqrt H))..(T * Real.sqrt H), g_res t)) := by
        dsimp only [I_val]; rw [hI_four, hscale]; ring
      rw [h1, div_eq_inv_mul]; ring
    have hnorm_final : ‖(I_val : ℂ) - targetC / (Real.sqrt H : ℂ)‖ ≤ ε / Real.sqrt H := by
      rw [hIC_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqH_pos,
        inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hres_tot hsqH_pos.le
    have hre_diff : I_val - G_val = ((I_val : ℂ) - targetC / (Real.sqrt H : ℂ)).re := by
      rw [Complex.sub_re, Complex.ofReal_re, hG_re]
    change |I_val - G_val| ≤ ε / Real.sqrt H
    rw [hre_diff]
    exact le_trans (Complex.abs_re_le_norm _) hnorm_final

end ShaTwistTails.Proofs
