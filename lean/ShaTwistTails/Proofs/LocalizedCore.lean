/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.BandlimitedBump
public import ShaTwistTails.Proofs.BlockPolys
public import ShaTwistTails.Proofs.CharPolyAlg
public import ShaTwistTails.Proofs.CharPolyOps
public import ShaTwistTails.Proofs.TaylorBlock

/-!
# Core analytic and algebraic helpers for Section 5 (Localized transfer)

Provides:
1. `C2Triple` and its submultiplicative `starBound` (`‖g‖ + ‖g'‖ + ‖g''‖/2`), with concrete
   instances for `e^{i τ s} - T_m(i τ s)` (`starBound ≤ R_i`) and `T_m(i τ s)` (`starBound ≤ U_i`);
2. `bumpF_telescope_bound`: pointwise bound on
   `|bumpF(S^{[n]} - y) - (2 π)⁻¹ ∫_{-1}^1 bumpHat τ * Re(e^{-i τ y} ∏_{h=1}^n B_h(τ)) dτ|`
   by `∑_{i=1}^n 1600 * (R_i * ∏_{h=i+1}^n U_h) / (1 + (S^{[i-1]} - y)²)`;
3. real prefix Fourier character polynomial: real `CharPoly B` evaluating to `W^{[n]} * Y * Re(e^{-i τ y} ∏_{h=1}^n B_h(τ))`,
   with length `≤ X^{b_0}` and coeffNorm `≤ 2^{n+1} * X^{b_0}`;
4. unit-interval cover bounds: finite unit-interval cover
   bounds for `1 / (1 + (x - y)²)` (with uniform constant `20`) and `1_{|x - y| > W} / (1 + (x - y)²)`
   (with uniform constant `40 / W`);
5. `one_add_sum_sq_le_prod`: `1 + (∑_{h=i}^j s_h)² ≤ 2^{j - i + 1} ∏_{h=i}^j (1 + s_h²)`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace ShaTwistTails.Proofs

/-! ## 1. Submultiplicative `C²` triples on `[-1, 1]` -/

/-- A `C²` complex-valued function on `ℝ` bundled with its first two derivatives. -/
structure C2Triple where
  f : ℝ → ℂ
  f' : ℝ → ℂ
  f'' : ℝ → ℂ
  hd1 : ∀ τ : ℝ, HasDerivAt f (f' τ) τ
  hd2 : ∀ τ : ℝ, HasDerivAt f' (f'' τ) τ
  hc2 : Continuous f''

/-- Submultiplicative `C²` bound on `[-1, 1]`: `‖f τ‖ + ‖f' τ‖ + ‖f'' τ‖ / 2 ≤ B`. -/
def C2Triple.starBound (g : C2Triple) (B : ℝ) : Prop :=
  ∀ τ ∈ Set.Icc (-1 : ℝ) 1, ‖g.f τ‖ + ‖g.f' τ‖ + ‖g.f'' τ‖ / 2 ≤ B

def C2Triple.one : C2Triple where
  f := fun _ => 1
  f' := fun _ => 0
  f'' := fun _ => 0
  hd1 := fun τ => hasDerivAt_const τ (1 : ℂ)
  hd2 := fun τ => hasDerivAt_const τ (0 : ℂ)
  hc2 := continuous_const

lemma C2Triple.one_starBound : C2Triple.one.starBound 1 := by
  intro τ _; simp [C2Triple.one]

noncomputable def C2Triple.mul (g₁ g₂ : C2Triple) : C2Triple where
  f := fun τ => g₁.f τ * g₂.f τ
  f' := fun τ => g₁.f' τ * g₂.f τ + g₁.f τ * g₂.f' τ
  f'' := fun τ => g₁.f'' τ * g₂.f τ + 2 * (g₁.f' τ * g₂.f' τ) + g₁.f τ * g₂.f'' τ
  hd1 := fun τ => (g₁.hd1 τ).fun_mul (g₂.hd1 τ)
  hd2 := fun τ => by
    have hA := (g₁.hd2 τ).fun_mul (g₂.hd1 τ)
    have hB := (g₁.hd1 τ).fun_mul (g₂.hd2 τ)
    convert hA.fun_add hB using 1; ring
  hc2 := by
    have hc1 : Continuous g₁.f := continuous_iff_continuousAt.mpr fun τ => (g₁.hd1 τ).continuousAt
    have hc1' : Continuous g₁.f' := continuous_iff_continuousAt.mpr fun τ => (g₁.hd2 τ).continuousAt
    have hc2 : Continuous g₂.f := continuous_iff_continuousAt.mpr fun τ => (g₂.hd1 τ).continuousAt
    have hc2' : Continuous g₂.f' := continuous_iff_continuousAt.mpr fun τ => (g₂.hd2 τ).continuousAt
    exact ((g₁.hc2.mul hc2).add (continuous_const.mul (hc1'.mul hc2'))).add (hc1.mul g₂.hc2)

lemma C2Triple.mul_starBound {g₁ g₂ : C2Triple} {B₁ B₂ : ℝ}
    (h1 : g₁.starBound B₁) (h2 : g₂.starBound B₂) :
    (g₁.mul g₂).starBound (B₁ * B₂) := by
  intro τ hτ
  have hb1 := h1 τ hτ
  have hb2 := h2 τ hτ
  have hB1 : 0 ≤ B₁ := le_trans (by positivity) hb1
  have hB2 : 0 ≤ B₂ := le_trans (by positivity) hb2
  dsimp only [C2Triple.mul]
  have n0 : ‖g₁.f τ * g₂.f τ‖ = ‖g₁.f τ‖ * ‖g₂.f τ‖ := norm_mul _ _
  have n1 : ‖g₁.f' τ * g₂.f τ + g₁.f τ * g₂.f' τ‖ ≤ ‖g₁.f' τ‖ * ‖g₂.f τ‖ + ‖g₁.f τ‖ * ‖g₂.f' τ‖ := by
    calc _ ≤ ‖g₁.f' τ * g₂.f τ‖ + ‖g₁.f τ * g₂.f' τ‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, norm_mul]
  have n2 : ‖g₁.f'' τ * g₂.f τ + 2 * (g₁.f' τ * g₂.f' τ) + g₁.f τ * g₂.f'' τ‖ / 2 ≤
      (‖g₁.f'' τ‖ / 2) * ‖g₂.f τ‖ + ‖g₁.f' τ‖ * ‖g₂.f' τ‖ + ‖g₁.f τ‖ * (‖g₂.f'' τ‖ / 2) := by
    have htri : ‖g₁.f'' τ * g₂.f τ + 2 * (g₁.f' τ * g₂.f' τ) + g₁.f τ * g₂.f'' τ‖ ≤
        ‖g₁.f'' τ * g₂.f τ‖ + ‖2 * (g₁.f' τ * g₂.f' τ)‖ + ‖g₁.f τ * g₂.f'' τ‖ :=
      le_trans (norm_add_le (g₁.f'' τ * g₂.f τ + 2 * (g₁.f' τ * g₂.f' τ)) (g₁.f τ * g₂.f'' τ))
        (add_le_add (norm_add_le (g₁.f'' τ * g₂.f τ) (2 * (g₁.f' τ * g₂.f' τ))) le_rfl)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_mul] at htri
    linarith
  have hprod : (‖g₁.f τ‖ + ‖g₁.f' τ‖ + ‖g₁.f'' τ‖ / 2) * (‖g₂.f τ‖ + ‖g₂.f' τ‖ + ‖g₂.f'' τ‖ / 2) ≤
      B₁ * B₂ := mul_le_mul hb1 hb2 (by positivity) hB1
  nlinarith [norm_nonneg (g₁.f' τ), norm_nonneg (g₂.f' τ), norm_nonneg (g₁.f'' τ), norm_nonneg (g₂.f'' τ)]

/-- Product of `C2Triple`s over `h ∈ Finset.Icc a b` (recursively). -/
noncomputable def C2Triple.prodRange (a b : ℕ) (g : ℕ → C2Triple) : C2Triple :=
  match b with
  | 0 => if a = 0 then g 0 else C2Triple.one
  | k + 1 =>
      if a ≤ k + 1 then (C2Triple.prodRange a k g).mul (g (k + 1)) else C2Triple.one

lemma C2Triple.prodRange_f (a b : ℕ) (g : ℕ → C2Triple) (τ : ℝ) :
    (C2Triple.prodRange a b g).f τ = ∏ h ∈ Finset.Icc a b, (g h).f τ := by
  induction b with
  | zero =>
      by_cases ha : a = 0
      · subst ha; simp [C2Triple.prodRange]
      · simp [C2Triple.prodRange, ha, C2Triple.one, Finset.Icc_eq_empty (by omega : ¬ a ≤ 0)]
  | succ k ih =>
      by_cases ha : a ≤ k + 1
      · simp only [C2Triple.prodRange, ha, ↓reduceIte, C2Triple.mul, ih]
        have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), mul_comm]
      · simp [C2Triple.prodRange, ha, C2Triple.one, Finset.Icc_eq_empty ha]

lemma C2Triple.prodRange_starBound (a b : ℕ) (g : ℕ → C2Triple) (B : ℕ → ℝ)
    (hB : ∀ h ∈ Finset.Icc a b, (g h).starBound (B h)) :
    (C2Triple.prodRange a b g).starBound (∏ h ∈ Finset.Icc a b, B h) := by
  induction b with
  | zero =>
      by_cases ha : a = 0
      · subst ha; simp only [C2Triple.prodRange, ↓reduceIte, Finset.Icc_self, Finset.prod_singleton]
        exact hB 0 (by simp)
      · simp only [C2Triple.prodRange, ha, ↓reduceIte, Finset.Icc_eq_empty (by omega : ¬ a ≤ 0),
          Finset.prod_empty]
        exact C2Triple.one_starBound
  | succ k ih =>
      by_cases ha : a ≤ k + 1
      · simp only [C2Triple.prodRange, ha, ↓reduceIte]
        have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), mul_comm]
        exact C2Triple.mul_starBound
          (ih fun h hh => hB h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
          (hB (k + 1) (Finset.mem_Icc.mpr ⟨ha, le_rfl⟩))
      · simp only [C2Triple.prodRange, ha, ↓reduceIte, Finset.Icc_eq_empty ha, Finset.prod_empty]
        exact C2Triple.one_starBound

/-- `C2Triple` for `τ ↦ taylorPolyC m (I * τ * s)` when `2 ≤ m`. -/
noncomputable def C2Triple.taylorB {m : ℕ} (hm : 2 ≤ m) (s : ℝ) : C2Triple where
  f := fun τ => taylorPolyC m (Complex.I * (τ : ℂ) * (s : ℂ))
  f' := fun τ => Complex.I * (s : ℂ) * taylorPolyC (m - 1) (Complex.I * (τ : ℂ) * (s : ℂ))
  f'' := fun τ => -(s : ℂ) ^ 2 * taylorPolyC (m - 2) (Complex.I * (τ : ℂ) * (s : ℂ))
  hd1 := fun τ => by
    have h := hasDerivAt_taylorPolyC_I (m - 1) s τ
    rwa [show m - 1 + 1 = m by omega] at h
  hd2 := fun τ => by
    have h := (hasDerivAt_taylorPolyC_I (m - 2) s τ).const_mul (Complex.I * (s : ℂ))
    rw [show m - 2 + 1 = m - 1 by omega] at h
    convert h using 1
    calc -(s : ℂ) ^ 2 * taylorPolyC (m - 2) (Complex.I * (τ : ℂ) * (s : ℂ))
        = (Complex.I * Complex.I) * (s : ℂ) ^ 2 * taylorPolyC (m - 2) (Complex.I * (τ : ℂ) * (s : ℂ)) := by
          rw [Complex.I_mul_I]; ring
      _ = Complex.I * (s : ℂ) * (Complex.I * (s : ℂ) * taylorPolyC (m - 2) (Complex.I * (τ : ℂ) * (s : ℂ))) := by ring
  hc2 := by unfold taylorPolyC; fun_prop

/-- `C2Triple` for `τ ↦ exp(I * τ * s) - taylorPolyC m (I * τ * s)` when `2 ≤ m`. -/
noncomputable def C2Triple.rem {m : ℕ} (hm : 2 ≤ m) (s : ℝ) : C2Triple where
  f := fun τ => Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) -
      taylorPolyC m (Complex.I * (τ : ℂ) * (s : ℂ))
  f' := fun τ => Complex.I * (s : ℂ) *
      (Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) -
        taylorPolyC (m - 1) (Complex.I * (τ : ℂ) * (s : ℂ)))
  f'' := fun τ => -(s : ℂ) ^ 2 *
      (Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) -
        taylorPolyC (m - 2) (Complex.I * (τ : ℂ) * (s : ℂ)))
  hd1 := fun τ => by
    have hlin : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * (s : ℂ)) (Complex.I * (s : ℂ)) τ := by
      have h1 := ((hasDerivAt_id τ).ofReal_comp.const_mul Complex.I).mul_const (s : ℂ)
      simpa using h1
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)))
        (Complex.I * (s : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ))) τ := by
      convert hlin.cexp using 1; ring
    have hB := (C2Triple.taylorB hm s).hd1 τ
    have hsub := hexp.fun_sub hB
    have hderiv : Complex.I * (s : ℂ) *
        (Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) -
          taylorPolyC (m - 1) (Complex.I * (τ : ℂ) * (s : ℂ))) =
      Complex.I * (s : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) -
        (C2Triple.taylorB hm s).f' τ := by
      dsimp only [C2Triple.taylorB]; ring
    rw [hderiv]; exact hsub
  hd2 := fun τ => by
    have hlin : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * (s : ℂ)) (Complex.I * (s : ℂ)) τ := by
      have h1 := ((hasDerivAt_id τ).ofReal_comp.const_mul Complex.I).mul_const (s : ℂ)
      simpa using h1
    have hexp : HasDerivAt (fun t : ℝ => Complex.I * (s : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)))
        (-(s : ℂ) ^ 2 * Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ))) τ := by
      have h1 := (hlin.cexp).const_mul (Complex.I * (s : ℂ))
      convert h1 using 1
      calc -(s : ℂ) ^ 2 * Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ))
          = (Complex.I * Complex.I) * (s : ℂ) ^ 2 * Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) := by
            rw [Complex.I_mul_I]; ring
        _ = Complex.I * (s : ℂ) * (Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) * (Complex.I * (s : ℂ))) := by ring
    have hB := (C2Triple.taylorB hm s).hd2 τ
    have hsub := hexp.fun_sub hB
    have hfun : (fun t : ℝ => Complex.I * (s : ℂ) *
        (Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)) -
          taylorPolyC (m - 1) (Complex.I * (t : ℂ) * (s : ℂ)))) =
      fun t : ℝ => Complex.I * (s : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)) -
        (C2Triple.taylorB hm s).f' t := by
      funext t; dsimp only [C2Triple.taylorB]; ring
    rw [hfun]; convert hsub using 1; dsimp only [C2Triple.taylorB]; ring
  hc2 := by unfold taylorPolyC; fun_prop

/-- Star-norm bound for `C2Triple.rem`: bounded by `3^m / (m - 2)! * (1 + s^{m + 2})` for even `m ≥ 2`! -/
lemma C2Triple.rem_starBound {m : ℕ} (hm : 2 ≤ m) (heven : Even m) (s : ℝ) :
    (C2Triple.rem hm s).starBound (3 ^ m / (Nat.factorial (m - 2) : ℝ) * (1 + s ^ (m + 2))) := by
  intro τ hτ
  have hτ1 : |τ| ≤ 1 := abs_le.mpr ⟨hτ.1, hτ.2⟩
  dsimp only [C2Triple.rem]
  have hrew : ∀ k : ℕ, ‖Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) -
      taylorPolyC k (Complex.I * (τ : ℂ) * (s : ℂ))‖ ≤ |s| ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
    intro k
    have h1 := norm_cexp_sub_taylorPolyC_I_le k (τ * s)
    have harg : Complex.I * (τ : ℂ) * (s : ℂ) = Complex.I * ((τ * s : ℝ) : ℂ) := by push_cast; ring
    rw [harg]
    refine le_trans h1 (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    rw [abs_mul, mul_pow]
    exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg s) _) (pow_le_one₀ (abs_nonneg τ) hτ1)
  have hfac_mono : ∀ k : ℕ, m - 2 ≤ k → (Nat.factorial (m - 2) : ℝ) ≤ (Nat.factorial k : ℝ) :=
    fun k hk => by exact_mod_cast Nat.factorial_le hk
  have hfac_pos : (0 : ℝ) < (Nat.factorial (m - 2) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have b0 : ‖Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) - taylorPolyC m (Complex.I * (τ : ℂ) * (s : ℂ))‖ ≤
      |s| ^ (m + 1) / (Nat.factorial (m - 2) : ℝ) :=
    le_trans (hrew m) (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg s) _) hfac_pos (hfac_mono (m + 1) (by omega)))
  have b1 : ‖Complex.I * (s : ℂ) * (Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) -
      taylorPolyC (m - 1) (Complex.I * (τ : ℂ) * (s : ℂ)))‖ ≤
      |s| ^ (m + 1) / (Nat.factorial (m - 2) : ℝ) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := hrew (m - 1)
    rw [show m - 1 + 1 = m by omega] at h
    calc |s| * _ ≤ |s| * (|s| ^ m / (Nat.factorial m : ℝ)) := mul_le_mul_of_nonneg_left h (abs_nonneg s)
      _ = |s| ^ (m + 1) / (Nat.factorial m : ℝ) := by rw [pow_succ']; ring
      _ ≤ |s| ^ (m + 1) / (Nat.factorial (m - 2) : ℝ) :=
          div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg s) _) hfac_pos (hfac_mono m (by omega))
  have b2 : ‖-(s : ℂ) ^ 2 * (Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) -
      taylorPolyC (m - 2) (Complex.I * (τ : ℂ) * (s : ℂ)))‖ / 2 ≤
      |s| ^ (m + 1) / (Nat.factorial (m - 2) : ℝ) := by
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have h := hrew (m - 2)
    rw [show m - 2 + 1 = m - 1 by omega] at h
    have hexp : |s| ^ 2 * |s| ^ (m - 1) = |s| ^ (m + 1) := by rw [← pow_add, show 2 + (m - 1) = m + 1 by omega]
    calc |s| ^ 2 * _ / 2 ≤ |s| ^ 2 * (|s| ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (by norm_num)
      _ = |s| ^ (m + 1) / (Nat.factorial (m - 1) : ℝ) / 2 := by rw [← mul_div_assoc, hexp]
      _ ≤ |s| ^ (m + 1) / (Nat.factorial (m - 2) : ℝ) / 2 :=
          div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg s) _) hfac_pos (hfac_mono (m - 1) (by omega)))
            (by norm_num)
      _ ≤ |s| ^ (m + 1) / (Nat.factorial (m - 2) : ℝ) := by
          have hnn : 0 ≤ |s| ^ (m + 1) / (Nat.factorial (m - 2) : ℝ) := by positivity
          linarith
  have hpow_le : |s| ^ (m + 1) ≤ 1 + s ^ (m + 2) := by
    obtain ⟨k, hk⟩ := heven
    have hs_eq : s ^ (m + 2) = |s| ^ (m + 2) := by
      rw [hk, show k + k + 2 = 2 * (k + 1) by omega, pow_mul, pow_mul, sq_abs]
    rw [hs_eq]
    rcases le_or_gt |s| 1 with h1 | h1
    · have : |s| ^ (m + 1) ≤ 1 := pow_le_one₀ (abs_nonneg s) h1
      linarith [pow_nonneg (abs_nonneg s) (m + 2)]
    · have : |s| ^ (m + 1) ≤ |s| ^ (m + 2) := pow_le_pow_right₀ h1.le (Nat.le_succ _)
      linarith
  have h3_le : (3 : ℝ) ≤ 3 ^ m := by
    calc (3 : ℝ) = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsum : |s| ^ (m + 1) / (Nat.factorial (m - 2) : ℝ) +
      |s| ^ (m + 1) / (Nat.factorial (m - 2) : ℝ) +
      |s| ^ (m + 1) / (Nat.factorial (m - 2) : ℝ) =
      3 / (Nat.factorial (m - 2) : ℝ) * |s| ^ (m + 1) := by ring
  calc _ ≤ 3 / (Nat.factorial (m - 2) : ℝ) * |s| ^ (m + 1) := by linarith
    _ ≤ 3 ^ m / (Nat.factorial (m - 2) : ℝ) * (1 + s ^ (m + 2)) :=
        mul_le_mul (div_le_div_of_nonneg_right h3_le hfac_pos.le) hpow_le (pow_nonneg (abs_nonneg s) _) (by positivity)

/-- Star-norm bound for `C2Triple.taylorB`: bounded by `2 (1 + s²) + R_i` for even `m ≥ 2`! -/
lemma C2Triple.taylorB_starBound {m : ℕ} (hm : 2 ≤ m) (heven : Even m) (s : ℝ) :
    (C2Triple.taylorB hm s).starBound
      (2 * (1 + s ^ 2) + 3 ^ m / (Nat.factorial (m - 2) : ℝ) * (1 + s ^ (m + 2))) := by
  intro τ hτ
  have hrem := C2Triple.rem_starBound hm heven s τ hτ
  dsimp only [C2Triple.taylorB, C2Triple.rem] at hrem ⊢
  have hexp1 : ‖Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ))‖ = 1 := by
    have harg : Complex.I * (τ : ℂ) * (s : ℂ) = ((τ * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have n0 : ‖taylorPolyC m (Complex.I * (τ : ℂ) * (s : ℂ))‖ ≤
      1 + ‖Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) - taylorPolyC m (Complex.I * (τ : ℂ) * (s : ℂ))‖ := by
    have := norm_sub_le (Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)))
      (Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) - taylorPolyC m (Complex.I * (τ : ℂ) * (s : ℂ)))
    rw [sub_sub_cancel, hexp1] at this; exact this
  have n1 : ‖Complex.I * (s : ℂ) * taylorPolyC (m - 1) (Complex.I * (τ : ℂ) * (s : ℂ))‖ ≤
      |s| + ‖Complex.I * (s : ℂ) * (Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) -
        taylorPolyC (m - 1) (Complex.I * (τ : ℂ) * (s : ℂ)))‖ := by
    have h1 := norm_sub_le (Complex.I * (s : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)))
      (Complex.I * (s : ℂ) * (Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) -
        taylorPolyC (m - 1) (Complex.I * (τ : ℂ) * (s : ℂ))))
    have hsimp : Complex.I * (s : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) -
        Complex.I * (s : ℂ) * (Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) -
          taylorPolyC (m - 1) (Complex.I * (τ : ℂ) * (s : ℂ))) =
        Complex.I * (s : ℂ) * taylorPolyC (m - 1) (Complex.I * (τ : ℂ) * (s : ℂ)) := by ring
    have hexp_n1 : ‖Complex.I * (s : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ))‖ = |s| := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hexp1, mul_one]
    rw [hsimp, hexp_n1] at h1
    exact h1
  have n2 : ‖-(s : ℂ) ^ 2 * taylorPolyC (m - 2) (Complex.I * (τ : ℂ) * (s : ℂ))‖ / 2 ≤
      s ^ 2 / 2 + ‖-(s : ℂ) ^ 2 * (Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) -
        taylorPolyC (m - 2) (Complex.I * (τ : ℂ) * (s : ℂ)))‖ / 2 := by
    have h1 := norm_sub_le (-(s : ℂ) ^ 2 * Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)))
      (-(s : ℂ) ^ 2 * (Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) -
        taylorPolyC (m - 2) (Complex.I * (τ : ℂ) * (s : ℂ))))
    have hsimp : -(s : ℂ) ^ 2 * Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) -
        -(s : ℂ) ^ 2 * (Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ)) -
          taylorPolyC (m - 2) (Complex.I * (τ : ℂ) * (s : ℂ))) =
        -(s : ℂ) ^ 2 * taylorPolyC (m - 2) (Complex.I * (τ : ℂ) * (s : ℂ)) := by ring
    have hexp_n2 : ‖-(s : ℂ) ^ 2 * Complex.exp (Complex.I * (τ : ℂ) * (s : ℂ))‖ = s ^ 2 := by
      rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hexp1, mul_one]
    rw [hsimp, hexp_n2] at h1
    linarith
  have hs_le : 1 + |s| + s ^ 2 / 2 ≤ 2 * (1 + s ^ 2) := by
    have : |s| ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg (|s| - 1), sq_abs s]
    linarith [sq_nonneg s]
  linarith

/-! ## 2. Applying `ibp_two_step_bound` to `bumpHat` and backwards telescoping -/

/-- Two-step IBP bound specialized to `bumpHat` on `[-1, 1]`:
for any `C2Triple` `G` with `G.starBound B` (`B ≥ 0`),
`‖(2 π)⁻¹ ∫_{-1}^1 bumpHat τ * G.f τ * exp(I * τ * x) dτ‖ ≤ 1600 * B / (1 + x²)`. -/
theorem bumpHat_ibp_bound (G : C2Triple) {B : ℝ} (hB : G.starBound B) (x : ℝ) :
    ‖(2 * (Real.pi : ℂ))⁻¹ *
      ∫ τ in (-1 : ℝ)..1, bumpHat τ * G.f τ * Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ))‖ ≤
    3000 * B / (1 + x ^ 2) := by
  have hB_nn : 0 ≤ B := le_trans (by positivity) (hB 0 ⟨by norm_num, by norm_num⟩)
  let h : ℝ → ℂ := bumpHat
  let h' : ℝ → ℂ := fun τ => ((8 * Real.pi * bumpKernel' τ : ℝ) : ℂ)
  let h'' : ℝ → ℂ := fun τ => ((8 * Real.pi * bumpKernel'' τ : ℝ) : ℂ)
  have hh1 : ∀ τ ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt h (h' τ) τ := fun τ _ => by
    have h1 := ((hasDerivAt_bumpKernel τ).const_mul (8 * Real.pi)).ofReal_comp
    have hfun : (fun y : ℝ => ((8 * Real.pi * bumpKernel y : ℝ) : ℂ)) = h := by
      funext y; simp [h, bumpHat]
    rw [hfun] at h1; exact h1
  have hh2 : ∀ τ ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt h' (h'' τ) τ := fun τ _ => by
    have h1 := ((hasDerivAt_bumpKernel' τ).const_mul (8 * Real.pi)).ofReal_comp
    exact h1
  have hh2_cont : ContinuousOn h'' (Set.uIcc (-1 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_bumpKernel'')).continuousOn
  have hh_bdry0 : h (-1) = 0 ∧ h 1 = 0 := by
    simp [h, bumpHat, bumpKernel_bdry.1, bumpKernel_bdry.2]
  have hh_bdry1 : h' (-1) = 0 ∧ h' 1 = 0 := by
    simp [h', bumpKernel'_bdry.1, bumpKernel'_bdry.2]
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hMh0 : ∀ τ ∈ Set.uIcc (-1 : ℝ) 1, ‖h τ‖ ≤ 64 := fun τ hτ => by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
    have ha : |τ| ≤ 1 := abs_le.mpr ⟨hτ.1, hτ.2⟩
    have h1m : |(1 - |τ|)| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith [abs_nonneg τ]
    dsimp only [h, bumpHat, bumpKernel]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 8 * Real.pi)]
    have hker : |(1 - |τ|) * Real.cos (Real.pi * τ) + Real.sin (Real.pi * |τ|) / Real.pi| ≤ 2 := by
      have t1 : |(1 - |τ|) * Real.cos (Real.pi * τ)| ≤ 1 := by
        rw [abs_mul]; calc _ ≤ 1 * 1 := mul_le_mul h1m (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
          _ = 1 := one_mul 1
      have t2 : |Real.sin (Real.pi * |τ|) / Real.pi| ≤ 1 := by
        rw [abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
        linarith [Real.abs_sin_le_one (Real.pi * |τ|)]
      linarith [abs_add_le ((1 - |τ|) * Real.cos (Real.pi * τ)) (Real.sin (Real.pi * |τ|) / Real.pi)]
    calc 8 * Real.pi * |(1 - |τ|) * Real.cos (Real.pi * τ) + Real.sin (Real.pi * |τ|) / Real.pi|
        ≤ 8 * 4 * 2 := mul_le_mul (by linarith) hker (abs_nonneg _) (by norm_num)
      _ = 64 := by norm_num
  have hMh1 : ∀ τ ∈ Set.uIcc (-1 : ℝ) 1, ‖h' τ‖ ≤ 128 := fun τ hτ => by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
    dsimp only [h', bumpKernel']
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 8 * Real.pi),
      abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos]
    have h1m : |(1 - |τ|)| ≤ 1 := by
      have ha : |τ| ≤ 1 := abs_le.mpr ⟨hτ.1, hτ.2⟩
      rw [abs_of_nonneg (by linarith)]; linarith [abs_nonneg τ]
    have hsin : |Real.sin (Real.pi * τ)| ≤ 1 := Real.abs_sin_le_one _
    have hmul : 8 * Real.pi * (Real.pi * |(1 - |τ|)| * |Real.sin (Real.pi * τ)|) ≤ 8 * 4 * (4 * 1 * 1) := by
      have h1 : Real.pi * |(1 - |τ|)| * |Real.sin (Real.pi * τ)| ≤ 4 * 1 * 1 :=
        mul_le_mul (mul_le_mul hpi4.le h1m (abs_nonneg _) (by norm_num)) hsin (abs_nonneg _) (by norm_num)
      exact mul_le_mul (by linarith) h1 (by positivity) (by norm_num)
    linarith
  have hMh2 : ∀ τ ∈ Set.uIcc (-1 : ℝ) 1, ‖h'' τ‖ ≤ 640 := fun τ hτ => by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
    dsimp only [h'', bumpKernel'']
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 8 * Real.pi)]
    have h1m : |(1 - |τ|)| ≤ 1 := by
      have ha : |τ| ≤ 1 := abs_le.mpr ⟨hτ.1, hτ.2⟩
      rw [abs_of_nonneg (by linarith)]; linarith [abs_nonneg τ]
    have hsub : |Real.pi * Real.sin (Real.pi * |τ|) - Real.pi ^ 2 * (1 - |τ|) * Real.cos (Real.pi * τ)| ≤ 20 := by
      have t1 : |Real.pi * Real.sin (Real.pi * |τ|)| ≤ 4 := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        calc Real.pi * |Real.sin (Real.pi * |τ|)| ≤ 4 * 1 := mul_le_mul hpi4.le (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
          _ = 4 := mul_one _
      have t2 : |Real.pi ^ 2 * (1 - |τ|) * Real.cos (Real.pi * τ)| ≤ 16 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg Real.pi)]
        have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos]
        calc Real.pi ^ 2 * |(1 - |τ|)| * |Real.cos (Real.pi * τ)| ≤ 16 * 1 * 1 :=
              mul_le_mul (mul_le_mul hpi2 h1m (abs_nonneg _) (by norm_num)) (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
          _ = 16 := by norm_num
      linarith [abs_sub (Real.pi * Real.sin (Real.pi * |τ|)) (Real.pi ^ 2 * (1 - |τ|) * Real.cos (Real.pi * τ))]
    have hmul : 8 * Real.pi * |Real.pi * Real.sin (Real.pi * |τ|) - Real.pi ^ 2 * (1 - |τ|) * Real.cos (Real.pi * τ)| ≤
        8 * 4 * 20 := mul_le_mul (by linarith) hsub (abs_nonneg _) (by norm_num)
    linarith
  have hMG0 : ∀ τ ∈ Set.uIcc (-1 : ℝ) 1, ‖G.f τ‖ ≤ B := fun τ hτ => by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
    linarith [hB τ hτ, norm_nonneg (G.f' τ), norm_nonneg (G.f'' τ)]
  have hMG1 : ∀ τ ∈ Set.uIcc (-1 : ℝ) 1, ‖G.f' τ‖ ≤ B := fun τ hτ => by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
    linarith [hB τ hτ, norm_nonneg (G.f τ), norm_nonneg (G.f'' τ)]
  have hMG2 : ∀ τ ∈ Set.uIcc (-1 : ℝ) 1, ‖G.f'' τ‖ ≤ 2 * B := fun τ hτ => by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
    linarith [hB τ hτ, norm_nonneg (G.f τ), norm_nonneg (G.f' τ)]
  have hibp := ibp_two_step_bound (T := 1) (by norm_num) h h' h'' G.f G.f' G.f''
    hh1 hh2 hh2_cont hh_bdry0 hh_bdry1 (fun τ _ => G.hd1 τ) (fun τ _ => G.hd2 τ) G.hc2.continuousOn
    hMh0 hMh1 hMh2 hMG0 hMG1 hMG2 (by norm_num) (by norm_num) (by norm_num)
    hB_nn hB_nn (by linarith) x
  rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  have hconst : (2 * Real.pi)⁻¹ * (4 * 1 * max (64 : ℝ) (640 + 2 * 128 + 64) * (B + B + 2 * B)) ≤ 3000 * B := by
    have hmax : max (64 : ℝ) (640 + 2 * 128 + 64) = 960 := by norm_num
    rw [hmax]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hinv : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    calc (2 * Real.pi)⁻¹ * (4 * 1 * 960 * (B + B + 2 * B))
        = (2 * Real.pi)⁻¹ * (15360 * B) := by ring
      _ ≤ (1 / 6) * (15360 * B) := mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = 2560 * B := by ring
      _ ≤ 3000 * B := by linarith
  calc (2 * Real.pi)⁻¹ * ‖∫ τ in (-1 : ℝ)..1, h τ * G.f τ * Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ))‖
      ≤ (2 * Real.pi)⁻¹ * (4 * 1 * max (64 : ℝ) (640 + 2 * 128 + 64) * (B + B + 2 * B) / (1 + x ^ 2)) :=
        mul_le_mul_of_nonneg_left hibp (by positivity)
    _ = ((2 * Real.pi)⁻¹ * (4 * 1 * max (64 : ℝ) (640 + 2 * 128 + 64) * (B + B + 2 * B))) / (1 + x ^ 2) := by ring
    _ ≤ 3000 * B / (1 + x ^ 2) := div_le_div_of_nonneg_right hconst (by positivity)

/-- Pointwise backwards block-by-block Fourier telescoping bound for `bumpF (S^{[n]} - y)`:
replacing `exp(i τ S_h)` by `B_h(τ) = taylorPolyC m_h (i τ S_h)` in order `n, n-1, ..., 1` gives
`|bumpF (S^{[n]} - y) - ((2 π)⁻¹ ∫_{-1}^1 bumpHat τ * e^{-i τ y} ∏_{h=1}^n B_h(τ) dτ).re| ≤
  ∑_{i=1}^n 3000 * (R_i * ∏_{h=i+1}^n U_h) / (1 + (S^{[i-1]} - y)²)`! -/
theorem bumpF_telescope_bound (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    {X : ℝ} (hH : 0 < logLog X) (lam : ℝ) (j n : ℕ) (y : ℝ) (χ : ℕ → ℤ) :
    let Bfun : ℕ → ℝ → ℂ := fun h τ =>
      taylorPolyC (blockM (logLog X) h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ))
    |bumpF (prefixS E B X lam j n χ - y) -
      ((2 * (Real.pi : ℂ))⁻¹ *
        ∫ τ in (-1 : ℝ)..1, bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
          ∏ h ∈ Finset.Icc 1 n, Bfun h τ).re| ≤
      ∑ i ∈ Finset.Icc 1 n,
        3000 * ((polyBlockR E B hB X lam j i 3).eval χ *
          ∏ h ∈ Finset.Icc (i + 1) n, (polyBlockU E B hB X lam j h 2 3).eval χ) /
          (1 + (prefixS E B X lam j (i - 1) χ - y) ^ 2) := by
  intro Bfun
  -- Step 1: Algebraic telescoping identity for each τ ∈ ℝ:
  -- e^{i τ (S^{[n]} - y)} - e^{-i τ y} ∏_{h=1}^n B_h(τ)
  -- = ∑_{i=1}^n (e^{i τ S_i} - B_i(τ)) * (∏_{h=i+1}^n B_h(τ)) * e^{i τ (S^{[i-1]} - y)}
  have htele_pt : ∀ τ : ℝ,
      Complex.exp (Complex.I * (τ : ℂ) * ((prefixS E B X lam j n χ - y : ℝ) : ℂ)) -
      Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) * ∏ h ∈ Finset.Icc 1 n, Bfun h τ =
      ∑ i ∈ Finset.Icc 1 n,
        ((Complex.exp (Complex.I * (τ : ℂ) * (blockS E B X lam j i χ : ℂ)) - Bfun i τ) *
          ∏ h ∈ Finset.Icc (i + 1) n, Bfun h τ) *
          Complex.exp (Complex.I * (τ : ℂ) * ((prefixS E B X lam j (i - 1) χ - y : ℝ) : ℂ)) := by
    intro τ
    -- Write as telescoping sum ∑_{i=1}^n (T_i - T_{i-1}) where
    -- T_k = e^{i τ (S^{[k]} - y)} * ∏_{h=k+1}^n B_h(τ)!
    let Tseq : ℕ → ℂ := fun k =>
      Complex.exp (Complex.I * (τ : ℂ) * ((prefixS E B X lam j k χ - y : ℝ) : ℂ)) *
        ∏ h ∈ Finset.Icc (k + 1) n, Bfun h τ
    have hstep : ∀ i ∈ Finset.Icc 1 n,
        Tseq i - Tseq (i - 1) =
          ((Complex.exp (Complex.I * (τ : ℂ) * (blockS E B X lam j i χ : ℂ)) - Bfun i τ) *
            ∏ h ∈ Finset.Icc (i + 1) n, Bfun h τ) *
            Complex.exp (Complex.I * (τ : ℂ) * ((prefixS E B X lam j (i - 1) χ - y : ℝ) : ℂ)) := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
      have hS_step : prefixS E B X lam j i χ = prefixS E B X lam j (i - 1) χ + blockS E B X lam j i χ := by
        unfold prefixS
        have hIcc : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp; omega), add_comm]
      have hP_step : ∏ h ∈ Finset.Icc (i - 1 + 1) n, Bfun h τ =
          Bfun i τ * ∏ h ∈ Finset.Icc (i + 1) n, Bfun h τ := by
        rw [show i - 1 + 1 = i by omega]
        have hIcc : Finset.Icc i n = insert i (Finset.Icc (i + 1) n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp)]
      dsimp only [Tseq]
      rw [hS_step, hP_step]
      have hexp : Complex.exp (Complex.I * (τ : ℂ) * ((prefixS E B X lam j (i - 1) χ + blockS E B X lam j i χ - y : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (τ : ℂ) * (blockS E B X lam j i χ : ℂ)) *
          Complex.exp (Complex.I * (τ : ℂ) * ((prefixS E B X lam j (i - 1) χ - y : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    have htele_sum : ∑ i ∈ Finset.Icc 1 n, (Tseq i - Tseq (i - 1)) = Tseq n - Tseq 0 := by
      have hall : ∀ (f : ℕ → ℂ) (m : ℕ), ∑ i ∈ Finset.Icc 1 m, (f i - f (i - 1)) = f m - f 0 := by
        intro f m; induction m with
        | zero => simp [Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0))]
        | succ m ih =>
            have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel, ih]; ring
      exact hall Tseq n
    have hTn : Tseq n = Complex.exp (Complex.I * (τ : ℂ) * ((prefixS E B X lam j n χ - y : ℝ) : ℂ)) := by
      dsimp only [Tseq]
      rw [Finset.Icc_eq_empty (by omega : ¬ (n + 1 ≤ n)), Finset.prod_empty, mul_one]
    have hT0 : Tseq 0 = Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) * ∏ h ∈ Finset.Icc 1 n, Bfun h τ := by
      dsimp only [Tseq]
      have hS0 : prefixS E B X lam j 0 χ = 0 := by
        unfold prefixS; simp [Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0))]
      rw [hS0]
      congr 1; congr 1; push_cast; ring
    rw [← hTn, ← hT0, ← htele_sum]
    exact Finset.sum_congr rfl fun i hi => hstep i hi
  -- Step 2: Multiply by (2 π)⁻¹ * bumpHat τ, integrate over [-1, 1], and bound each term via bumpHat_ibp_bound!
  have hcont_bumpHat : Continuous bumpHat :=
    Complex.continuous_ofReal.comp (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun τ => (hasDerivAt_bumpKernel τ).continuousAt))
  have hdiff_C :
      (bumpF (prefixS E B X lam j n χ - y) : ℂ) -
        (2 * (Real.pi : ℂ))⁻¹ *
          ∫ τ in (-1 : ℝ)..1, bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
            ∏ h ∈ Finset.Icc 1 n, Bfun h τ =
      ∑ i ∈ Finset.Icc 1 n,
        (2 * (Real.pi : ℂ))⁻¹ *
          ∫ τ in (-1 : ℝ)..1,
            bumpHat τ *
              ((Complex.exp (Complex.I * (τ : ℂ) * (blockS E B X lam j i χ : ℂ)) - Bfun i τ) *
                ∏ h ∈ Finset.Icc (i + 1) n, Bfun h τ) *
              Complex.exp (Complex.I * (τ : ℂ) * ((prefixS E B X lam j (i - 1) χ - y : ℝ) : ℂ)) := by
    rw [bumpF_fourier, ← mul_sub, ← Finset.mul_sum]
    congr 1
    have hcont1 : Continuous fun τ : ℝ =>
        bumpHat τ * Complex.exp (Complex.I * (τ : ℂ) * ((prefixS E B X lam j n χ - y : ℝ) : ℂ)) :=
      hcont_bumpHat.mul (by fun_prop)
    have hB_cont : ∀ h : ℕ, Continuous (Bfun h) := fun h => by dsimp only [Bfun]; unfold taylorPolyC; fun_prop
    have hcont2 : Continuous fun τ : ℝ =>
        bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) * ∏ h ∈ Finset.Icc 1 n, Bfun h τ :=
      (hcont_bumpHat.mul (by fun_prop)).mul (continuous_finset_prod _ fun h _ => hB_cont h)
    rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable (-1) 1) (hcont2.intervalIntegrable (-1) 1)]
    rw [← intervalIntegral.integral_finset_sum]
    · apply intervalIntegral.integral_congr; intro τ _
      calc bumpHat τ * Complex.exp (Complex.I * (τ : ℂ) * ((prefixS E B X lam j n χ - y : ℝ) : ℂ)) -
            bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) * ∏ h ∈ Finset.Icc 1 n, Bfun h τ
          = bumpHat τ * (Complex.exp (Complex.I * (τ : ℂ) * ((prefixS E B X lam j n χ - y : ℝ) : ℂ)) -
              Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) * ∏ h ∈ Finset.Icc 1 n, Bfun h τ) := by ring
        _ = bumpHat τ * ∑ i ∈ Finset.Icc 1 n,
              ((Complex.exp (Complex.I * (τ : ℂ) * (blockS E B X lam j i χ : ℂ)) - Bfun i τ) *
                ∏ h ∈ Finset.Icc (i + 1) n, Bfun h τ) *
                Complex.exp (Complex.I * (τ : ℂ) * ((prefixS E B X lam j (i - 1) χ - y : ℝ) : ℂ)) := by
            rw [htele_pt τ]
        _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    · intro i _
      have hci : Continuous fun τ : ℝ =>
          bumpHat τ *
            ((Complex.exp (Complex.I * (τ : ℂ) * (blockS E B X lam j i χ : ℂ)) - Bfun i τ) *
              ∏ h ∈ Finset.Icc (i + 1) n, Bfun h τ) *
            Complex.exp (Complex.I * (τ : ℂ) * ((prefixS E B X lam j (i - 1) χ - y : ℝ) : ℂ)) :=
        (hcont_bumpHat.mul (((by fun_prop : Continuous fun τ : ℝ =>
          Complex.exp (Complex.I * (τ : ℂ) * (blockS E B X lam j i χ : ℂ))).sub (hB_cont i)).mul
            (continuous_finset_prod _ fun h _ => hB_cont h))).mul (by fun_prop)
      exact hci.intervalIntegrable (-1) 1
  have hre_eq :
      bumpF (prefixS E B X lam j n χ - y) -
        ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ τ in (-1 : ℝ)..1, bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
            ∏ h ∈ Finset.Icc 1 n, Bfun h τ).re =
      ((bumpF (prefixS E B X lam j n χ - y) : ℂ) -
        (2 * (Real.pi : ℂ))⁻¹ *
          ∫ τ in (-1 : ℝ)..1, bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
            ∏ h ∈ Finset.Icc 1 n, Bfun h τ).re := by simp
  rw [hre_eq]
  refine le_trans (Complex.abs_re_le_norm _) ?_
  rw [hdiff_C]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i hi => ?_)
  -- Apply bumpHat_ibp_bound to G = (C2Triple.rem i).mul (C2Triple.prodRange (i+1) n taylorB)!
  let G : C2Triple :=
    (C2Triple.rem (blockM_ge_two hH i) (blockS E B X lam j i χ)).mul
      (C2Triple.prodRange (i + 1) n fun h =>
        C2Triple.taylorB (blockM_ge_two hH h) (blockS E B X lam j h χ))
  have hG_f : ∀ τ : ℝ, G.f τ =
      (Complex.exp (Complex.I * (τ : ℂ) * (blockS E B X lam j i χ : ℂ)) - Bfun i τ) *
        ∏ h ∈ Finset.Icc (i + 1) n, Bfun h τ := fun τ => by
    dsimp only [G, C2Triple.mul, C2Triple.rem, Bfun]
    rw [C2Triple.prodRange_f]
    rfl
  have hG_bd : G.starBound
      ((polyBlockR E B hB X lam j i 3).eval χ *
        ∏ h ∈ Finset.Icc (i + 1) n, (polyBlockU E B hB X lam j h 2 3).eval χ) := by
    apply C2Triple.mul_starBound
    · rw [polyBlockR_eval]
      exact C2Triple.rem_starBound (blockM_ge_two hH i) (blockM_even (logLog X) i) _
    · apply C2Triple.prodRange_starBound
      intro h _
      rw [polyBlockU_eval, polyBlockR_eval]
      exact C2Triple.taylorB_starBound (blockM_ge_two hH h) (blockM_even (logLog X) h) _
  have hibp := bumpHat_ibp_bound G hG_bd (prefixS E B X lam j (i - 1) χ - y)
  simpa [hG_f] using hibp

/-! ## 3. Real/Imaginary `CharPoly` pair for `W^{[n]} * Y * Re(e^{-i τ y} ∏_{h=1}^n B_h(τ))` -/

/-- Recursive pair `(P_re, P_im)` of `CharPoly B`s evaluating to the real and imaginary parts of
`e^{-i τ y} * Y * ∏_{h=1}^n (W_h / Z_h) B_h(τ)`. -/
noncomputable def polyPrefixBPair (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X u lam : ℝ) (r : Fin 2) (j : ℕ) (Y : CharPoly B) (y τ : ℝ) : ℕ → CharPoly B × CharPoly B
  | 0 => (charPolySmul (Real.cos (τ * y)) Y, charPolySmul (-Real.sin (τ * y)) Y)
  | n + 1 =>
      let prev := polyPrefixBPair E B hB X u lam r j Y y τ n
      let Bre := charPolyMul hB (polyBlockWNorm E B hB X u lam r j (n + 1))
        (polyBlockB_re E B hB X lam j (n + 1) τ)
      let Bim := charPolyMul hB (polyBlockWNorm E B hB X u lam r j (n + 1))
        (polyBlockB_im E B hB X lam j (n + 1) τ)
      (charPolyAdd (charPolyMul hB prev.1 Bre) (charPolySmul (-1) (charPolyMul hB prev.2 Bim)),
       charPolyAdd (charPolyMul hB prev.1 Bim) (charPolyMul hB prev.2 Bre))

lemma polyPrefixBPair_eval (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X u lam : ℝ) (r : Fin 2) (j : ℕ) (Y : CharPoly B) (y τ : ℝ) (n : ℕ) (χ : ℕ → ℤ) :
    ((polyPrefixBPair E B hB X u lam r j Y y τ n).1.eval χ : ℂ) +
      ((polyPrefixBPair E B hB X u lam r j Y y τ n).2.eval χ : ℂ) * Complex.I =
    (prefixWNorm E B X u lam r j n χ : ℂ) * (Y.eval χ : ℂ) *
      Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
      ∏ h ∈ Finset.Icc 1 n,
        taylorPolyC (blockM (logLog X) h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ)) := by
  induction n with
  | zero =>
      simp only [polyPrefixBPair, charPolySmul_eval, prefixWNorm,
        Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0)), Finset.prod_empty, Complex.ofReal_one,
        one_mul, mul_one]
      have hexp : Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) =
          (Real.cos (τ * y) : ℂ) + (-Real.sin (τ * y) : ℂ) * Complex.I := by
        have hrew : -Complex.I * (τ : ℂ) * (y : ℂ) = ((-(τ * y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hrew, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hexp]; push_cast; ring
  | succ m ih =>
      dsimp only [polyPrefixBPair]
      simp only [charPolyAdd_eval, charPolySmul_eval, charPolyMul_eval, polyBlockWNorm_eval]
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hW_step : prefixWNorm E B X u lam r j (m + 1) χ =
          prefixWNorm E B X u lam r j m χ * blockWNorm E B X u lam r j (m + 1) χ := by
        unfold prefixWNorm; rw [hIcc, Finset.prod_insert (by simp), mul_comm]
      rw [hW_step, hIcc, Finset.prod_insert (by simp)]
      have hB_ev := polyBlockB_eval E B hB X lam j (m + 1) τ χ
      set pr := ((polyPrefixBPair E B hB X u lam r j Y y τ m).1.eval χ : ℂ)
      set pi := ((polyPrefixBPair E B hB X u lam r j Y y τ m).2.eval χ : ℂ)
      set br := ((polyBlockB_re E B hB X lam j (m + 1) τ).eval χ : ℂ)
      set bi := ((polyBlockB_im E B hB X lam j (m + 1) τ).eval χ : ℂ)
      set w := (blockWNorm E B X u lam r j (m + 1) χ : ℂ)
      have hprod_id :
          ((pr * (w * br) + (-1 : ℂ) * (pi * (w * bi))) + (pr * (w * bi) + pi * (w * br)) * Complex.I) =
          (pr + pi * Complex.I) * (w * (br + bi * Complex.I)) := by
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination -(pi * w * bi) * hI2
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one]
      change ((pr * (w * br) + (-1 : ℂ) * (pi * (w * bi))) + (pr * (w * bi) + pi * (w * br)) * Complex.I) = _
      rw [hprod_id, ih, hB_ev]; ring

lemma polyPrefixBPair_sizes (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X u lam : ℝ) (r : Fin 2) (j : ℕ) (Y : CharPoly B) (y τ : ℝ) (n : ℕ)
    (L : ℕ → ℝ) (hL_ge1 : ∀ h ∈ Finset.Icc 1 n, 1 ≤ L h)
    (hB_sz : ∀ h ∈ Finset.Icc 1 n,
      ((charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockB_re E B hB X lam j h τ)).length : ℝ) ≤ L h ∧
      (charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockB_re E B hB X lam j h τ)).coeffNorm ≤ L h ∧
      ((charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockB_im E B hB X lam j h τ)).length : ℝ) ≤ L h ∧
      (charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockB_im E B hB X lam j h τ)).coeffNorm ≤ L h) :
    ((polyPrefixBPair E B hB X u lam r j Y y τ n).1.length : ℝ) ≤ (Y.length : ℝ) * ∏ h ∈ Finset.Icc 1 n, L h ∧
    ((polyPrefixBPair E B hB X u lam r j Y y τ n).2.length : ℝ) ≤ (Y.length : ℝ) * ∏ h ∈ Finset.Icc 1 n, L h ∧
    (polyPrefixBPair E B hB X u lam r j Y y τ n).1.coeffNorm +
      (polyPrefixBPair E B hB X u lam r j Y y τ n).2.coeffNorm ≤
      2 * (2 : ℝ) ^ n * Y.coeffNorm * ∏ h ∈ Finset.Icc 1 n, L h := by
  induction n with
  | zero =>
      simp only [polyPrefixBPair, charPolySmul_length, charPolySmul_coeffNorm,
        Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0)), Finset.prod_empty, mul_one, pow_zero]
      refine ⟨le_rfl, le_rfl, ?_⟩
      have hYnn : 0 ≤ Y.coeffNorm := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hc : |Real.cos (τ * y)| ≤ 1 := Real.abs_cos_le_one _
      have hs : |-Real.sin (τ * y)| ≤ 1 := by rw [abs_neg]; exact Real.abs_sin_le_one _
      nlinarith
  | succ m ih =>
      have hsub : ∀ h ∈ Finset.Icc 1 m, h ∈ Finset.Icc 1 (m + 1) := fun h hh =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩
      obtain ⟨hl1, hl2, hcn⟩ := ih (fun h hh => hL_ge1 h (hsub h hh)) (fun h hh => hB_sz h (hsub h hh))
      obtain ⟨hbl1, hbc1, hbl2, hbc2⟩ := hB_sz (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hLm : 0 ≤ L (m + 1) := le_trans zero_le_one (hL_ge1 (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
      have hprod_nn : 0 ≤ ∏ h ∈ Finset.Icc 1 m, L h :=
        Finset.prod_nonneg fun h hh => le_trans zero_le_one (hL_ge1 h (hsub h hh))
      dsimp only [polyPrefixBPair]
      set p1 := (polyPrefixBPair E B hB X u lam r j Y y τ m).1
      set p2 := (polyPrefixBPair E B hB X u lam r j Y y τ m).2
      set b1 := charPolyMul hB (polyBlockWNorm E B hB X u lam r j (m + 1)) (polyBlockB_re E B hB X lam j (m + 1) τ)
      set b2 := charPolyMul hB (polyBlockWNorm E B hB X u lam r j (m + 1)) (polyBlockB_im E B hB X lam j (m + 1) τ)
      have hmul_len : ∀ (P Q : CharPoly B), (P.length : ℝ) ≤ (Y.length : ℝ) * ∏ h ∈ Finset.Icc 1 m, L h →
          (Q.length : ℝ) ≤ L (m + 1) →
          ((charPolyMul hB P Q).length : ℝ) ≤ (Y.length : ℝ) * (L (m + 1) * ∏ h ∈ Finset.Icc 1 m, L h) := by
        intro P Q hP hQ
        calc ((charPolyMul hB P Q).length : ℝ) ≤ (P.length : ℝ) * (Q.length : ℝ) := by
              exact_mod_cast charPolyMul_length hB P Q
          _ ≤ ((Y.length : ℝ) * ∏ h ∈ Finset.Icc 1 m, L h) * L (m + 1) :=
              mul_le_mul hP hQ (Nat.cast_nonneg _) (by positivity)
          _ = _ := by ring
      refine ⟨?_, ?_, ?_⟩
      · have h1 := charPolyAdd_length (charPolyMul hB p1 b1) (charPolySmul (-1) (charPolyMul hB p2 b2))
        rw [charPolySmul_length] at h1
        have h1' : ((charPolyAdd (charPolyMul hB p1 b1) (charPolySmul (-1) (charPolyMul hB p2 b2))).length : ℝ) ≤
            max ((charPolyMul hB p1 b1).length : ℝ) ((charPolyMul hB p2 b2).length : ℝ) := by exact_mod_cast h1
        exact h1'.trans (max_le (hmul_len p1 b1 hl1 hbl1) (hmul_len p2 b2 hl2 hbl2))
      · have h1 := charPolyAdd_length (charPolyMul hB p1 b2) (charPolyMul hB p2 b1)
        have h1' : ((charPolyAdd (charPolyMul hB p1 b2) (charPolyMul hB p2 b1)).length : ℝ) ≤
            max ((charPolyMul hB p1 b2).length : ℝ) ((charPolyMul hB p2 b1).length : ℝ) := by exact_mod_cast h1
        exact h1'.trans (max_le (hmul_len p1 b2 hl1 hbl2) (hmul_len p2 b1 hl2 hbl1))
      · have hc1 : (charPolyAdd (charPolyMul hB p1 b1) (charPolySmul (-1) (charPolyMul hB p2 b2))).coeffNorm ≤
            p1.coeffNorm * b1.coeffNorm + p2.coeffNorm * b2.coeffNorm := by
          refine (charPolyAdd_coeffNorm _ _).trans ?_
          rw [charPolySmul_coeffNorm, abs_neg, abs_one, one_mul]
          exact add_le_add (charPolyMul_coeffNorm hB p1 b1) (charPolyMul_coeffNorm hB p2 b2)
        have hc2 : (charPolyAdd (charPolyMul hB p1 b2) (charPolyMul hB p2 b1)).coeffNorm ≤
            p1.coeffNorm * b2.coeffNorm + p2.coeffNorm * b1.coeffNorm :=
          (charPolyAdd_coeffNorm _ _).trans
            (add_le_add (charPolyMul_coeffNorm hB p1 b2) (charPolyMul_coeffNorm hB p2 b1))
        have hp1_nn : 0 ≤ p1.coeffNorm := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hp2_nn : 0 ≤ p2.coeffNorm := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hsum_bd : p1.coeffNorm * b1.coeffNorm + p2.coeffNorm * b2.coeffNorm +
            (p1.coeffNorm * b2.coeffNorm + p2.coeffNorm * b1.coeffNorm) ≤
            2 * (p1.coeffNorm + p2.coeffNorm) * L (m + 1) := by
          have m1 := mul_le_mul_of_nonneg_left hbc1 hp1_nn
          have m2 := mul_le_mul_of_nonneg_left hbc2 hp2_nn
          have m3 := mul_le_mul_of_nonneg_left hbc2 hp1_nn
          have m4 := mul_le_mul_of_nonneg_left hbc1 hp2_nn
          linarith
        calc _ ≤ 2 * (p1.coeffNorm + p2.coeffNorm) * L (m + 1) := by linarith
          _ ≤ 2 * (2 * (2 : ℝ) ^ m * Y.coeffNorm * ∏ h ∈ Finset.Icc 1 m, L h) * L (m + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcn (by norm_num)) hLm
          _ = 2 * (2 : ℝ) ^ (m + 1) * Y.coeffNorm * (L (m + 1) * ∏ h ∈ Finset.Icc 1 m, L h) := by
              rw [pow_succ]; ring

/-! ## 4. Finite unit-interval covers and `1 + (∑ s_h)² ≤ 2^m ∏ (1 + s_h²)` -/

/-- Uniform tail sum `∑_{m ∈ Icc M N} 1 / (1 + m²) ≤ 2 / M` for any `1 ≤ M`. -/
lemma sum_inv_one_add_sq_nat_le {M N : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc M N, (1 : ℝ) / (1 + (m : ℝ) ^ 2) ≤ 2 / (M : ℝ) := by
  have htele : ∀ K : ℕ, ∑ m ∈ Finset.Icc M K, ((1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1)) ≤ 1 / (M : ℝ) := by
    intro K
    by_cases hMK : M ≤ K
    · have hexact : ∀ d : ℕ, ∑ m ∈ Finset.Icc M (M + d), ((1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1)) =
          1 / (M : ℝ) - 1 / (((M + d : ℕ) : ℝ) + 1) := by
        intro d; induction d with
        | zero => simp
        | succ d ih =>
            have hIcc : Finset.Icc M (M + (d + 1)) = insert (M + d + 1) (Finset.Icc M (M + d)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ih]; push_cast; ring
      have hK_eq : K = M + (K - M) := by omega
      rw [hK_eq, hexact (K - M)]
      linarith [show (0 : ℝ) < 1 / (((M + (K - M) : ℕ) : ℝ) + 1) by positivity]
    · rw [Finset.Icc_eq_empty hMK, Finset.sum_empty]; positivity
  calc ∑ m ∈ Finset.Icc M N, (1 : ℝ) / (1 + (m : ℝ) ^ 2)
      ≤ ∑ m ∈ Finset.Icc M N, 2 * ((1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1)) := by
        apply Finset.sum_le_sum; intro m hm
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans hM (Finset.mem_Icc.mp hm).1
        have hdiff : (1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
          have hm_ne : (m : ℝ) ≠ 0 := by linarith
          have hm1_ne : (m : ℝ) + 1 ≠ 0 := by linarith
          field_simp [hm_ne, hm1_ne]; ring
        rw [hdiff, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hm1, sq_nonneg ((m : ℝ) - 1)]
    _ = 2 * ∑ m ∈ Finset.Icc M N, ((1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1)) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left (htele N) (by norm_num)
    _ = 2 / (M : ℝ) := by ring

/-- Uniform sum bound `∑_{k ∈ Icc (-K) K} 1 / (1 + (max 0 (|k| - 1))²) ≤ 10` for every `K : ℤ`. -/
lemma sum_inv_one_add_sq_int_le (K : ℤ) :
    ∑ k ∈ Finset.Icc (-K) K, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) ≤ 10 := by
  by_cases hK : K < 0
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · push Not at hK
    let N : ℕ := K.toNat
    have hKN : K = (N : ℤ) := (Int.toNat_of_nonneg hK).symm
    let S0 := (Finset.Icc (-K) K).filter (fun k => |k| ≤ 1)
    let Sp := (Finset.Icc (-K) K).filter (fun k => 2 ≤ k)
    let Sn := (Finset.Icc (-K) K).filter (fun k => k ≤ -2)
    have hdisj1 : Disjoint S0 Sp := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have ha := abs_le.mp (Finset.mem_filter.mp h1).2
      have hb := (Finset.mem_filter.mp h2).2; omega
    have hdisj2 : Disjoint (S0 ∪ Sp) Sn := by
      rw [Finset.disjoint_left]; intro k h12 h3
      have hc := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have ha := abs_le.mp (Finset.mem_filter.mp h1).2; omega
      · have hb := (Finset.mem_filter.mp h2).2; omega
    have hunion : Finset.Icc (-K) K = (S0 ∪ Sp) ∪ Sn := by
      ext k; simp only [S0, Sp, Sn, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hk
        by_cases h1 : |k| ≤ 1
        · exact Or.inl (Or.inl ⟨hk, h1⟩)
        · by_cases h2 : 2 ≤ k
          · exact Or.inl (Or.inr ⟨hk, h2⟩)
          · have hnot : ¬ (-1 ≤ k ∧ k ≤ 1) := fun h => h1 (abs_le.mpr h)
            exact Or.inr ⟨hk, by omega⟩
      · rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hS0 : ∑ k ∈ S0, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) ≤ 3 := by
      have hsub : S0 ⊆ ({-1, 0, 1} : Finset ℤ) := fun k hk => by
        have ha := abs_le.mp (Finset.mem_filter.mp hk).2
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      calc _ ≤ ∑ _k ∈ S0, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
            rw [div_le_one (by positivity)]; linarith [sq_nonneg ((((|k| - 1).toNat : ℕ) : ℝ))]
        _ = (S0.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ 3 := by exact_mod_cast le_trans (Finset.card_le_card hsub) (by decide)
    have hSp : ∑ k ∈ Sp, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) ≤ 2 := by
      have hinj : Set.InjOn (fun k : ℤ => (k - 1).toNat) (Sp : Set ℤ) := fun a ha b hb hab => by
        have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp hb).2
        have : ((a - 1).toNat : ℤ) = ((b - 1).toNat : ℤ) := congrArg Nat.cast hab
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at this; omega
      have himg : Sp.image (fun k : ℤ => (k - 1).toNat) ⊆ Finset.Icc 1 N := by
        intro m hm; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
        have h2 := (Finset.mem_filter.mp hk).2
        have hcast : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have heq : ∑ k ∈ Sp, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) =
          ∑ m ∈ Sp.image (fun k : ℤ => (k - 1).toNat), (1 : ℝ) / (1 + (m : ℝ) ^ 2) := by
        rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
        apply Finset.sum_congr rfl; intro k hk
        have h2 := (Finset.mem_filter.mp hk).2
        rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ k)]
      rw [heq]
      calc _ ≤ ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (m : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
        _ ≤ 2 / (1 : ℝ) := by simpa using sum_inv_one_add_sq_nat_le (M := 1) (N := N) le_rfl
        _ = 2 := by norm_num
    have hSn : ∑ k ∈ Sn, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) ≤ 2 := by
      have hinj : Set.InjOn (fun k : ℤ => (-k - 1).toNat) (Sn : Set ℤ) := fun a ha b hb hab => by
        have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp hb).2
        have : ((-a - 1).toNat : ℤ) = ((-b - 1).toNat : ℤ) := congrArg Nat.cast hab
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at this; omega
      have himg : Sn.image (fun k : ℤ => (-k - 1).toNat) ⊆ Finset.Icc 1 N := by
        intro m hm; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        have h2 := (Finset.mem_filter.mp hk).2
        have hcast : ((-k - 1).toNat : ℤ) = -k - 1 := Int.toNat_of_nonneg (by omega)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have heq : ∑ k ∈ Sn, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) =
          ∑ m ∈ Sn.image (fun k : ℤ => (-k - 1).toNat), (1 : ℝ) / (1 + (m : ℝ) ^ 2) := by
        rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
        apply Finset.sum_congr rfl; intro k hk
        have h2 := (Finset.mem_filter.mp hk).2
        rw [abs_of_nonpos (by omega : k ≤ 0)]
      rw [heq]
      calc _ ≤ ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (m : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
        _ ≤ 2 / (1 : ℝ) := by simpa using sum_inv_one_add_sq_nat_le (M := 1) (N := N) le_rfl
        _ = 2 := by norm_num
    linarith

/-- Pointwise unit-interval cover of `1 / (1 + (x - y)²)` for any `|x - y| ≤ K`:
`1 / (1 + (x - y)²) ≤ ∑_{k ∈ Icc (-K) K} (1 / (1 + (max 0 (|k| - 1))²)) * 1_{|x - (y + k)| ≤ 1}`. -/
lemma inv_one_add_sq_le_unit_sum {x y : ℝ} {K : ℤ} (hK : |x - y| ≤ (K : ℝ)) :
    (1 : ℝ) / (1 + (x - y) ^ 2) ≤
      ∑ k ∈ Finset.Icc (-K) K,
        (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
          (if |x - (y + (k : ℝ))| ≤ 1 then (1 : ℝ) else 0) := by
  let k0 : ℤ := ⌊x - y⌋
  have hk0_le : (k0 : ℝ) ≤ x - y := Int.floor_le (x - y)
  have hk0_lt : x - y < (k0 : ℝ) + 1 := Int.lt_floor_add_one (x - y)
  have hk0_mem : k0 ∈ Finset.Icc (-K) K := by
    have h1 := abs_le.mp hK
    have hlo : -K ≤ k0 := Int.le_floor.mpr (by exact_mod_cast h1.1)
    have hhi : k0 ≤ K := by
      have : (k0 : ℝ) ≤ (K : ℝ) := le_trans hk0_le h1.2
      exact_mod_cast this
    exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
  have hclose : |x - (y + (k0 : ℝ))| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hdist : (((|k0| - 1).toNat : ℕ) : ℝ) ≤ |x - y| := by
    by_cases h1 : |k0| ≤ 1
    · have : (|k0| - 1).toNat = 0 := by omega
      rw [this]; simp [abs_nonneg]
    · push Not at h1
      have heq : (((|k0| - 1).toNat : ℕ) : ℝ) = (|k0| : ℝ) - 1 := by
        have hpos : 0 ≤ |k0| - 1 := by omega
        have := Int.toNat_of_nonneg hpos
        have hcast : ((((|k0| - 1).toNat : ℕ) : ℤ) : ℝ) = ((|k0| - 1 : ℤ) : ℝ) := by rw [this]
        simpa using hcast
      rw [heq]
      rcases le_total 0 k0 with hnn | hnp
      · have habs_k0 : |(k0 : ℝ)| = (k0 : ℝ) := abs_of_nonneg (by exact_mod_cast hnn)
        rw [habs_k0]
        have : 0 ≤ x - y := by linarith [show (0 : ℝ) ≤ (k0 : ℝ) by exact_mod_cast hnn]
        rw [abs_of_nonneg this]; linarith
      · have hcast_abs : |(k0 : ℝ)| = -(k0 : ℝ) := abs_of_nonpos (by exact_mod_cast hnp)
        rw [hcast_abs]
        have hneg2 : x - y ≤ 0 := by
          have hk0_abs : |k0| = -k0 := abs_of_nonpos hnp
          have : k0 ≤ -2 := by omega
          have : (k0 : ℝ) ≤ -2 := by exact_mod_cast this
          linarith
        rw [abs_of_nonpos hneg2]; linarith
  have hterm : (1 : ℝ) / (1 + (x - y) ^ 2) ≤ (1 : ℝ) / (1 + (((|k0| - 1).toNat : ℕ) : ℝ) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hsq : ((((|k0| - 1).toNat : ℕ) : ℝ)) ^ 2 ≤ |x - y| ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hdist 2
    rw [sq_abs] at hsq; linarith
  have hsingle := Finset.single_le_sum
    (f := fun k : ℤ => (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
      (if |x - (y + (k : ℝ))| ≤ 1 then (1 : ℝ) else 0))
    (fun k _ => by split_ifs <;> positivity) hk0_mem
  rw [if_pos hclose, mul_one] at hsingle
  linarith

/-- Pointwise tail unit-interval cover for `|x - y| > W` (`W ≥ 2`) and `|x - y| ≤ K`:
uses only integers `k` with `⌊W⌋ - 1 ≤ |k|` so the sum of weights is `≤ 8 / W`! -/
lemma tail_inv_one_add_sq_sum_le {W : ℝ} (hW : 4 ≤ W) (K : ℤ) :
    ∑ k ∈ (Finset.Icc (-K) K).filter (fun k => (⌊W⌋₊ - 1 : ℤ) ≤ |k|),
      (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) ≤ 16 / W := by
  by_cases hK : K < 0
  · rw [Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty]; positivity
  · push Not at hK
    let N : ℕ := K.toNat
    have hKN : K = (N : ℤ) := (Int.toNat_of_nonneg hK).symm
    let M : ℕ := ⌊W⌋₊ - 2
    have hfl4 : 4 ≤ ⌊W⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hM2 : 2 ≤ M := by omega
    have hM_ge : W / 4 ≤ (M : ℝ) := by
      have h1 : W - 1 < (⌊W⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one W]
      have h2 : (M : ℝ) = (⌊W⌋₊ : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ ⌊W⌋₊)]; norm_num
      linarith
    let S := (Finset.Icc (-K) K).filter (fun k => (⌊W⌋₊ - 1 : ℤ) ≤ |k|)
    let Sp := S.filter (fun k => 0 ≤ k)
    let Sn := S.filter (fun k => k < 0)
    have hdisj : Disjoint Sp Sn := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : S = Sp ∪ Sn := by
      ext k; simp only [Sp, Sn, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hk; by_cases h : 0 ≤ k
        · exact Or.inl ⟨hk, h⟩
        · exact Or.inr ⟨hk, by omega⟩
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    change ∑ k ∈ S, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) ≤ 16 / W
    rw [hunion, Finset.sum_union hdisj]
    have hSp : ∑ k ∈ Sp, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) ≤ 2 / (M : ℝ) := by
      have hinj : Set.InjOn (fun k : ℤ => (k - 1).toNat) (Sp : Set ℤ) := fun a ha b hb hab => by
        have haS := (Finset.mem_filter.mp ha).1; have hbS := (Finset.mem_filter.mp hb).1
        have ha0 := (Finset.mem_filter.mp ha).2; have hb0 := (Finset.mem_filter.mp hb).2
        have ha2 := (Finset.mem_filter.mp haS).2; have hb2 := (Finset.mem_filter.mp hbS).2
        rw [abs_of_nonneg ha0] at ha2; rw [abs_of_nonneg hb0] at hb2
        have : ((a - 1).toNat : ℤ) = ((b - 1).toNat : ℤ) := congrArg Nat.cast hab
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at this; omega
      have himg : Sp.image (fun k : ℤ => (k - 1).toNat) ⊆ Finset.Icc M N := by
        intro m hm; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        have hkS := (Finset.mem_filter.mp hk).1
        have hpos := (Finset.mem_filter.mp hk).2
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkS).1).2
        have h2 := (Finset.mem_filter.mp hkS).2
        rw [abs_of_nonneg hpos] at h2
        have hcast : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have heq : ∑ k ∈ Sp, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) =
          ∑ m ∈ Sp.image (fun k : ℤ => (k - 1).toNat), (1 : ℝ) / (1 + (m : ℝ) ^ 2) := by
        rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
        apply Finset.sum_congr rfl; intro k hk
        rw [abs_of_nonneg (Finset.mem_filter.mp hk).2]
      rw [heq]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity)
        (sum_inv_one_add_sq_nat_le (by omega))
    have hSn : ∑ k ∈ Sn, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) ≤ 2 / (M : ℝ) := by
      have hinj : Set.InjOn (fun k : ℤ => (-k - 1).toNat) (Sn : Set ℤ) := fun a ha b hb hab => by
        have haS := (Finset.mem_filter.mp ha).1; have hbS := (Finset.mem_filter.mp hb).1
        have ha0 := (Finset.mem_filter.mp ha).2; have hb0 := (Finset.mem_filter.mp hb).2
        have ha2 := (Finset.mem_filter.mp haS).2; have hb2 := (Finset.mem_filter.mp hbS).2
        rw [abs_of_neg ha0] at ha2; rw [abs_of_neg hb0] at hb2
        have : ((-a - 1).toNat : ℤ) = ((-b - 1).toNat : ℤ) := congrArg Nat.cast hab
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at this; omega
      have himg : Sn.image (fun k : ℤ => (-k - 1).toNat) ⊆ Finset.Icc M N := by
        intro m hm; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        have hkS := (Finset.mem_filter.mp hk).1
        have hneg := (Finset.mem_filter.mp hk).2
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkS).1).1
        have h2 := (Finset.mem_filter.mp hkS).2
        rw [abs_of_neg hneg] at h2
        have hcast : ((-k - 1).toNat : ℤ) = -k - 1 := Int.toNat_of_nonneg (by omega)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have heq : ∑ k ∈ Sn, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) =
          ∑ m ∈ Sn.image (fun k : ℤ => (-k - 1).toNat), (1 : ℝ) / (1 + (m : ℝ) ^ 2) := by
        rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
        apply Finset.sum_congr rfl; intro k hk
        rw [abs_of_neg (Finset.mem_filter.mp hk).2]
      rw [heq]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity)
        (sum_inv_one_add_sq_nat_le (by omega))
    have h4M : 4 / (M : ℝ) ≤ 16 / W := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]; linarith
    have hadd : 2 / (M : ℝ) + 2 / (M : ℝ) = 4 / (M : ℝ) := by ring
    linarith

lemma tail_inv_one_add_sq_le_unit_sum {x y W : ℝ} (hW : 4 ≤ W) (hgt : W < |x - y|)
    {K : ℤ} (hK : |x - y| ≤ (K : ℝ)) :
    (1 : ℝ) / (1 + (x - y) ^ 2) ≤
      ∑ k ∈ (Finset.Icc (-K) K).filter (fun k => (⌊W⌋₊ - 1 : ℤ) ≤ |k|),
        (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
          (if |x - (y + (k : ℝ))| ≤ 1 then (1 : ℝ) else 0) := by
  let k0 : ℤ := ⌊x - y⌋
  have hk0_le : (k0 : ℝ) ≤ x - y := Int.floor_le (x - y)
  have hk0_lt : x - y < (k0 : ℝ) + 1 := Int.lt_floor_add_one (x - y)
  have hk0_mem : k0 ∈ Finset.Icc (-K) K := by
    have h1 := abs_le.mp hK
    exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by exact_mod_cast h1.1),
      by exact_mod_cast le_trans hk0_le h1.2⟩
  have hk0_big : (⌊W⌋₊ - 1 : ℤ) ≤ |k0| := by
    have hfl_le : (⌊W⌋₊ : ℝ) ≤ W := Nat.floor_le (by linarith)
    have htri : |x - y| - 1 ≤ (|k0| : ℝ) := by
      have hclose : |(x - y) - (k0 : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have := abs_sub_abs_le_abs_sub (x - y) (k0 : ℝ)
      have hcast : |(k0 : ℝ)| = (|k0| : ℝ) := by simp [Int.cast_abs]
      rw [hcast] at this; linarith
    have h1 : (⌊W⌋₊ : ℝ) - 1 < (|k0| : ℝ) := by linarith
    have h2 : ((⌊W⌋₊ - 1 : ℤ) : ℝ) < ((|k0| : ℤ) : ℝ) := by push_cast; linarith
    exact le_of_lt (by exact_mod_cast h2)
  have hmem_filt : k0 ∈ (Finset.Icc (-K) K).filter (fun k => (⌊W⌋₊ - 1 : ℤ) ≤ |k|) :=
    Finset.mem_filter.mpr ⟨hk0_mem, hk0_big⟩
  have hclose : |x - (y + (k0 : ℝ))| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hdist : (((|k0| - 1).toNat : ℕ) : ℝ) ≤ |x - y| := by
    have hfl4 : 4 ≤ ⌊W⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hpos : 0 ≤ |k0| - 1 := by omega
    have heq : (((|k0| - 1).toNat : ℕ) : ℝ) = (|k0| : ℝ) - 1 := by
      have := Int.toNat_of_nonneg hpos
      have hcast : ((((|k0| - 1).toNat : ℕ) : ℤ) : ℝ) = ((|k0| - 1 : ℤ) : ℝ) := by rw [this]
      simpa using hcast
    rw [heq]
    rcases le_total 0 k0 with hnn | hnp
    · have habs_k0 : |(k0 : ℝ)| = (k0 : ℝ) := abs_of_nonneg (by exact_mod_cast hnn)
      rw [habs_k0]
      rw [abs_of_nonneg (by linarith [show (0 : ℝ) ≤ (k0 : ℝ) by exact_mod_cast hnn])]; linarith
    · have hcast_abs : |(k0 : ℝ)| = -(k0 : ℝ) := abs_of_nonpos (by exact_mod_cast hnp)
      rw [hcast_abs]
      have hk0_abs : |k0| = -k0 := abs_of_nonpos hnp
      have : k0 ≤ -2 := by omega
      have : (k0 : ℝ) ≤ -2 := by exact_mod_cast this
      rw [abs_of_nonpos (by linarith)]; linarith
  have hterm : (1 : ℝ) / (1 + (x - y) ^ 2) ≤ (1 : ℝ) / (1 + (((|k0| - 1).toNat : ℕ) : ℝ) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hsq : ((((|k0| - 1).toNat : ℕ) : ℝ)) ^ 2 ≤ |x - y| ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hdist 2
    rw [sq_abs] at hsq; linarith
  have hsingle := Finset.single_le_sum
    (f := fun k : ℤ => (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
      (if |x - (y + (k : ℝ))| ≤ 1 then (1 : ℝ) else 0))
    (fun k _ => by split_ifs <;> positivity) hmem_filt
  rw [if_pos hclose, mul_one] at hsingle
  linarith

/-- For any real sequence `s`, `1 + (∑_{h ∈ Icc i j} s h)² ≤ 2^{j - i + 1} * ∏_{h ∈ Icc i j} (1 + (s h)²)`. -/
lemma one_add_sum_sq_le_prod (i j : ℕ) (s : ℕ → ℝ) :
    1 + (∑ h ∈ Finset.Icc i j, s h) ^ 2 ≤
      (2 : ℝ) ^ (Finset.Icc i j).card * ∏ h ∈ Finset.Icc i j, (1 + (s h) ^ 2) := by
  let S := Finset.Icc i j
  have hcs : (∑ h ∈ S, s h) ^ 2 ≤ (S.card : ℝ) * ∑ h ∈ S, (s h) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) s
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hsum_le_prod : ∀ T : Finset ℕ, 1 + ∑ h ∈ T, (s h) ^ 2 ≤ ∏ h ∈ T, (1 + (s h) ^ 2) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        have hsum_nn : 0 ≤ ∑ h ∈ t, (s h) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith [sq_nonneg (s a)]
  have hcard_le_pow : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
        rw [pow_succ]; push_cast
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        linarith
  have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ S.card := one_le_pow₀ (by norm_num)
  have hprod_ge1 : 1 ≤ ∏ h ∈ S, (1 + (s h) ^ 2) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        rw [Finset.prod_insert ha]
        have ha1 : 1 ≤ 1 + (s a) ^ 2 := by linarith [sq_nonneg (s a)]
        exact le_trans (by norm_num : (1 : ℝ) ≤ 1 * 1) (mul_le_mul ha1 ih (by norm_num) (by linarith))
  have hsum_nn : 0 ≤ ∑ h ∈ S, (s h) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmul : (S.card : ℝ) * ∑ h ∈ S, (s h) ^ 2 ≤ (2 : ℝ) ^ S.card * ∑ h ∈ S, (s h) ^ 2 :=
    mul_le_mul_of_nonneg_right (hcard_le_pow S.card) hsum_nn
  calc 1 + (∑ h ∈ S, s h) ^ 2
      ≤ (2 : ℝ) ^ S.card * 1 + (2 : ℝ) ^ S.card * ∑ h ∈ S, (s h) ^ 2 := by linarith
    _ = (2 : ℝ) ^ S.card * (1 + ∑ h ∈ S, (s h) ^ 2) := by ring
    _ ≤ (2 : ℝ) ^ S.card * ∏ h ∈ S, (1 + (s h) ^ 2) :=
        mul_le_mul_of_nonneg_left (hsum_le_prod S) (by positivity)

end ShaTwistTails.Proofs

