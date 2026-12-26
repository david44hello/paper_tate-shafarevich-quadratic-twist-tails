/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.Prop21
public import ShaTwistTails.Proofs.Prop31
public import ShaTwistTails.Proofs.CharPolyAlg
public import ShaTwistTails.Proofs.CharPolyOps
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Proof of Lemma 3.2 (`maj:rough`)

Proves the rough moment bound `∫ L_d^k dν_0 ≤ exp(C H)` for every fixed `k > 0`:
1. Subgaussian MGF bound `cosh s ≤ exp(s² / 2)` and independent even-moment bound
   `E_0[P'(x, ·)^{2h}] ≤ 2 (2 e h V_sq)^h`;
2. Chebyshev dyadic bound `∑_{p ≤ x} 1 / √p ≤ (8 + 16 C_π) √x / log x`;
3. Transfer of `P'(x, d)^{2h}` to `ν_0` via `charPoly_transfer`;
4. Pointwise ceiling `log L_d ≤ C_ceil (log X / H)` at `x = (log X)²` via Proposition 3.1;
5. Markov tail bound at `x = X^{A / V}`, `h = ⌊V / (200 A)⌋` and integer-step summation.
-/

@[expose] public section

open scoped BigOperators Classical

namespace ShaTwistTails.Proofs

/-! ## 1. Subgaussian inequality `cosh s ≤ exp(s² / 2)` and even moments -/

lemma cosh_le_exp_half_sq (s : ℝ) :
    Real.cosh s ≤ Real.exp (s ^ 2 / 2) := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
    intro t ht
    have hsinh_le : ∀ u : ℝ, 0 ≤ u → Real.sinh u ≤ u * Real.cosh u := by
      intro u hu
      let f : ℝ → ℝ := fun v => v * Real.cosh v - Real.sinh v
      have hf0 : f 0 = 0 := by simp [f]
      have hderiv : ∀ v : ℝ, HasDerivAt f (v * Real.sinh v) v := by
        intro v
        have h1 : HasDerivAt (fun x : ℝ => x * Real.cosh x) (1 * Real.cosh v + v * Real.sinh v) v :=
          (hasDerivAt_id v).mul (Real.hasDerivAt_cosh v)
        have h2 := h1.sub (Real.hasDerivAt_sinh v)
        convert h2 using 1; ring
      have hmono : MonotoneOn f (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun v _ => (hderiv v).continuousAt.continuousWithinAt
        · exact fun v _ => (hderiv v).differentiableAt.differentiableWithinAt
        · intro v hv
          rw [interior_Ici] at hv
          rw [(hderiv v).deriv]
          exact mul_nonneg hv.le (Real.sinh_nonneg_iff.mpr hv.le)
      have := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu hu
      rw [hf0] at this
      dsimp only [f] at this
      linarith
    let g : ℝ → ℝ := fun u => Real.exp (-(u ^ 2 / 2)) * Real.cosh u
    have hg0 : g 0 = 1 := by simp [g]
    have hgderiv : ∀ u : ℝ, HasDerivAt g
        (Real.exp (-(u ^ 2 / 2)) * (Real.sinh u - u * Real.cosh u)) u := by
      intro u
      have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-u) u := by
        have := ((hasDerivAt_pow 2 u).div_const 2).neg
        convert this using 1; ring
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2 / 2)))
          (Real.exp (-(u ^ 2 / 2)) * (-u)) u := h1.exp
      have h3 := h2.mul (Real.hasDerivAt_cosh u)
      convert h3 using 1; ring
    have hanti : AntitoneOn g (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact fun u _ => (hgderiv u).continuousAt.continuousWithinAt
      · exact fun u _ => (hgderiv u).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Ici] at hu
        rw [(hgderiv u).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hsinh_le u hu.le])
    have hg_le : g t ≤ g 0 := hanti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
    rw [hg0] at hg_le
    dsimp only [g] at hg_le
    calc Real.cosh t = Real.exp (t ^ 2 / 2) * (Real.exp (-(t ^ 2 / 2)) * Real.cosh t) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (t ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hg_le (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 / 2) := mul_one _
  rcases le_total 0 s with hs | hs
  · exact hnonneg s hs
  · have := hnonneg (-s) (by linarith)
    simpa [Real.cosh_neg] using this

lemma indepExpSingle_zero_exp_le (E : ShortEllipticCurve) (p : ℕ) (s : ℝ) :
    indepExpSingle E 0 p (fun x => Real.exp (s * (x : ℝ))) ≤ Real.exp (s ^ 2 / 2) := by
  have hv0 : val3 0 = 0 := rfl
  have hv1 : val3 1 = 1 := rfl
  have hv2 : val3 2 = -1 := rfl
  unfold indepExpSingle probR
  rw [Fin.sum_univ_three, hv0, hv1, hv2]
  simp only [↓reduceIte, prob0, Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, Real.exp_zero,
    mul_one, mul_neg, one_ne_zero, neg_eq_zero, or_true, true_or]
  have h1 : (1 : ℝ) ≤ Real.exp (s ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hcosh : (Real.exp s + Real.exp (-s)) / 2 ≤ Real.exp (s ^ 2 / 2) := by
    simpa [Real.cosh_eq] using cosh_le_exp_half_sq s
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) + 1) := by positivity
  have h1p_nn : (0 : ℝ) ≤ 1 / ((p : ℝ) + 1) := by positivity
  have hsum1 : 1 / ((p : ℝ) + 1) + (p : ℝ) / ((p : ℝ) + 1) = 1 := by
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hp1]; ring
  calc 1 / ((p : ℝ) + 1) + (p : ℝ) / (2 * ((p : ℝ) + 1)) * Real.exp s +
        (p : ℝ) / (2 * ((p : ℝ) + 1)) * Real.exp (-s)
      = 1 / ((p : ℝ) + 1) * 1 + (p : ℝ) / ((p : ℝ) + 1) * ((Real.exp s + Real.exp (-s)) / 2) := by
        have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hp1]; ring
    _ ≤ 1 / ((p : ℝ) + 1) * Real.exp (s ^ 2 / 2) +
        (p : ℝ) / ((p : ℝ) + 1) * Real.exp (s ^ 2 / 2) := by
        linarith [mul_le_mul_of_nonneg_left h1 h1p_nn, mul_le_mul_of_nonneg_left hcosh hp_nn]
    _ = (1 / ((p : ℝ) + 1) + (p : ℝ) / ((p : ℝ) + 1)) * Real.exp (s ^ 2 / 2) := by ring
    _ = Real.exp (s ^ 2 / 2) := by rw [hsum1, one_mul]

/-- Subgaussian even-moment bound for any centered independent prime sum `∑_{p ∈ S} c_p ξ_p`
under `E_0`: `E_0[(∑ c_p ξ_p)^{2h}] ≤ 2 (2 e h ∑ c_p²)^h`. -/
theorem subgaussian_even_moment (E : ShortEllipticCurve) (S : Finset ℕ)
    (hS : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2) (c : ℕ → ℝ)
    {V_sq : ℝ} (hVpos : 0 < V_sq) (hVle : ∑ p ∈ S, (c p) ^ 2 ≤ V_sq)
    {h : ℕ} (hh : 1 ≤ h) :
    indepExp E 0 S (fun a => (∑ p : S, c p.1 * (val3 (a p) : ℝ)) ^ (2 * h)) ≤
      2 * (2 * Real.exp 1 * (h : ℝ) * V_sq) ^ h := by
  let Z : (S → Fin 3) → ℝ := fun a => ∑ p : S, c p.1 * (val3 (a p) : ℝ)
  have hmgf : ∀ t : ℝ, indepExp E 0 S (fun a => Real.exp (t * Z a)) ≤
      Real.exp (t ^ 2 * V_sq / 2) := by
    intro t
    have hprod_eq : (fun a : S → Fin 3 => Real.exp (t * Z a)) =
        (fun a : S → Fin 3 => ∏ p : S, Real.exp (t * c p.1 * (val3 (a p) : ℝ))) := by
      funext a
      dsimp only [Z]
      rw [Finset.mul_sum, Real.exp_sum]
      apply Finset.prod_congr rfl; intro p _; ring_nf
    rw [hprod_eq, indepExp_prod_coords E 0 S (fun p x => Real.exp (t * c p * (x : ℝ)))]
    calc ∏ p ∈ S, indepExpSingle E 0 p (fun x => Real.exp (t * c p * (x : ℝ)))
        ≤ ∏ p ∈ S, Real.exp ((t * c p) ^ 2 / 2) := by
          have hnn : ∀ p ∈ S, 0 ≤ indepExpSingle E 0 p (fun x => Real.exp (t * c p * (x : ℝ))) :=
            fun p hp => Finset.sum_nonneg fun i _ =>
              mul_nonneg (probR_nonneg E 0 (hS p hp).1 (hS p hp).2 _) (Real.exp_pos _).le
          have hle : ∀ p ∈ S, indepExpSingle E 0 p (fun x => Real.exp (t * c p * (x : ℝ))) ≤
              Real.exp ((t * c p) ^ 2 / 2) := fun p _ => indepExpSingle_zero_exp_le E p (t * c p)
          clear hS hVle hprod_eq
          induction S using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (hle a (Finset.mem_insert_self a s))
                (ih (fun p hp => hnn p (Finset.mem_insert_of_mem hp))
                    (fun p hp => hle p (Finset.mem_insert_of_mem hp)))
                (Finset.prod_nonneg fun p hp => hnn p (Finset.mem_insert_of_mem hp))
                (Real.exp_pos _).le
      _ = Real.exp (∑ p ∈ S, (t * c p) ^ 2 / 2) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (t ^ 2 * V_sq / 2) := by
          apply Real.exp_le_exp.mpr
          have hsum_eq : ∑ p ∈ S, (t * c p) ^ 2 / 2 = (t ^ 2 / 2) * ∑ p ∈ S, (c p) ^ 2 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
          rw [hsum_eq]
          have : 0 ≤ t ^ 2 / 2 := by positivity
          nlinarith
  let t : ℝ := Real.sqrt ((2 * (h : ℝ)) / V_sq)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_sq : t ^ 2 = (2 * (h : ℝ)) / V_sq := Real.sq_sqrt (by positivity)
  have hpt : ∀ a : S → Fin 3,
      (Z a) ^ (2 * h) ≤
        ((Nat.factorial (2 * h) : ℝ) / t ^ (2 * h)) *
          (Real.exp (t * Z a) + Real.exp (-t * Z a)) := by
    intro a
    have hpow_le : (t * |Z a|) ^ (2 * h) / (Nat.factorial (2 * h) : ℝ) ≤
        Real.exp (t * |Z a|) :=
      Real.pow_div_factorial_le_exp (t * |Z a|) (mul_nonneg ht_pos.le (abs_nonneg _)) (2 * h)
    have hexp_abs : Real.exp (t * |Z a|) ≤ Real.exp (t * Z a) + Real.exp (-t * Z a) := by
      rcases le_total 0 (Z a) with hz | hz
      · rw [abs_of_nonneg hz]; linarith [Real.exp_pos (-t * Z a)]
      · rw [abs_of_nonpos hz, mul_neg, ← neg_mul]; linarith [Real.exp_pos (t * Z a)]
    have hZ_pow : (t * |Z a|) ^ (2 * h) = t ^ (2 * h) * (Z a) ^ (2 * h) := by
      rw [mul_pow, pow_mul (|Z a|) 2 h, sq_abs, ← pow_mul]
    have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * h) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have htpow_pos : 0 < t ^ (2 * h) := pow_pos ht_pos _
    have h1 : t ^ (2 * h) * (Z a) ^ (2 * h) ≤
        (Nat.factorial (2 * h) : ℝ) * (Real.exp (t * Z a) + Real.exp (-t * Z a)) := by
      rw [← hZ_pow]
      exact (div_le_iff₀ hfac_pos).mp (le_trans hpow_le hexp_abs) |> fun h' => by linarith
    calc (Z a) ^ (2 * h) = (t ^ (2 * h) * (Z a) ^ (2 * h)) / t ^ (2 * h) := by
          field_simp [htpow_pos.ne']
      _ ≤ ((Nat.factorial (2 * h) : ℝ) * (Real.exp (t * Z a) + Real.exp (-t * Z a))) /
            t ^ (2 * h) := div_le_div_of_nonneg_right h1 htpow_pos.le
      _ = ((Nat.factorial (2 * h) : ℝ) / t ^ (2 * h)) *
            (Real.exp (t * Z a) + Real.exp (-t * Z a)) := by ring
  have hE_le : indepExp E 0 S (fun a => (Z a) ^ (2 * h)) ≤
      ((Nat.factorial (2 * h) : ℝ) / t ^ (2 * h)) * (2 * Real.exp (t ^ 2 * V_sq / 2)) := by
    calc indepExp E 0 S (fun a => (Z a) ^ (2 * h))
        ≤ indepExp E 0 S (fun a => ((Nat.factorial (2 * h) : ℝ) / t ^ (2 * h)) *
            (Real.exp (t * Z a) + Real.exp (-t * Z a))) :=
          indepExp_mono E 0 S hS hpt
      _ = ((Nat.factorial (2 * h) : ℝ) / t ^ (2 * h)) *
            (indepExp E 0 S (fun a => Real.exp (t * Z a)) +
             indepExp E 0 S (fun a => Real.exp (-t * Z a))) := by
          rw [indepExp_const_mul, indepExp_add]
      _ ≤ ((Nat.factorial (2 * h) : ℝ) / t ^ (2 * h)) *
            (Real.exp (t ^ 2 * V_sq / 2) + Real.exp ((-t) ^ 2 * V_sq / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [hmgf t, hmgf (-t)]
      _ = ((Nat.factorial (2 * h) : ℝ) / t ^ (2 * h)) * (2 * Real.exp (t ^ 2 * V_sq / 2)) := by
          rw [neg_sq]; ring
  have hfac_le : (Nat.factorial (2 * h) : ℝ) ≤ (2 * (h : ℝ)) ^ (2 * h) := by
    have hnat : Nat.factorial (2 * h) ≤ (2 * h) ^ (2 * h) := Nat.factorial_le_pow (2 * h)
    exact_mod_cast hnat
  have ht2h : t ^ (2 * h) = (2 * (h : ℝ) / V_sq) ^ h := by
    rw [pow_mul, ht_sq]
  have hexp_h : Real.exp (t ^ 2 * V_sq / 2) = (Real.exp 1) ^ h := by
    have hval : t ^ 2 * V_sq / 2 = (h : ℝ) := by
      rw [ht_sq]; field_simp [hVpos.ne']
    rw [hval, ← Real.exp_nat_mul, mul_one]
  calc indepExp E 0 S (fun a => (Z a) ^ (2 * h))
      ≤ ((Nat.factorial (2 * h) : ℝ) / t ^ (2 * h)) * (2 * Real.exp (t ^ 2 * V_sq / 2)) := hE_le
    _ ≤ ((2 * (h : ℝ)) ^ (2 * h) / (2 * (h : ℝ) / V_sq) ^ h) * (2 * (Real.exp 1) ^ h) := by
        rw [ht2h, hexp_h]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_right hfac_le (by positivity)
    _ = 2 * (2 * Real.exp 1 * (h : ℝ) * V_sq) ^ h := by
        have h2h_ne : 2 * (h : ℝ) ≠ 0 := by positivity
        have hbase : (2 * (h : ℝ)) ^ (2 * h) / (2 * (h : ℝ) / V_sq) ^ h =
            (2 * (h : ℝ) * V_sq) ^ h := by
          rw [pow_mul, ← div_pow]
          congr 1
          field_simp [h2h_ne]
        rw [hbase]
        have hcomb : (2 * (h : ℝ) * V_sq) ^ h * (Real.exp 1) ^ h =
            (2 * Real.exp 1 * (h : ℝ) * V_sq) ^ h := by
          rw [← mul_pow]; congr 1; ring
        linarith [hcomb]

/-! ## 2. Elementary prime sums: `∑_{p ≤ x} 1 / √p` -/

/-- Elementary bound `∑_{n=1}^N 1 / √n ≤ 2 √N` via `1 / √n ≤ 2 (√n - √(n - 1))`. -/
lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
          2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
        have hk1_pos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hdiff_eq :
            (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
              (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
          have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
            rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
          have h2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
          nlinarith
        rw [div_le_iff₀ hk1_pos]
        nlinarith [Real.sqrt_nonneg (k : ℝ),
          Real.sqrt_le_sqrt (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ k)]
      linarith

/-- Chebyshev dyadic bound: if `π(t) ≤ C_π t / log t` for `t ≥ 2`, then
`∑_{p ≤ x} 1 / √p ≤ (8 + 16 C_π) √x / log x` for all `x ≥ 4`. -/
lemma sum_prime_inv_sqrt_le_chebyshev {C_π : ℝ} (hCπ : 0 < C_π)
    (hpi : ∀ t : ℝ, 2 ≤ t → ((Nat.primesLE ⌊t⌋₊).card : ℝ) ≤ C_π * t / Real.log t)
    {x : ℝ} (hx : 4 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / Real.sqrt (p : ℝ) ≤
      (8 + 16 * C_π) * Real.sqrt x / Real.log x := by
  have hx_pos : 0 < x := by linarith
  have hsqx_ge2 : 2 ≤ Real.sqrt x := by
    have : Real.sqrt 4 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hsqx_pos : 0 < Real.sqrt x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  -- Split Nat.primesLE ⌊x⌋₊ into small (p ≤ √x) and large (√x < p ≤ x)
  let S_sm : Finset ℕ := (Nat.primesLE ⌊x⌋₊).filter fun p : ℕ => (p : ℝ) ≤ Real.sqrt x
  let S_lg : Finset ℕ := (Nat.primesLE ⌊x⌋₊).filter fun p : ℕ => Real.sqrt x < (p : ℝ)
  have hsplit :
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / Real.sqrt (p : ℝ) =
        (∑ p ∈ S_sm, (1 : ℝ) / Real.sqrt (p : ℝ)) +
        (∑ p ∈ S_lg, (1 : ℝ) / Real.sqrt (p : ℝ)) := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊x⌋₊)
      (fun p : ℕ => (p : ℝ) ≤ Real.sqrt x) (fun p : ℕ => (1 : ℝ) / Real.sqrt (p : ℝ))
    have hlg_eq : (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt x) = S_lg := by
      ext p; simp [S_lg]
    rw [hlg_eq] at hpart
    exact hpart.symm
  -- 1. Small primes: ≤ 2 √(√x) ≤ 8 √x / log x
  have hsm_le : ∑ p ∈ S_sm, (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 8 * Real.sqrt x / Real.log x := by
    have hsub : S_sm ⊆ Finset.Icc 1 ⌊Real.sqrt x⌋₊ := by
      intro p hp
      have hp1 := (Finset.mem_filter.mp hp).1
      have hp2 := (Finset.mem_filter.mp hp).2
      have hpr := (Nat.mem_primesBelow.mp hp1).2
      exact Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor hp2⟩
    have h1 : ∑ p ∈ S_sm, (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt (Real.sqrt x) := by
      calc ∑ p ∈ S_sm, (1 : ℝ) / Real.sqrt (p : ℝ)
          ≤ ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (1 : ℝ) / Real.sqrt (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 2 * Real.sqrt (⌊Real.sqrt x⌋₊ : ℝ) := sum_inv_sqrt_le _
        _ ≤ 2 * Real.sqrt (Real.sqrt x) := by
            gcongr; exact Nat.floor_le hsqx_pos.le
    have hlog_le : Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
      have hss_pos : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hsqx_pos
      have hx_eq : x = (Real.sqrt (Real.sqrt x)) ^ 4 := by
        have h1 : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x := Real.sq_sqrt hsqx_pos.le
        have h2 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx_pos.le
        calc x = (Real.sqrt x) ^ 2 := h2.symm
          _ = ((Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 := by rw [h1]
          _ = (Real.sqrt (Real.sqrt x)) ^ 4 := by ring
      have hlog4 : Real.log x = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by
        conv_lhs => rw [hx_eq]
        rw [Real.log_pow]; push_cast; ring
      have hle := Real.log_le_sub_one_of_pos hss_pos
      linarith
    rw [le_div_iff₀ hlogx_pos]
    have hss_sq : Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) = Real.sqrt x :=
      Real.mul_self_sqrt hsqx_pos.le
    calc (∑ p ∈ S_sm, (1 : ℝ) / Real.sqrt (p : ℝ)) * Real.log x
        ≤ (2 * Real.sqrt (Real.sqrt x)) * (4 * Real.sqrt (Real.sqrt x)) :=
          mul_le_mul h1 hlog_le hlogx_pos.le (by positivity)
      _ = 8 * (Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x)) := by ring
      _ = 8 * Real.sqrt x := by rw [hss_sq]
  -- 2. Large primes: dyadic decomposition k = 0, ..., K with K = Nat.log 2 ⌊√x⌋₊
  let K : ℕ := Nat.log 2 ⌊Real.sqrt x⌋₊
  have hfl_ge2 : 2 ≤ ⌊Real.sqrt x⌋₊ := Nat.le_floor (by exact_mod_cast hsqx_ge2)
  have h2K_le : (2 : ℝ) ^ K ≤ Real.sqrt x := by
    have hnat : 2 ^ K ≤ ⌊Real.sqrt x⌋₊ := Nat.pow_log_le_self 2 (by omega)
    exact le_trans (by exact_mod_cast hnat) (Nat.floor_le hsqx_pos.le)
  have hsqx_lt : Real.sqrt x < (2 : ℝ) ^ (K + 1) := by
    have hnat : ⌊Real.sqrt x⌋₊ < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊Real.sqrt x⌋₊
    have h1 : Real.sqrt x < (⌊Real.sqrt x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (⌊Real.sqrt x⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (K + 1) := by exact_mod_cast hnat
    linarith
  let block : ℕ → Finset ℕ := fun k =>
    S_lg.filter fun p => x / (2 : ℝ) ^ (k + 1) < (p : ℝ) ∧ (p : ℝ) ≤ x / (2 : ℝ) ^ k
  have hcover : S_lg ⊆ (Finset.range (K + 1)).biUnion block := by
    intro p hp
    have hp1 := (Finset.mem_filter.mp hp).1
    have hp_gt : Real.sqrt x < (p : ℝ) := (Finset.mem_filter.mp hp).2
    have hp_le_x : (p : ℝ) ≤ x := by
      have hlt : p < ⌊x⌋₊ + 1 := (Nat.mem_primesBelow.mp hp1).1
      exact le_trans (by exact_mod_cast (Nat.lt_succ_iff.mp hlt)) (Nat.floor_le hx_pos.le)
    have hlow : x / (2 : ℝ) ^ (K + 1) < (p : ℝ) := by
      have h1 : x / (2 : ℝ) ^ (K + 1) < x / Real.sqrt x :=
        div_lt_div_of_pos_left hx_pos hsqx_pos hsqx_lt
      have h2 : x / Real.sqrt x = Real.sqrt x := Real.div_sqrt
      linarith
    -- Pick the smallest k ≤ K with x / 2^(k+1) < p
    have hex : ∃ k : ℕ, x / (2 : ℝ) ^ (k + 1) < (p : ℝ) := ⟨K, hlow⟩
    let k0 := Nat.find hex
    have hk0_spec : x / (2 : ℝ) ^ (k0 + 1) < (p : ℝ) := Nat.find_spec hex
    have hk0_le : k0 ≤ K := Nat.find_min' hex hlow
    have hk0_up : (p : ℝ) ≤ x / (2 : ℝ) ^ k0 := by
      cases hk : k0 with
      | zero => simpa using hp_le_x
      | succ m =>
          have hnot := Nat.find_min hex (show m < k0 by omega)
          push Not at hnot
          simpa [hk] using hnot
    exact Finset.mem_biUnion.mpr ⟨k0, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hp, hk0_spec, hk0_up⟩⟩
  have hblock_bound : ∀ k ∈ Finset.range (K + 1),
      ∑ p ∈ block k, (1 : ℝ) / Real.sqrt (p : ℝ) ≤
        2 * Real.sqrt 2 * C_π * (Real.sqrt x / Real.log x) * ((1 / Real.sqrt 2) ^ k) := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2k_le : (2 : ℝ) ^ k ≤ Real.sqrt x :=
      le_trans (pow_le_pow_right₀ (by norm_num) hkK) h2K_le
    have htk_ge : Real.sqrt x ≤ x / (2 : ℝ) ^ k := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.sqrt x * (2 : ℝ) ^ k ≤ Real.sqrt x * Real.sqrt x :=
            mul_le_mul_of_nonneg_left h2k_le hsqx_pos.le
        _ = x := Real.mul_self_sqrt hx_pos.le
    have htk_ge2 : 2 ≤ x / (2 : ℝ) ^ k := le_trans hsqx_ge2 htk_ge
    have hlog_tk : Real.log x / 2 ≤ Real.log (x / (2 : ℝ) ^ k) := by
      have h1 : Real.log (Real.sqrt x) ≤ Real.log (x / (2 : ℝ) ^ k) :=
        Real.log_le_log hsqx_pos htk_ge
      rw [Real.log_sqrt hx_pos.le] at h1
      exact h1
    have hcard_le : ((block k).card : ℝ) ≤ 2 * C_π * (x / (2 : ℝ) ^ k) / Real.log x := by
      have hsub : block k ⊆ Nat.primesLE ⌊x / (2 : ℝ) ^ k⌋₊ := by
        intro p hp
        have hf := Finset.mem_filter.mp hp
        have hpr := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hf.1).1).2
        exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (Nat.le_floor hf.2.2), hpr⟩
      calc ((block k).card : ℝ)
          ≤ ((Nat.primesLE ⌊x / (2 : ℝ) ^ k⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ C_π * (x / (2 : ℝ) ^ k) / Real.log (x / (2 : ℝ) ^ k) := hpi _ htk_ge2
        _ ≤ C_π * (x / (2 : ℝ) ^ k) / (Real.log x / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_tk
        _ = 2 * C_π * (x / (2 : ℝ) ^ k) / Real.log x := by ring
    have hterm_le : ∀ p ∈ block k,
        (1 : ℝ) / Real.sqrt (p : ℝ) ≤ Real.sqrt 2 * (Real.sqrt 2) ^ k / Real.sqrt x := by
      intro p hp
      have hgt := (Finset.mem_filter.mp hp).2.1
      have hsqrt_gt : Real.sqrt (x / (2 : ℝ) ^ (k + 1)) ≤ Real.sqrt (p : ℝ) :=
        Real.sqrt_le_sqrt hgt.le
      have hsqrt_pos : 0 < Real.sqrt (x / (2 : ℝ) ^ (k + 1)) := Real.sqrt_pos.mpr (by positivity)
      have h1 : 1 / Real.sqrt (p : ℝ) ≤ 1 / Real.sqrt (x / (2 : ℝ) ^ (k + 1)) :=
        one_div_le_one_div_of_le hsqrt_pos hsqrt_gt
      have h2 : Real.sqrt (x / (2 : ℝ) ^ (k + 1)) =
          Real.sqrt x / (Real.sqrt 2 * (Real.sqrt 2) ^ k) := by
        have hsq2pow : Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := by
          have hall : ∀ n : ℕ, Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := fun n => by
            induction n with
            | zero => simp
            | succ m ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
          exact hall k
        rw [Real.sqrt_div hx_pos.le, pow_succ', Real.sqrt_mul (by norm_num), hsq2pow]
      rw [h2, one_div_div] at h1
      exact h1
    calc ∑ p ∈ block k, (1 : ℝ) / Real.sqrt (p : ℝ)
        ≤ ∑ _p ∈ block k, (Real.sqrt 2 * (Real.sqrt 2) ^ k / Real.sqrt x) :=
          Finset.sum_le_sum hterm_le
      _ = ((block k).card : ℝ) * (Real.sqrt 2 * (Real.sqrt 2) ^ k / Real.sqrt x) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * C_π * (x / (2 : ℝ) ^ k) / Real.log x) *
            (Real.sqrt 2 * (Real.sqrt 2) ^ k / Real.sqrt x) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 2 * Real.sqrt 2 * C_π * (Real.sqrt x / Real.log x) * ((1 / Real.sqrt 2) ^ k) := by
          have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have h2eq : (2 : ℝ) ^ k = (Real.sqrt 2) ^ k * (Real.sqrt 2) ^ k := by
            rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
          have hxdiv : x / Real.sqrt x = Real.sqrt x := Real.div_sqrt
          rw [one_div_pow, h2eq]
          have hlhs : (2 * C_π * (x / ((Real.sqrt 2) ^ k * (Real.sqrt 2) ^ k)) / Real.log x) *
              (Real.sqrt 2 * (Real.sqrt 2) ^ k / Real.sqrt x) =
              2 * Real.sqrt 2 * C_π * ((x / Real.sqrt x) / Real.log x) * (1 / (Real.sqrt 2) ^ k) := by
            field_simp [hsqx_pos.ne', hlogx_pos.ne', hs2]
          rw [hlhs, hxdiv]
  have hgeom : ∑ k ∈ Finset.range (K + 1), (1 / Real.sqrt 2) ^ k ≤ 4 := by
    have hr_lt : (1 : ℝ) / Real.sqrt 2 < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hr_le : (1 : ℝ) / Real.sqrt 2 ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    rw [geom_sum_eq hr_lt.ne]
    have h1 : ((1 / Real.sqrt 2) ^ (K + 1) - 1) / (1 / Real.sqrt 2 - 1) =
        (1 - (1 / Real.sqrt 2) ^ (K + 1)) / (1 - 1 / Real.sqrt 2) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [h1]
    have hden_pos : 0 < 1 - 1 / Real.sqrt 2 := by linarith
    calc (1 - (1 / Real.sqrt 2) ^ (K + 1)) / (1 - 1 / Real.sqrt 2)
        ≤ 1 / (1 - 1 / Real.sqrt 2) := div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) (K + 1)]) hden_pos.le
      _ ≤ 1 / (1 / 4 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ = 4 := by norm_num
  have hbiUnion_le : ∀ s : Finset ℕ,
      ∑ p ∈ s.biUnion block, (1 : ℝ) / Real.sqrt (p : ℝ) ≤
        ∑ k ∈ s, ∑ p ∈ block k, (1 : ℝ) / Real.sqrt (p : ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hunion : ∑ p ∈ block a ∪ t.biUnion block, (1 : ℝ) / Real.sqrt (p : ℝ) ≤
            (∑ p ∈ block a, (1 : ℝ) / Real.sqrt (p : ℝ)) +
            (∑ p ∈ t.biUnion block, (1 : ℝ) / Real.sqrt (p : ℝ)) := by
          have := Finset.sum_union_inter (s₁ := block a) (s₂ := t.biUnion block)
            (f := fun p : ℕ => (1 : ℝ) / Real.sqrt (p : ℝ))
          have hnn : 0 ≤ ∑ p ∈ block a ∩ t.biUnion block, (1 : ℝ) / Real.sqrt (p : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          linarith
        linarith
  have hlg_le : ∑ p ∈ S_lg, (1 : ℝ) / Real.sqrt (p : ℝ) ≤ 16 * C_π * Real.sqrt x / Real.log x := by
    calc ∑ p ∈ S_lg, (1 : ℝ) / Real.sqrt (p : ℝ)
        ≤ ∑ p ∈ (Finset.range (K + 1)).biUnion block, (1 : ℝ) / Real.sqrt (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
      _ ≤ ∑ k ∈ Finset.range (K + 1), ∑ p ∈ block k, (1 : ℝ) / Real.sqrt (p : ℝ) :=
          hbiUnion_le _
      _ ≤ ∑ k ∈ Finset.range (K + 1),
            2 * Real.sqrt 2 * C_π * (Real.sqrt x / Real.log x) * ((1 / Real.sqrt 2) ^ k) :=
          Finset.sum_le_sum hblock_bound
      _ = 2 * Real.sqrt 2 * C_π * (Real.sqrt x / Real.log x) *
            ∑ k ∈ Finset.range (K + 1), (1 / Real.sqrt 2) ^ k := by rw [← Finset.mul_sum]
      _ ≤ 2 * Real.sqrt 2 * C_π * (Real.sqrt x / Real.log x) * 4 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ 16 * C_π * Real.sqrt x / Real.log x := by
          have hs2 : Real.sqrt 2 ≤ 2 := by
            nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
          have hfac : 2 * Real.sqrt 2 * 4 ≤ 16 := by linarith
          have hpos : 0 ≤ C_π * (Real.sqrt x / Real.log x) := by positivity
          calc 2 * Real.sqrt 2 * C_π * (Real.sqrt x / Real.log x) * 4
              = (2 * Real.sqrt 2 * 4) * (C_π * (Real.sqrt x / Real.log x)) := by ring
            _ ≤ 16 * (C_π * (Real.sqrt x / Real.log x)) := mul_le_mul_of_nonneg_right hfac hpos
            _ = 16 * C_π * Real.sqrt x / Real.log x := by ring
  rw [hsplit]
  have : 8 * Real.sqrt x / Real.log x + 16 * C_π * Real.sqrt x / Real.log x =
      (8 + 16 * C_π) * Real.sqrt x / Real.log x := by ring
  linarith

/-! ## 3. Helper bounds for `P_sum`, `P_prime`, and `progAvg` -/

lemma abs_P_sum_sub_P_prime_le (E : ShortEllipticCurve) (B : Finset ℕ)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    {x : ℝ} (hx : 2 ≤ x) (d : ℤ) :
    |P_sum E B x d - P_prime E B x d| ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ) := by
  unfold P_sum P_prime
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ p ∈ Nat.primesLE ⌊x⌋₊ \ B,
      |(E.ap p * (chiQuad d p : ℝ) / Real.sqrt (p : ℝ) * wSmooth x p +
        ((E.ap p) ^ 2 - 2) * (chiQuad d p : ℝ) ^ 2 / (2 * (p : ℝ)) * wSmooth x (p ^ 2)) -
        E.ap p * (chiQuad d p : ℝ) / Real.sqrt (p : ℝ) * wSmooth x p| ≤ (1 : ℝ) / (p : ℝ) := by
    intro p hp
    rw [add_sub_cancel_left]
    have hpr : p.Prime := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2
    have hpB : p ∉ B := (Finset.mem_sdiff.mp hp).2
    have hap : |E.ap p| ≤ 2 := hhasse p hpr hpB
    have hap_sq : |(E.ap p) ^ 2 - 2| ≤ 2 := by
      have h1 : (E.ap p) ^ 2 ≤ 4 := by
        have := sq_le_sq.mpr (show |E.ap p| ≤ |(2 : ℝ)| by simpa using hap)
        linarith
      have h2 : 0 ≤ (E.ap p) ^ 2 := sq_nonneg _
      rw [abs_le]; constructor <;> linarith
    have hchi : |(chiQuad d p : ℝ) ^ 2| ≤ 1 := by
      have hval : chiQuad d p = 0 ∨ chiQuad d p = 1 ∨ chiQuad d p = -1 := by
        unfold chiQuad; exact jacobiSym.trichotomy d p
      rcases hval with h | h | h <;> rw [h] <;> norm_num
    have hw_nn : 0 ≤ wSmooth x (p ^ 2) := wSmooth_nonneg x (p ^ 2)
    have hw_le : wSmooth x (p ^ 2) ≤ 1 := wSmooth_le_one (by linarith) (Nat.one_le_pow 2 p hpr.pos)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hw_nn, abs_of_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ))]
    calc |(E.ap p) ^ 2 - 2| * |(chiQuad d p : ℝ) ^ 2| / (2 * (p : ℝ)) * wSmooth x (p ^ 2)
        ≤ 2 * 1 / (2 * (p : ℝ)) * 1 := by
          apply mul_le_mul _ hw_le hw_nn (by positivity)
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul hap_sq hchi (abs_nonneg _) (by norm_num)
      _ = 1 / (p : ℝ) := by field_simp [hp_pos.ne']
  calc |∑ p ∈ Nat.primesLE ⌊x⌋₊ \ B, _|
      ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊ \ B, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊ \ B, (1 : ℝ) / (p : ℝ) := Finset.sum_le_sum hterm
    _ ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity

lemma progAvg_zero_mono (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) {M X : ℝ} (hM : 0 < M)
    (Lval : ℤ → ℝ) {F G : ℤ → ℝ}
    (hFG : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 → F d ≤ G d) :
    progAvg N₀ κ a Φ M X Lval 0 F ≤ progAvg N₀ κ a Φ M X Lval 0 G := by
  unfold progAvg
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hM.le)
  apply Finset.sum_le_sum
  intro d hd
  simp only [↓reduceIte, mul_one]
  by_cases hΦ : Φ.Φ ((κ : ℝ) * (d : ℝ) / X) = 0
  · simp [hΦ]
  · exact mul_le_mul_of_nonneg_left (hFG d hd hΦ) (Φ.nonneg _)

lemma progAvg_zero_add (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) (M X : ℝ)
    (Lval : ℤ → ℝ) (F G : ℤ → ℝ) :
    progAvg N₀ κ a Φ M X Lval 0 (fun d => F d + G d) =
      progAvg N₀ κ a Φ M X Lval 0 F + progAvg N₀ κ a Φ M X Lval 0 G := by
  unfold progAvg
  simp only [↓reduceIte, mul_one, mul_add, Finset.sum_add_distrib]

lemma progAvg_zero_const_mul (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) (M X : ℝ)
    (Lval : ℤ → ℝ) (c : ℝ) (F : ℤ → ℝ) :
    progAvg N₀ κ a Φ M X Lval 0 (fun d => c * F d) =
      c * progAvg N₀ κ a Φ M X Lval 0 F := by
  unfold progAvg
  simp only [↓reduceIte, mul_one]
  have h1 : ∑ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) * (c * F d) =
      c * ∑ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) * F d := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
  rw [h1]; ring

lemma progAvg_zero_sum {ι : Type*} (s : Finset ι) (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight)
    (M X : ℝ) (Lval : ℤ → ℝ) (F : ι → ℤ → ℝ) :
    progAvg N₀ κ a Φ M X Lval 0 (fun d => ∑ i ∈ s, F i d) =
      ∑ i ∈ s, progAvg N₀ κ a Φ M X Lval 0 (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [progAvg]
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [progAvg_zero_add, ih]

/-- Even-moment bound for `P_prime E B x d` under `ν_0`: if `3 ≤ x ≤ X` and `x^{2h} ≤ X^{1/100}`,
then `∫ P'(x, d)^{2h} dν_0 ≤ 2 (2 e h V_sq)^h + C_tr (4 √x)^{2h} X^{-1/11}`. -/
lemma progAvg_P_prime_even_moment (E : ShortEllipticCurve) (B : Finset ℕ)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) (Lval : ℤ → ℝ)
    (rs : RS15ProgressionInput E B N₀ κ a Φ Lval)
    {C_tr : ℝ} (hCtr_nn : 0 ≤ C_tr)
    (htr : ∀ X : ℝ, 2 ≤ X → ∀ P : CharPoly B, (P.length : ℝ) ≤ X ^ (1 / 100 : ℝ) →
      |progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => P.eval (chiQuad d)) - P.indepMean E 0| ≤
        C_tr * X ^ (-(1 / 11 : ℝ)) * P.coeffNorm)
    {X x V_sq : ℝ} (hX : 2 ≤ X) (hx : 3 ≤ x)
    (hVpos : 0 < V_sq) (hVle : ∑ p ∈ Nat.primesLE ⌊x⌋₊ \ B, (4 : ℝ) / (p : ℝ) ≤ V_sq)
    {h : ℕ} (hh : 1 ≤ h) (hxpow : x ^ (2 * h) ≤ X ^ (1 / 100 : ℝ)) :
    progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => (P_prime E B x d) ^ (2 * h)) ≤
      2 * (2 * Real.exp 1 * (h : ℝ) * V_sq) ^ h +
        C_tr * (4 * Real.sqrt x) ^ (2 * h) * X ^ (-(1 / 11 : ℝ)) := by
  let S := Nat.primesLE ⌊x⌋₊ \ B
  have hS_pr : ∀ p ∈ S, p.Prime ∧ p ∉ B := fun p hp =>
    ⟨(Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2, (Finset.mem_sdiff.mp hp).2⟩
  have hS3 : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2 := by
    intro p hp
    obtain ⟨hpr, hpB⟩ := hS_pr p hp
    have hne2 : p ≠ 2 := fun h => hpB (h ▸ rs.h2B)
    have hp2 := hpr.two_le
    exact ⟨by omega, hhasse p hpr hpB⟩
  let c : ℕ → ℝ := fun p => E.ap p / Real.sqrt (p : ℝ) * wSmooth x p
  let P_poly : CharPoly B := charPolyPrimeLin rs.hB_prime S hS_pr c
  let Q : CharPoly B := charPolyPow rs.hB_prime P_poly (2 * h)
  have hP_eval : ∀ χ : ℕ → ℤ, P_poly.eval χ =
      ∑ p ∈ S, c p * (χ p : ℝ) := by
    intro χ
    unfold P_poly charPolyPrimeLin CharPoly.eval
    dsimp only
    apply Finset.sum_congr rfl
    intro p hp
    have hpr := (hS_pr p hp).1
    rw [hpr.primeFactors, Finset.prod_singleton, hpr.factorization_self, pow_one]
  have hQ_eval_d : ∀ d : ℤ, Q.eval (chiQuad d) = (P_prime E B x d) ^ (2 * h) := by
    intro d
    rw [charPolyPow_eval, hP_eval]
    congr 1
    unfold P_prime
    apply Finset.sum_congr rfl
    intro p _; dsimp only [c]; ring
  have hP_len : P_poly.length ≤ ⌊x⌋₊ := by
    unfold P_poly charPolyPrimeLin CharPoly.length
    dsimp only
    rw [Finset.sup_le_iff]
    intro p hp
    exact Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).1
  have hQ_len : (Q.length : ℝ) ≤ X ^ (1 / 100 : ℝ) := by
    have h1 : Q.length ≤ (max 1 P_poly.length) ^ (2 * h) := charPolyPow_length rs.hB_prime P_poly (2 * h)
    have h2 : max 1 P_poly.length ≤ ⌊x⌋₊ := max_le (Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ x by norm_num; linarith)) hP_len
    have h3 : (Q.length : ℝ) ≤ (⌊x⌋₊ : ℝ) ^ (2 * h) := by
      exact_mod_cast le_trans h1 (Nat.pow_le_pow_left h2 _)
    have h4 : (⌊x⌋₊ : ℝ) ^ (2 * h) ≤ x ^ (2 * h) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) _
    linarith
  have hP_cn : P_poly.coeffNorm ≤ 4 * Real.sqrt x := by
    unfold P_poly charPolyPrimeLin CharPoly.coeffNorm
    dsimp only
    have hterm : ∀ p ∈ S, |c p| ≤ 2 * (1 / Real.sqrt (p : ℝ)) := by
      intro p hp
      obtain ⟨hpr, hpB⟩ := hS_pr p hp
      have hap : |E.ap p| ≤ 2 := hhasse p hpr hpB
      have hw_nn : 0 ≤ wSmooth x p := wSmooth_nonneg x p
      have hw_le : wSmooth x p ≤ 1 := wSmooth_le_one (by linarith) hpr.one_le
      dsimp only [c]
      rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hw_nn]
      calc |E.ap p| / Real.sqrt (p : ℝ) * wSmooth x p
          ≤ 2 / Real.sqrt (p : ℝ) * 1 := by
            apply mul_le_mul _ hw_le hw_nn (by positivity)
            exact div_le_div_of_nonneg_right hap (Real.sqrt_nonneg _)
        _ = 2 * (1 / Real.sqrt (p : ℝ)) := by ring
    have hsub : S ⊆ Finset.Icc 1 ⌊x⌋₊ := by
      intro p hp
      have hlt := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).1
      exact Finset.mem_Icc.mpr ⟨(hS_pr p hp).1.one_le, Nat.lt_succ_iff.mp hlt⟩
    calc ∑ p ∈ S, |c p|
        ≤ ∑ p ∈ S, 2 * (1 / Real.sqrt (p : ℝ)) := Finset.sum_le_sum hterm
      _ = 2 * ∑ p ∈ S, (1 : ℝ) / Real.sqrt (p : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
      _ ≤ 2 * (2 * Real.sqrt (⌊x⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_le _) (by norm_num)
      _ ≤ 2 * (2 * Real.sqrt x) := by gcongr; exact Nat.floor_le (by linarith)
      _ = 4 * Real.sqrt x := by ring
  have hQ_cn : Q.coeffNorm ≤ (4 * Real.sqrt x) ^ (2 * h) := by
    have h1 := charPolyPow_coeffNorm rs.hB_prime P_poly (2 * h)
    have hP_nn : 0 ≤ P_poly.coeffNorm := Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact le_trans h1 (pow_le_pow_left₀ hP_nn hP_cn _)
  have htransf := htr X hX Q hQ_len
  have hQ_prog : progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => (P_prime E B x d) ^ (2 * h)) =
      progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => Q.eval (chiQuad d)) := by
    congr 1; funext d; exact (hQ_eval_d d).symm
  have hQ_supp : ∀ n ∈ Q.supp, n.primeFactors ⊆ S := by
    have hP_supp : ∀ n ∈ P_poly.supp, n.primeFactors ⊆ S := by
      intro p hp
      rw [(hS_pr p hp).1.primeFactors]
      exact Finset.singleton_subset_iff.mpr hp
    have hpow_supp : ∀ k : ℕ, ∀ n ∈ (charPolyPow rs.hB_prime P_poly k).supp, n.primeFactors ⊆ S := by
      intro k
      induction k with
      | zero =>
          intro n hn
          rw [charPolyPow, charPolyOne] at hn
          dsimp only at hn
          rw [Finset.mem_singleton.mp hn]
          simp
      | succ k ih =>
          intro m hm
          rw [charPolyPow, charPolyMul] at hm
          dsimp only at hm
          rcases Finset.mem_image.mp hm with ⟨⟨a, b⟩, hab, rfl⟩
          rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
          have ha0 : a ≠ 0 := by have := (P_poly.coprime_B a ha).1; omega
          have hb0 : b ≠ 0 := by have := ((charPolyPow rs.hB_prime P_poly k).coprime_B b hb).1; omega
          rw [Nat.primeFactors_mul ha0 hb0]
          exact Finset.union_subset (hP_supp a ha) (ih b hb)
    exact hpow_supp (2 * h)
  have hQ_mean : Q.indepMean E 0 =
      indepExp E 0 S (fun a => (∑ p : S, c p.1 * (val3 (a p) : ℝ)) ^ (2 * h)) := by
    rw [charPoly_indepMean_eq_indepExp E 0 hS3 Q hQ_supp]
    congr 1; funext assign
    rw [charPolyPow_eval, hP_eval]
    congr 1
    rw [← Finset.sum_attach S]
    apply Finset.sum_congr rfl
    intro ⟨p, hp⟩ _
    simp [extAssign, hp]
  have hc_sq : ∑ p ∈ S, (c p) ^ 2 ≤ V_sq := by
    calc ∑ p ∈ S, (c p) ^ 2
        ≤ ∑ p ∈ S, (4 : ℝ) / (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hpr, hpB⟩ := hS_pr p hp
          have hap : (E.ap p) ^ 2 ≤ 4 := by
            have := sq_le_sq.mpr (show |E.ap p| ≤ |(2 : ℝ)| by simpa using hhasse p hpr hpB)
            linarith
          have hw_nn : 0 ≤ wSmooth x p := wSmooth_nonneg x p
          have hw_le : wSmooth x p ≤ 1 := wSmooth_le_one (by linarith) hpr.one_le
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
          dsimp only [c]
          rw [mul_pow, div_pow, Real.sq_sqrt hp_pos.le]
          calc (E.ap p) ^ 2 / (p : ℝ) * (wSmooth x p) ^ 2
              ≤ 4 / (p : ℝ) * 1 := by
                apply mul_le_mul (div_le_div_of_nonneg_right hap hp_pos.le)
                  (by nlinarith) (sq_nonneg _) (by positivity)
            _ = 4 / (p : ℝ) := mul_one _
      _ ≤ V_sq := hVle
  have hsubg := subgaussian_even_moment E S hS3 c hVpos hc_sq hh
  rw [hQ_prog]
  have hdiff : progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => Q.eval (chiQuad d)) ≤
      Q.indepMean E 0 + C_tr * X ^ (-(1 / 11 : ℝ)) * Q.coeffNorm := by
    linarith [(abs_le.mp htransf).2]
  have hcn_mul : C_tr * X ^ (-(1 / 11 : ℝ)) * Q.coeffNorm ≤
      C_tr * (4 * Real.sqrt x) ^ (2 * h) * X ^ (-(1 / 11 : ℝ)) := by
    calc C_tr * X ^ (-(1 / 11 : ℝ)) * Q.coeffNorm
        ≤ C_tr * X ^ (-(1 / 11 : ℝ)) * (4 * Real.sqrt x) ^ (2 * h) :=
          mul_le_mul_of_nonneg_left hQ_cn (mul_nonneg hCtr_nn (Real.rpow_nonneg (by linarith) _))
      _ = C_tr * (4 * Real.sqrt x) ^ (2 * h) * X ^ (-(1 / 11 : ℝ)) := by ring
  rw [hQ_mean] at hdiff
  linarith

/-! ## 4. Proof of Lemma 3.2 (`maj:rough`) -/

set_option maxHeartbeats 1600000 in
/-- Full proof of Lemma 3.2 (`maj:rough`): `∫ L_d^k dν_0 ≤ exp(C H)` for fixed `k > 0`. -/
theorem lem_3_2_rough_moments_proof (E : ShortEllipticCurve) (B : Finset ℕ)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (primes : PrimeSumCitedInput E B)
    (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) (dom : ℤ → Prop) (Lval : ℤ → ℝ)
    (hL_nonneg : ∀ X : ℝ, 2 ≤ X → ∀ d ∈ coprimeProgFinset N₀ κ a X,
      Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 → 0 ≤ Lval d)
    (hprog_fund : ∀ X : ℝ, 2 ≤ X → ∀ d ∈ coprimeProgFinset N₀ κ a X,
      Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 → Int.IsFundamentalDiscr d ∧ dom d)
    (rs : RS15ProgressionInput E B N₀ κ a Φ Lval)
    (N : ℕ) (hN : 0 < N) (rh : EllipticRHExplicitInput E B N dom Lval)
    {k : ℝ} (hk : 0 < k) :
    ∃ (C X₀ : ℝ), 0 < C ∧ 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => (Lval d) ^ k) ≤
        Real.exp (C * logLog X) := by
  obtain ⟨C_E, hCE_pos, hrh⟩ := prop_3_1_rh_majorant_proof E B N hN dom Lval rh
  obtain ⟨C_tr, hCtr_pos, htr⟩ := charPoly_transfer E B rs.h2B hhasse N₀ κ a Φ Lval rs 0
  obtain ⟨C_π, hCπ_pos, hpi⟩ := primes.chebyshev_pi
  obtain ⟨C_m2, hCm2_pos, hm2⟩ := primes.mertens_second
  -- Explicit constants
  let A : ℝ := 4 * max 1 C_E
  have hA_ge4 : 4 ≤ A := by dsimp only [A]; linarith [le_max_left (1 : ℝ) C_E]
  have hA_pos : 0 < A := by linarith
  have hA_CE : 4 * C_E ≤ A := by dsimp only [A]; linarith [le_max_right (1 : ℝ) C_E]
  let C_ceil : ℝ := (8 + 16 * C_π) + (1 + C_m2) + C_E / 2
  have hCceil_pos : 0 < C_ceil := by positivity
  let C₂ : ℝ := max (400 * A)
    (max (4 * (1 + C_m2))
      (32 * Real.exp 1 * (1 + C_m2) / (200 * A) * Real.exp (800 * A * k) + 1))
  have hC2_pos : 0 < C₂ := by
    have : 400 * A ≤ C₂ := le_max_left _ _
    linarith
  -- Choose H₀ large enough for all asymptotic comparisons
  let H₀ : ℝ := max 4 (max (2 * C_ceil / A)
    (max (48 * C_ceil * (Real.log 16 / (200 * A) + k + 1)) (1 + C_m2)))
  have hH0_ge4 : 4 ≤ H₀ := le_max_left _ _
  -- Choose X₀ large enough that logLog X ≥ H₀ and (log X)^2 ≤ X and exp(k) + ... ≤ exp(C H)
  let K_tail : ℝ := 2 * Real.exp k / (1 - Real.exp (-k)) + C_tr * Real.exp (2 * k) + (1 + C_tr) * Real.exp k
  have h1mek_pos : 0 < 1 - Real.exp (-k) := by
    have : Real.exp (-k) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hKtail_pos : 0 < K_tail := by positivity
  let C_out : ℝ := k * C₂ + Real.log (1 + K_tail) + 1
  have hCout_pos : 0 < C_out := by
    have : 0 ≤ Real.log (1 + K_tail) := Real.log_nonneg (by linarith)
    have : 0 < k * C₂ := mul_pos hk hC2_pos
    linarith
  let X₀ : ℝ := max 16 (Real.exp (Real.exp (max H₀ (Real.log (max 4 (48 * (C_ceil + 2)))))))
  have hX0_16 : 16 ≤ X₀ := le_max_left _ _
  refine ⟨C_out, X₀, hCout_pos, hX0_16, ?_⟩
  intro X hX
  have hX_ge16 : 16 ≤ X := le_trans hX0_16 hX
  have hX_pos : 0 < X := by linarith
  have hX_gt1 : 1 < X := by linarith
  let H : ℝ := logLog X
  have hH_ge_big : max H₀ (Real.log (max 4 (48 * (C_ceil + 2)))) ≤ H := by
    have hX_exp : Real.exp (Real.exp (max H₀ (Real.log (max 4 (48 * (C_ceil + 2)))))) ≤ X :=
      le_trans (le_max_right _ _) hX
    have hlog1 : Real.exp (max H₀ (Real.log (max 4 (48 * (C_ceil + 2))))) ≤ Real.log X := by
      have := Real.log_le_log (Real.exp_pos _) hX_exp
      simpa using this
    have hlog2 := Real.log_le_log (Real.exp_pos _) hlog1
    simpa [H, logLog] using hlog2
  have hH_ge_H0 : H₀ ≤ H := le_trans (le_max_left _ _) hH_ge_big
  have hH_ge4 : 4 ≤ H := le_trans hH0_ge4 hH_ge_H0
  have hH_pos : 0 < H := by linarith
  have hlogX_ge_eH : Real.exp H ≤ Real.log X := by
    have hlogX_pos : 0 < Real.log X := Real.log_pos hX_gt1
    rw [show H = Real.log (Real.log X) from rfl, Real.exp_log hlogX_pos]
  have hlogX_ge4 : 4 ≤ Real.log X := by
    have h1 : Real.exp 4 ≤ Real.exp H := Real.exp_le_exp.mpr hH_ge4
    have h2 : (4 : ℝ) ≤ Real.exp 4 := by
      have := Real.add_one_le_exp (4 : ℝ); linarith
    linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have hlogX_ge_big : max 4 (48 * (C_ceil + 2)) ≤ Real.log X := by
    have h1 : Real.log (max 4 (48 * (C_ceil + 2))) ≤ H :=
      le_trans (le_max_right _ _) hH_ge_big
    have h2 : max 4 (48 * (C_ceil + 2)) ≤ Real.exp H := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < max 4 (48 * (C_ceil + 2)))]
      exact Real.exp_le_exp.mpr h1
    linarith
  have hlogX_sq_le_X : (Real.log X) ^ 2 ≤ X := by
    -- log X ≤ 4 X^{1/4} implies (log X)^2 ≤ 16 X^{1/2}; better: log X = 4 log(X^{1/4}) ≤ 4 (X^{1/4} - 1)
    -- Even simpler: X = exp(log X) ≥ 1 + log X + (log X)^2 / 2, and for t ≥ 4, exp(t) ≥ t^2 since t^2/2 ≤ ... wait:
    -- exp(t/2) ≥ 1 + t/2 ≥ t/2, wait exp(t/2) ≥ 1 + t/2 + t^2/8? Just use Real.pow_div_factorial_le_exp!
    have hpow := Real.pow_div_factorial_le_exp (Real.log X) hlogX_pos.le 3
    rw [Real.exp_log hX_pos] at hpow
    have h3f : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [h3f] at hpow
    -- Since log X ≥ 6? Check: exp(4) > 54 > 6!
    have hlogX_ge6 : 6 ≤ Real.log X := by
      have h1 : (6 : ℝ) ≤ Real.exp 4 := by
        have h2 := Real.pow_div_factorial_le_exp (4 : ℝ) (by norm_num) 2
        have h2f : (Nat.factorial 2 : ℝ) = 2 := by norm_num
        rw [h2f] at h2; linarith
      have h3 : Real.exp 4 ≤ Real.exp H := Real.exp_le_exp.mpr hH_ge4
      linarith
    have hsq_le : (Real.log X) ^ 2 ≤ (Real.log X) ^ 3 / 6 := by nlinarith
    linarith
  -- Step 1: Pointwise ceiling: for d in support of Φ with 0 < Lval d, log(Lval d) ≤ C_ceil * log X / H
  have hceil : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
      0 < Lval d → Real.log (Lval d) ≤ C_ceil * (Real.log X / H) := by
    intro d hd hΦ hLpos
    obtain ⟨hfund, hdom⟩ := hprog_fund X (by linarith) d hd hΦ
    have hd_abs : (|d| : ℝ) ≤ 3 * X := by
      have hmem := (Finset.mem_filter.mp hd).1
      rw [Finset.mem_Icc] at hmem
      have h1 : (|d| : ℝ) ≤ (⌊3 * X⌋ : ℝ) := by
        exact_mod_cast abs_le.mpr hmem
      exact le_trans h1 (Int.floor_le (3 * X))
    let x1 : ℝ := (Real.log X) ^ 2
    have hx1_ge4 : 4 ≤ x1 := by dsimp only [x1]; nlinarith
    have hx1_leX : x1 ≤ X := hlogX_sq_le_X
    have hrh1 := hrh X (by linarith) d hfund hdom hd_abs hLpos x1 (by linarith) hx1_leX
    have hlog_x1 : Real.log x1 = 2 * H := by
      dsimp only [x1, H, logLog]; rw [Real.log_pow]; push_cast; ring
    have hsqrt_x1 : Real.sqrt x1 = Real.log X := Real.sqrt_sq hlogX_pos.le
    -- Bound P_prime E B x1 d ≤ (8 + 16 C_π) * log X / H
    have hP'_le : P_prime E B x1 d ≤ (8 + 16 * C_π) * (Real.log X / H) := by
      unfold P_prime
      calc ∑ p ∈ Nat.primesLE ⌊x1⌋₊ \ B,
              E.ap p * (chiQuad d p : ℝ) / Real.sqrt (p : ℝ) * wSmooth x1 p
          ≤ ∑ p ∈ Nat.primesLE ⌊x1⌋₊ \ B, 2 * (1 / Real.sqrt (p : ℝ)) := by
            apply Finset.sum_le_sum
            intro p hp
            have hpr := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2
            have hpB := (Finset.mem_sdiff.mp hp).2
            have hap : |E.ap p| ≤ 2 := hhasse p hpr hpB
            have hchi : |(chiQuad d p : ℝ)| ≤ 1 := by
              rcases jacobiSym.trichotomy d p with h | h | h <;> simp [chiQuad, h]
            have hw_nn : 0 ≤ wSmooth x1 p := wSmooth_nonneg x1 p
            have hw_le : wSmooth x1 p ≤ 1 := wSmooth_le_one (by linarith) hpr.one_le
            calc E.ap p * (chiQuad d p : ℝ) / Real.sqrt (p : ℝ) * wSmooth x1 p
                ≤ |E.ap p * (chiQuad d p : ℝ) / Real.sqrt (p : ℝ) * wSmooth x1 p| := le_abs_self _
              _ = |E.ap p| * |(chiQuad d p : ℝ)| / Real.sqrt (p : ℝ) * wSmooth x1 p := by
                  rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hw_nn]
              _ ≤ 2 * 1 / Real.sqrt (p : ℝ) * 1 := by
                  apply mul_le_mul _ hw_le hw_nn (by positivity)
                  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
                  exact mul_le_mul hap hchi (abs_nonneg _) (by norm_num)
              _ = 2 * (1 / Real.sqrt (p : ℝ)) := by ring
        _ = 2 * ∑ p ∈ Nat.primesLE ⌊x1⌋₊ \ B, (1 : ℝ) / Real.sqrt (p : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ 2 * ∑ p ∈ Nat.primesLE ⌊x1⌋₊, (1 : ℝ) / Real.sqrt (p : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity)
              (by norm_num)
        _ ≤ 2 * ((8 + 16 * C_π) * Real.sqrt x1 / Real.log x1) :=
            mul_le_mul_of_nonneg_left (sum_prime_inv_sqrt_le_chebyshev hCπ_pos hpi hx1_ge4) (by norm_num)
        _ = (8 + 16 * C_π) * (Real.log X / H) := by rw [hsqrt_x1, hlog_x1]; ring
    -- Bound P_sum - P_prime ≤ H + C_m2 ≤ (1 + C_m2) * (log X / H)
    have hPsq_le : P_sum E B x1 d - P_prime E B x1 d ≤ (1 + C_m2) * (Real.log X / H) := by
      have h1 := le_trans (le_abs_self _) (abs_P_sum_sub_P_prime_le E B hhasse (x := x1) (by linarith) d)
      have h2 := (abs_le.mp (hm2 x1 (by linarith))).2
      have hloglog_x1 : Real.log (Real.log x1) ≤ H := by
        apply Real.log_le_log (Real.log_pos (by linarith))
        exact Real.log_le_log (by linarith) hx1_leX
      have hH2_le : H ^ 2 ≤ Real.log X := by
        have hsum := Real.sum_le_exp_of_nonneg hH_pos.le 4
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        nlinarith
      have hH_le_ratio : H ≤ Real.log X / H := by
        rw [le_div_iff₀ hH_pos]; nlinarith
      have h1_le_ratio : 1 ≤ Real.log X / H := by linarith
      calc P_sum E B x1 d - P_prime E B x1 d
          ≤ Real.log (Real.log x1) + C_m2 := by linarith
        _ ≤ H + C_m2 := by linarith
        _ ≤ (1 + C_m2) * (Real.log X / H) := by nlinarith
    have hrh_term : C_E * (Real.log X / Real.log x1) = (C_E / 2) * (Real.log X / H) := by
      rw [hlog_x1]; ring
    dsimp only [C_ceil]
    linarith
  -- Step 2: Markov tail bound for any V ∈ [C₂ * H, C_ceil * log X / H]
  have hmarkov : ∀ V : ℝ, C₂ * H ≤ V → V ≤ C_ceil * (Real.log X / H) →
      progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0
        (fun d => if 0 < Lval d ∧ V ≤ Real.log (Lval d) then (1 : ℝ) else 0) ≤
        2 * Real.exp (-2 * k * V) + C_tr * X ^ (-(1 / 24 : ℝ)) := by
    intro V hV_lo hV_hi
    have hC2_400A : 400 * A ≤ C₂ := le_max_left _ _
    have hC2_Cm2 : 4 * (1 + C_m2) ≤ C₂ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hC2_exp : 32 * Real.exp 1 * (1 + C_m2) / (200 * A) * Real.exp (800 * A * k) + 1 ≤ C₂ :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hV_pos : 0 < V := lt_of_lt_of_le (mul_pos hC2_pos hH_pos) hV_lo
    let x : ℝ := X ^ (A / V)
    have hlogx_eq : Real.log x = A / V * Real.log X := by
      dsimp only [x]; rw [Real.log_rpow hX_pos]
    have hlogx_ge2 : 2 ≤ Real.log x := by
      rw [hlogx_eq]
      have hH_ge_ratio : 2 * C_ceil / A ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH_ge_H0
      have h1 : V ≤ C_ceil * Real.log X / H := by simpa [mul_div_assoc] using hV_hi
      have h2 : 2 * V ≤ A * Real.log X := by
        have hAH : 2 * C_ceil ≤ A * H := by
          have := (div_le_iff₀ hA_pos).mp hH_ge_ratio
          linarith
        have hVH : V * H ≤ C_ceil * Real.log X := (le_div_iff₀ hH_pos).mp h1
        have hstep : (2 * V) * H ≤ (A * Real.log X) * H := by
          calc (2 * V) * H = 2 * (V * H) := by ring
            _ ≤ 2 * (C_ceil * Real.log X) := by linarith
            _ = (2 * C_ceil) * Real.log X := by ring
            _ ≤ (A * H) * Real.log X := mul_le_mul_of_nonneg_right hAH hlogX_pos.le
            _ = (A * Real.log X) * H := by ring
        exact le_of_mul_le_mul_right hstep hH_pos
      rw [div_mul_eq_mul_div, le_div_iff₀ hV_pos]; linarith
    have hx_ge3 : 3 ≤ x := by
      have h1 : Real.exp 2 ≤ x := by
        have hx_pos : 0 < x := Real.rpow_pos_of_pos hX_pos _
        rw [← Real.exp_log hx_pos]
        exact Real.exp_le_exp.mpr hlogx_ge2
      have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      linarith
    have hx_leX : x ≤ X := by
      have hAV : A / V ≤ 1 := by
        rw [div_le_one hV_pos]
        have h400 : 400 * A * 4 ≤ C₂ * H :=
          mul_le_mul hC2_400A hH_ge4 (by norm_num) (by positivity)
        linarith
      calc x = X ^ (A / V) := rfl
        _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hAV
        _ = X := Real.rpow_one X
    let h : ℕ := ⌊V / (200 * A)⌋₊
    have hV_200A : 2 ≤ V / (200 * A) := by
      rw [le_div_iff₀ (by positivity)]
      have h400 : 400 * A * 4 ≤ C₂ * H :=
        mul_le_mul hC2_400A hH_ge4 (by norm_num) (by positivity)
      linarith
    have hh_ge2 : 2 ≤ h := Nat.le_floor (by exact_mod_cast hV_200A)
    have hh_ge1 : 1 ≤ h := by omega
    have hh_le : (h : ℝ) ≤ V / (200 * A) := Nat.floor_le (by positivity)
    have hh_ge_half : V / (400 * A) ≤ (h : ℝ) := by
      have hlt : V / (200 * A) < (h : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1_le : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_ge1
      have hdiv : V / (400 * A) = (V / (200 * A)) / 2 := by ring
      rw [hdiv]; linarith only [hlt, h1_le]
    have hxpow : x ^ (2 * h) ≤ X ^ (1 / 100 : ℝ) := by
      have hx_eq : x ^ (2 * h) = X ^ ((2 * (h : ℝ)) * (A / V)) := by
        dsimp only [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
        congr 1; push_cast; ring
      rw [hx_eq]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      have h1 : 2 * (h : ℝ) * (A / V) ≤ 2 * (V / (200 * A)) * (A / V) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      have h2 : 2 * (V / (200 * A)) * (A / V) = 1 / 100 := by
        field_simp [hV_pos.ne', hA_pos.ne']; norm_num
      linarith only [h1, h2]
    have hpt_markov : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
        (if 0 < Lval d ∧ V ≤ Real.log (Lval d) then (1 : ℝ) else 0) ≤
          (2 / V) ^ (2 * h) * (P_prime E B x d) ^ (2 * h) := by
      intro d hd hΦ
      split_ifs with hcond
      · obtain ⟨hLpos, hlog_ge⟩ := hcond
        obtain ⟨hfund, hdom⟩ := hprog_fund X (by linarith) d hd hΦ
        have hd_abs : (|d| : ℝ) ≤ 3 * X := by
          have hmem := (Finset.mem_filter.mp hd).1
          rw [Finset.mem_Icc] at hmem
          exact le_trans (by exact_mod_cast abs_le.mpr hmem) (Int.floor_le (3 * X))
        have hrh_x := hrh X (by linarith) d hfund hdom hd_abs hLpos x (by linarith) hx_leX
        have hCE_term : C_E * (Real.log X / Real.log x) ≤ V / 4 := by
          rw [hlogx_eq]
          have hsimp : C_E * (Real.log X / (A / V * Real.log X)) = C_E * V / A := by
            field_simp [hlogX_pos.ne', hV_pos.ne', hA_pos.ne']
          rw [hsimp, div_le_iff₀ hA_pos]
          have : (4 * C_E) * V ≤ A * V := mul_le_mul_of_nonneg_right hA_CE hV_pos.le
          linarith
        have hsq_term : P_sum E B x d - P_prime E B x d ≤ V / 4 := by
          have h1 := le_trans (le_abs_self _) (abs_P_sum_sub_P_prime_le E B hhasse (x := x) (by linarith) d)
          have h2 := (abs_le.mp (hm2 x hx_ge3)).2
          have h3 : Real.log (Real.log x) ≤ H := by
            apply Real.log_le_log (Real.log_pos (by linarith))
            exact Real.log_le_log (by linarith) hx_leX
          have h4 : H + C_m2 ≤ (1 + C_m2) * H := by
            have : C_m2 * 1 ≤ C_m2 * H := mul_le_mul_of_nonneg_left (by linarith) hCm2_pos.le
            linarith
          have h5 : 4 * (1 + C_m2) * H ≤ C₂ * H := mul_le_mul_of_nonneg_right hC2_Cm2 hH_pos.le
          linarith
        have hP'_ge : V / 2 ≤ P_prime E B x d := by linarith
        have hratio_ge : 1 ≤ (2 / V) * P_prime E B x d := by
          have : (2 / V) * (V / 2) = 1 := by field_simp [hV_pos.ne']
          have hmul := mul_le_mul_of_nonneg_left hP'_ge (show 0 ≤ 2 / V by positivity)
          linarith
        calc (1 : ℝ) = 1 ^ (2 * h) := (one_pow _).symm
          _ ≤ ((2 / V) * P_prime E B x d) ^ (2 * h) := pow_le_pow_left₀ (by norm_num) hratio_ge _
          _ = (2 / V) ^ (2 * h) * (P_prime E B x d) ^ (2 * h) := mul_pow _ _ _
      · rw [← mul_pow]
        have : ((2 / V) * P_prime E B x d) ^ (2 * h) = (((2 / V) * P_prime E B x d) ^ 2) ^ h :=
          pow_mul _ 2 h
        rw [this]; exact pow_nonneg (sq_nonneg _) _
    let V_sq : ℝ := 4 * (1 + C_m2) * H
    have hVsq_pos : 0 < V_sq := by positivity
    have hVsq_le : ∑ p ∈ Nat.primesLE ⌊x⌋₊ \ B, (4 : ℝ) / (p : ℝ) ≤ V_sq := by
      have h1 : ∑ p ∈ Nat.primesLE ⌊x⌋₊ \ B, (4 : ℝ) / (p : ℝ) ≤
          4 * ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        calc ∑ p ∈ Nat.primesLE ⌊x⌋₊ \ B, (4 : ℝ) / (p : ℝ)
            = ∑ p ∈ Nat.primesLE ⌊x⌋₊ \ B, 4 * ((1 : ℝ) / (p : ℝ)) := by
              apply Finset.sum_congr rfl; intro p _; ring
          _ ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, 4 * ((1 : ℝ) / (p : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity
      have h2 := (abs_le.mp (hm2 x hx_ge3)).2
      have h3 : Real.log (Real.log x) ≤ H := by
        apply Real.log_le_log (Real.log_pos (by linarith))
        exact Real.log_le_log (by linarith) hx_leX
      have h4 : C_m2 * 1 ≤ C_m2 * H := mul_le_mul_of_nonneg_left (by linarith) hCm2_pos.le
      dsimp only [V_sq]; linarith
    have hmom := progAvg_P_prime_even_moment E B hhasse N₀ κ a Φ Lval rs hCtr_pos.le
      (fun X' hX' P hlen => by simpa using htr X' hX' P hlen) (by linarith) hx_ge3
      hVsq_pos hVsq_le hh_ge1 hxpow
    have havg_le :
        progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0
          (fun d => if 0 < Lval d ∧ V ≤ Real.log (Lval d) then (1 : ℝ) else 0) ≤
        (2 / V) ^ (2 * h) * (2 * (2 * Real.exp 1 * (h : ℝ) * V_sq) ^ h +
          C_tr * (4 * Real.sqrt x) ^ (2 * h) * X ^ (-(1 / 11 : ℝ))) := by
      calc progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0
              (fun d => if 0 < Lval d ∧ V ≤ Real.log (Lval d) then (1 : ℝ) else 0)
          ≤ progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0
              (fun d => (2 / V) ^ (2 * h) * (P_prime E B x d) ^ (2 * h)) :=
            progAvg_zero_mono N₀ κ a Φ (mul_pos rs.hc0 hX_pos) Lval hpt_markov
        _ = (2 / V) ^ (2 * h) * progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0
              (fun d => (P_prime E B x d) ^ (2 * h)) :=
            progAvg_zero_const_mul N₀ κ a Φ (rs.c0 * X) X Lval _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hmom (by positivity)
    -- Bound the first term ≤ 2 * exp(-2 k V)
    have hterm1 : (2 / V) ^ (2 * h) * (2 * (2 * Real.exp 1 * (h : ℝ) * V_sq) ^ h) ≤
        2 * Real.exp (-2 * k * V) := by
      have heq : (2 / V) ^ (2 * h) * (2 * (2 * Real.exp 1 * (h : ℝ) * V_sq) ^ h) =
          2 * (8 * Real.exp 1 * (h : ℝ) * V_sq / V ^ 2) ^ h := by
        have hmul : ((2 / V) ^ 2) ^ h * (2 * Real.exp 1 * (h : ℝ) * V_sq) ^ h =
            (8 * Real.exp 1 * (h : ℝ) * V_sq / V ^ 2) ^ h := by
          rw [← mul_pow]; congr 1; ring
        calc (2 / V) ^ (2 * h) * (2 * (2 * Real.exp 1 * (h : ℝ) * V_sq) ^ h)
            = 2 * (((2 / V) ^ 2) ^ h * (2 * Real.exp 1 * (h : ℝ) * V_sq) ^ h) := by
              rw [pow_mul]; ring
          _ = 2 * (8 * Real.exp 1 * (h : ℝ) * V_sq / V ^ 2) ^ h := by rw [hmul]
      rw [heq]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hbase_le : 8 * Real.exp 1 * (h : ℝ) * V_sq / V ^ 2 ≤ Real.exp (-(800 * A * k)) := by
        have h1 : 8 * Real.exp 1 * (h : ℝ) * V_sq / V ^ 2 ≤
            8 * Real.exp 1 * (V / (200 * A)) * (4 * (1 + C_m2) * H) / V ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          dsimp only [V_sq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hh_le (by positivity)) (by positivity)
        have h2 : 8 * Real.exp 1 * (V / (200 * A)) * (4 * (1 + C_m2) * H) / V ^ 2 =
            (32 * Real.exp 1 * (1 + C_m2) / (200 * A)) * (H / V) := by
          field_simp [hV_pos.ne', hA_pos.ne']; ring
        have hHV : H / V ≤ 1 / C₂ := by
          rw [div_le_div_iff₀ hV_pos hC2_pos]; linarith
        have h3 : (32 * Real.exp 1 * (1 + C_m2) / (200 * A)) * (H / V) ≤
            (32 * Real.exp 1 * (1 + C_m2) / (200 * A)) / C₂ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hHV) (by positivity)
        have h4 : (32 * Real.exp 1 * (1 + C_m2) / (200 * A)) / C₂ ≤ Real.exp (-(800 * A * k)) := by
          rw [div_le_iff₀ hC2_pos, Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
          linarith only [hC2_exp]
        linarith
      calc (8 * Real.exp 1 * (h : ℝ) * V_sq / V ^ 2) ^ h
          ≤ (Real.exp (-(800 * A * k))) ^ h := pow_le_pow_left₀ (by positivity) hbase_le h
        _ = Real.exp ((h : ℝ) * (-(800 * A * k))) := (Real.exp_nat_mul _ h).symm
        _ ≤ Real.exp (-2 * k * V) := by
            apply Real.exp_le_exp.mpr
            have h1 : 800 * A * k * (V / (400 * A)) = 2 * k * V := by
              field_simp [hA_pos.ne']; ring
            have h2 : 800 * A * k * (V / (400 * A)) ≤ 800 * A * k * (h : ℝ) :=
              mul_le_mul_of_nonneg_left hh_ge_half (by positivity)
            linarith
    -- Bound the second term ≤ C_tr * X^(-1/24)
    have hterm2 : (2 / V) ^ (2 * h) * (C_tr * (4 * Real.sqrt x) ^ (2 * h) * X ^ (-(1 / 11 : ℝ))) ≤
        C_tr * X ^ (-(1 / 24 : ℝ)) := by
      have h2V_le1 : 2 / V ≤ 1 := by
        rw [div_le_one hV_pos]; nlinarith
      have h2V_pow : (2 / V) ^ (2 * h) ≤ 1 := pow_le_one₀ (by positivity) h2V_le1
      have h4sqx : (4 * Real.sqrt x) ^ (2 * h) = 16 ^ h * x ^ h := by
        rw [mul_pow, pow_mul, show (4 : ℝ) ^ 2 = 16 by norm_num,
          pow_mul, Real.sq_sqrt (by linarith)]
      have hxh_le : x ^ h ≤ X ^ (1 / 200 : ℝ) := by
        have h1 : (x ^ h) ^ 2 = x ^ (2 * h) := by rw [← pow_mul, mul_comm h 2]
        have h2 : (X ^ (1 / 200 : ℝ)) ^ 2 = X ^ (1 / 100 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
        nlinarith [sq_nonneg (x ^ h), sq_nonneg (X ^ (1 / 200 : ℝ)),
          pow_nonneg (by linarith : (0 : ℝ) ≤ x) h, Real.rpow_nonneg hX_pos.le (1 / 200 : ℝ)]
      have h16h_le : (16 : ℝ) ^ h ≤ X ^ (1 / 48 : ℝ) := by
        have h1 : (16 : ℝ) ^ h = Real.exp ((h : ℝ) * Real.log 16) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 16)]; ring_nf
        have h2 : X ^ (1 / 48 : ℝ) = Real.exp ((1 / 48 : ℝ) * Real.log X) := by
          rw [Real.rpow_def_of_pos hX_pos]; ring_nf
        rw [h1, h2]
        apply Real.exp_le_exp.mpr
        have hH_big1 : 48 * C_ceil * (Real.log 16 / (200 * A) + k + 1) ≤ H :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hH_ge_H0))
        have hlog16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
        calc (h : ℝ) * Real.log 16
            ≤ (V / (200 * A)) * Real.log 16 := mul_le_mul_of_nonneg_right hh_le hlog16_pos.le
          _ ≤ (C_ceil * (Real.log X / H) / (200 * A)) * Real.log 16 := by
              apply mul_le_mul_of_nonneg_right _ hlog16_pos.le
              exact div_le_div_of_nonneg_right hV_hi (by positivity)
          _ = (C_ceil * (Real.log 16 / (200 * A)) / H) * Real.log X := by ring
          _ ≤ (1 / 48 : ℝ) * Real.log X := by
              apply mul_le_mul_of_nonneg_right _ hlogX_pos.le
              rw [div_le_iff₀ hH_pos]
              have : C_ceil * (Real.log 16 / (200 * A)) ≤
                  C_ceil * (Real.log 16 / (200 * A) + k + 1) := by nlinarith
              linarith
      have hexp_comb : X ^ (1 / 48 : ℝ) * X ^ (1 / 200 : ℝ) * X ^ (-(1 / 11 : ℝ)) ≤
          X ^ (-(1 / 24 : ℝ)) := by
        rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        norm_num
      calc (2 / V) ^ (2 * h) * (C_tr * (4 * Real.sqrt x) ^ (2 * h) * X ^ (-(1 / 11 : ℝ)))
          ≤ 1 * (C_tr * (16 ^ h * x ^ h) * X ^ (-(1 / 11 : ℝ))) := by
            rw [h4sqx]
            exact mul_le_mul_of_nonneg_right h2V_pow (by positivity)
        _ = C_tr * ((16 : ℝ) ^ h * x ^ h * X ^ (-(1 / 11 : ℝ))) := by ring
        _ ≤ C_tr * (X ^ (1 / 48 : ℝ) * X ^ (1 / 200 : ℝ) * X ^ (-(1 / 11 : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ hCtr_pos.le
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hX_pos.le _)
            exact mul_le_mul h16h_le hxh_le (by positivity) (by positivity)
        _ ≤ C_tr * X ^ (-(1 / 24 : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_comb hCtr_pos.le
    rw [mul_add] at havg_le
    linarith
  -- Step 3: Integer-step summation over m ∈ [M₀, M₁] where M₁ = ⌊C_ceil * (log X / H)⌋₊
  -- Abstract M₀, M₁, C_ceil, C₂, H as opaque variables to prevent whnf unfolding timeouts!
  set M₀ : ℕ := ⌈C₂ * H⌉₊
  set M₁ : ℕ := ⌊C_ceil * (Real.log X / H)⌋₊
  have hM0_ge : C₂ * H ≤ (M₀ : ℝ) := Nat.le_ceil _
  have hM0_lt : (M₀ : ℝ) < C₂ * H + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM1_le : (M₁ : ℝ) ≤ C_ceil * (Real.log X / H) := Nat.floor_le (by positivity)
  have hpt_decomp : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
      (Lval d) ^ k ≤ Real.exp (k * (M₀ : ℝ)) +
        ∑ m ∈ Finset.Icc M₀ M₁,
          Real.exp (k * ((m : ℝ) + 1)) *
            (if 0 < Lval d ∧ (m : ℝ) ≤ Real.log (Lval d) then (1 : ℝ) else 0) := by
    intro d hd hΦ
    have hLnn : 0 ≤ Lval d := hL_nonneg X (by linarith) d hd hΦ
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.Icc M₀ M₁,
        Real.exp (k * ((m : ℝ) + 1)) *
          (if 0 < Lval d ∧ (m : ℝ) ≤ Real.log (Lval d) then (1 : ℝ) else 0) := by
      apply Finset.sum_nonneg; intro m _; split_ifs <;> positivity
    by_cases hsmall : Lval d ≤ Real.exp (M₀ : ℝ)
    · have h1 : (Lval d) ^ k ≤ (Real.exp (M₀ : ℝ)) ^ k :=
        Real.rpow_le_rpow hLnn hsmall hk.le
      rw [← Real.exp_mul, mul_comm (M₀ : ℝ) k] at h1
      linarith
    · push Not at hsmall
      have hLpos : 0 < Lval d := lt_trans (Real.exp_pos _) hsmall
      have hlog_gt : (M₀ : ℝ) < Real.log (Lval d) := by
        have := Real.log_lt_log (Real.exp_pos _) hsmall
        simpa using this
      have hlog_le : Real.log (Lval d) ≤ C_ceil * (Real.log X / H) := hceil d hd hΦ hLpos
      let m0 : ℕ := ⌊Real.log (Lval d)⌋₊
      have hm0_ge : M₀ ≤ m0 := Nat.le_floor (by exact_mod_cast hlog_gt.le)
      have hm0_le : m0 ≤ M₁ := Nat.floor_mono hlog_le
      have hm0_mem : m0 ∈ Finset.Icc M₀ M₁ := Finset.mem_Icc.mpr ⟨hm0_ge, hm0_le⟩
      have hm0_le_log : (m0 : ℝ) ≤ Real.log (Lval d) := Nat.floor_le (by linarith [hM0_ge])
      have hlog_lt : Real.log (Lval d) < (m0 : ℝ) + 1 := Nat.lt_floor_add_one _
      have hLk_le : (Lval d) ^ k ≤ Real.exp (k * ((m0 : ℝ) + 1)) := by
        rw [Real.rpow_def_of_pos hLpos, mul_comm (Real.log (Lval d)) k]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_lt.le hk.le)
      have hterm_le_sum :
          Real.exp (k * ((m0 : ℝ) + 1)) *
            (if 0 < Lval d ∧ (m0 : ℝ) ≤ Real.log (Lval d) then (1 : ℝ) else 0) ≤
          ∑ m ∈ Finset.Icc M₀ M₁,
            Real.exp (k * ((m : ℝ) + 1)) *
              (if 0 < Lval d ∧ (m : ℝ) ≤ Real.log (Lval d) then (1 : ℝ) else 0) :=
        Finset.single_le_sum
          (f := fun m : ℕ => Real.exp (k * ((m : ℝ) + 1)) *
            (if 0 < Lval d ∧ (m : ℝ) ≤ Real.log (Lval d) then (1 : ℝ) else 0))
          (fun m _ => by split_ifs <;> positivity) hm0_mem
      rw [if_pos ⟨hLpos, hm0_le_log⟩, mul_one] at hterm_le_sum
      linarith [Real.exp_pos (k * (M₀ : ℝ))]
  -- Apply progAvg_zero_mono to hpt_decomp
  have h1_avg : progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun _ => (1 : ℝ)) ≤ 1 + C_tr := by
    have hX2 : 2 ≤ X := by linarith only [hX_ge16]
    have hX1 : 1 ≤ X := by linarith only [hX_ge16]
    have htr1 := htr X hX2 (charPolyOne rs.hB_prime)
      (by rw [charPolyOne_length]; exact_mod_cast Real.one_le_rpow hX1 (by norm_num))
    simp only [↓reduceIte, charPolyOne_eval, charPolyOne_coeffNorm, mul_one] at htr1
    have hind1 : (charPolyOne rs.hB_prime).indepMean E 0 = 1 := by
      simp [CharPoly.indepMean, charPolyOne, indepMonomialExp]
    rw [hind1] at htr1
    have hpow_le1 : X ^ (-(1 / 11 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
    have hle := (abs_le.mp htr1).2
    have hmul : C_tr * X ^ (-(1 / 11 : ℝ)) ≤ C_tr :=
      mul_le_of_le_one_right hCtr_pos.le hpow_le1
    linarith only [hle, hmul]
  have hmain :
      progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => (Lval d) ^ k) ≤
        Real.exp (k * (M₀ : ℝ)) * (1 + C_tr) +
        ∑ m ∈ Finset.Icc M₀ M₁, Real.exp (k * ((m : ℝ) + 1)) *
          (2 * Real.exp (-2 * k * (m : ℝ)) + C_tr * X ^ (-(1 / 24 : ℝ))) := by
    calc progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => (Lval d) ^ k)
        ≤ progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d =>
            Real.exp (k * (M₀ : ℝ)) * 1 +
            ∑ m ∈ Finset.Icc M₀ M₁,
              Real.exp (k * ((m : ℝ) + 1)) *
                (if 0 < Lval d ∧ (m : ℝ) ≤ Real.log (Lval d) then (1 : ℝ) else 0)) := by
          apply progAvg_zero_mono N₀ κ a Φ (mul_pos rs.hc0 hX_pos) Lval
          intro d hd hΦ; rw [mul_one]; exact hpt_decomp d hd hΦ
      _ = Real.exp (k * (M₀ : ℝ)) * progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun _ => (1 : ℝ)) +
          ∑ m ∈ Finset.Icc M₀ M₁, Real.exp (k * ((m : ℝ) + 1)) *
            progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0
              (fun d => if 0 < Lval d ∧ (m : ℝ) ≤ Real.log (Lval d) then (1 : ℝ) else 0) := by
          have h1 := progAvg_zero_add N₀ κ a Φ (rs.c0 * X) X Lval
            (fun _ => Real.exp (k * (M₀ : ℝ)) * 1)
            (fun d => ∑ m ∈ Finset.Icc M₀ M₁,
              Real.exp (k * ((m : ℝ) + 1)) *
                (if 0 < Lval d ∧ (m : ℝ) ≤ Real.log (Lval d) then (1 : ℝ) else 0))
          have h2 := progAvg_zero_const_mul N₀ κ a Φ (rs.c0 * X) X Lval
            (Real.exp (k * (M₀ : ℝ))) (fun _ => (1 : ℝ))
          have h3 := progAvg_zero_sum (Finset.Icc M₀ M₁) N₀ κ a Φ (rs.c0 * X) X Lval
            (fun m d => Real.exp (k * ((m : ℝ) + 1)) *
              (if 0 < Lval d ∧ (m : ℝ) ≤ Real.log (Lval d) then (1 : ℝ) else 0))
          rw [h1, h2, h3]
          congr 1; apply Finset.sum_congr rfl; intro m _
          exact progAvg_zero_const_mul N₀ κ a Φ (rs.c0 * X) X Lval
            (Real.exp (k * ((m : ℝ) + 1)))
            (fun d => if 0 < Lval d ∧ (m : ℝ) ≤ Real.log (Lval d) then (1 : ℝ) else 0)
      _ ≤ Real.exp (k * (M₀ : ℝ)) * (1 + C_tr) +
          ∑ m ∈ Finset.Icc M₀ M₁, Real.exp (k * ((m : ℝ) + 1)) *
            (2 * Real.exp (-2 * k * (m : ℝ)) + C_tr * X ^ (-(1 / 24 : ℝ))) := by
          refine add_le_add (mul_le_mul_of_nonneg_left h1_avg (Real.exp_pos _).le) ?_
          apply Finset.sum_le_sum; intro m hm
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have hm_lo : C₂ * H ≤ (m : ℝ) := le_trans hM0_ge (by exact_mod_cast (Finset.mem_Icc.mp hm).1)
          have hm_hi : (m : ℝ) ≤ C_ceil * (Real.log X / H) :=
            le_trans (by exact_mod_cast (Finset.mem_Icc.mp hm).2) hM1_le
          exact hmarkov (m : ℝ) hm_lo hm_hi
  -- Bound the two tail sums cleanly
  have hsum_split :
      ∑ m ∈ Finset.Icc M₀ M₁, Real.exp (k * ((m : ℝ) + 1)) *
          (2 * Real.exp (-2 * k * (m : ℝ)) + C_tr * X ^ (-(1 / 24 : ℝ))) =
        (∑ m ∈ Finset.Icc M₀ M₁, 2 * Real.exp k * (Real.exp (-k)) ^ m) +
        (∑ m ∈ Finset.Icc M₀ M₁, Real.exp (k * ((m : ℝ) + 1)) * (C_tr * X ^ (-(1 / 24 : ℝ)))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m _
    rw [mul_add]
    congr 1
    rw [← Real.exp_nat_mul]
    have h1 : Real.exp (k * ((m : ℝ) + 1)) * (2 * Real.exp (-2 * k * (m : ℝ))) =
        2 * Real.exp (k * ((m : ℝ) + 1) + -2 * k * (m : ℝ)) := by
      rw [← mul_assoc, mul_comm _ 2, mul_assoc, ← Real.exp_add]
    have h2 : 2 * Real.exp k * Real.exp ((m : ℝ) * -k) = 2 * Real.exp (k + (m : ℝ) * -k) := by
      rw [mul_assoc, ← Real.exp_add]
    rw [h1, h2]; congr 2; ring
  have hsum1_le : ∑ m ∈ Finset.Icc M₀ M₁, 2 * Real.exp k * (Real.exp (-k)) ^ m ≤
      2 * Real.exp k / (1 - Real.exp (-k)) := by
    rw [← Finset.mul_sum]
    have hsub : Finset.Icc M₀ M₁ ⊆ Finset.range (M₁ + 1) := by
      intro m hm; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hm).2; omega)
    have hgeom_le : ∑ m ∈ Finset.Icc M₀ M₁, (Real.exp (-k)) ^ m ≤ 1 / (1 - Real.exp (-k)) := by
      calc ∑ m ∈ Finset.Icc M₀ M₁, (Real.exp (-k)) ^ m
          ≤ ∑ m ∈ Finset.range (M₁ + 1), (Real.exp (-k)) ^ m :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = ((Real.exp (-k)) ^ (M₁ + 1) - 1) / (Real.exp (-k) - 1) :=
            geom_sum_eq (ne_of_lt (Real.exp_lt_one_iff.mpr (by linarith : -k < 0))) (M₁ + 1)
        _ = (1 - (Real.exp (-k)) ^ (M₁ + 1)) / (1 - Real.exp (-k)) := by
            rw [← neg_div_neg_eq]; ring_nf
        _ ≤ 1 / (1 - Real.exp (-k)) :=
            div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-k)).le (M₁ + 1)]) h1mek_pos.le
    calc 2 * Real.exp k * ∑ m ∈ Finset.Icc M₀ M₁, (Real.exp (-k)) ^ m
        ≤ 2 * Real.exp k * (1 / (1 - Real.exp (-k))) :=
          mul_le_mul_of_nonneg_left hgeom_le (by positivity)
      _ = 2 * Real.exp k / (1 - Real.exp (-k)) := by ring
  have hsum2_le : ∑ m ∈ Finset.Icc M₀ M₁, Real.exp (k * ((m : ℝ) + 1)) * (C_tr * X ^ (-(1 / 24 : ℝ))) ≤
      C_tr * Real.exp (2 * k) := by
    have hcard_le : ((Finset.Icc M₀ M₁).card : ℝ) ≤ (M₁ : ℝ) + 1 := by
      have h1 : (Finset.Icc M₀ M₁).card ≤ M₁ + 1 := by
        have hsub : Finset.Icc M₀ M₁ ⊆ Finset.range (M₁ + 1) := fun m hm =>
          Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hm).2; omega)
        exact le_trans (Finset.card_le_card hsub) (by simp)
      exact_mod_cast h1
    -- Clean direct proof of ((M₁ : ℝ) + 1) * exp(k * (M₁ + 1)) * X^(-1/24) ≤ exp(2k):
    have hM1_exp1 : (M₁ : ℝ) + 1 ≤ X ^ (1 / 48 : ℝ) := by
      have hH_big2 : 48 * C_ceil * (Real.log 16 / (200 * A) + k + 1) ≤ H :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hH_ge_H0))
      have hM1_le_48 : (M₁ : ℝ) ≤ (1 / 48 : ℝ) * Real.log X := by
        have h48C : 48 * C_ceil ≤ H := by
          have hpos1 : 0 ≤ Real.log 16 / (200 * A) + k := by
            have : 0 < Real.log 16 := Real.log_pos (by norm_num); positivity
          have hmul : 48 * C_ceil * 1 ≤ 48 * C_ceil * (Real.log 16 / (200 * A) + k + 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [hpos1]) (by positivity)
          linarith only [hmul, hH_big2]
        calc (M₁ : ℝ) ≤ C_ceil * (Real.log X / H) := hM1_le
          _ = (C_ceil / H) * Real.log X := by ring
          _ ≤ (1 / 48 : ℝ) * Real.log X := by
              apply mul_le_mul_of_nonneg_right _ hlogX_pos.le
              rw [div_le_iff₀ hH_pos]; linarith only [h48C]
      calc (M₁ : ℝ) + 1 ≤ Real.exp (M₁ : ℝ) := Real.add_one_le_exp _
        _ ≤ Real.exp ((1 / 48 : ℝ) * Real.log X) := Real.exp_le_exp.mpr hM1_le_48
        _ = X ^ (1 / 48 : ℝ) := by rw [Real.rpow_def_of_pos hX_pos]; ring_nf
    have hM1_exp2 : Real.exp (k * (M₁ : ℝ)) ≤ X ^ (1 / 48 : ℝ) := by
      have hH_big2 : 48 * C_ceil * (Real.log 16 / (200 * A) + k + 1) ≤ H :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hH_ge_H0))
      have h48Ck : 48 * C_ceil * k ≤ H := by
        have hpos1 : 0 ≤ Real.log 16 / (200 * A) := by
          have : 0 < Real.log 16 := Real.log_pos (by norm_num); positivity
        have hmul : 48 * C_ceil * k ≤ 48 * C_ceil * (Real.log 16 / (200 * A) + k + 1) :=
          mul_le_mul_of_nonneg_left (by linarith only [hpos1]) (by positivity)
        linarith only [hmul, hH_big2]
      have hkm_le : k * (M₁ : ℝ) ≤ (1 / 48 : ℝ) * Real.log X := by
        calc k * (M₁ : ℝ) ≤ k * (C_ceil * (Real.log X / H)) := mul_le_mul_of_nonneg_left hM1_le hk.le
          _ = (C_ceil * k / H) * Real.log X := by ring
          _ ≤ (1 / 48 : ℝ) * Real.log X := by
              apply mul_le_mul_of_nonneg_right _ hlogX_pos.le
              rw [div_le_iff₀ hH_pos]; linarith only [h48Ck]
      calc Real.exp (k * (M₁ : ℝ)) ≤ Real.exp ((1 / 48 : ℝ) * Real.log X) := Real.exp_le_exp.mpr hkm_le
        _ = X ^ (1 / 48 : ℝ) := by rw [Real.rpow_def_of_pos hX_pos]; ring_nf
    have hprod_rpow : X ^ (1 / 48 : ℝ) * X ^ (1 / 48 : ℝ) * X ^ (-(1 / 24 : ℝ)) = 1 := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
      norm_num
    calc ∑ m ∈ Finset.Icc M₀ M₁, Real.exp (k * ((m : ℝ) + 1)) * (C_tr * X ^ (-(1 / 24 : ℝ)))
        ≤ ∑ _m ∈ Finset.Icc M₀ M₁, Real.exp (k * ((M₁ : ℝ) + 1)) * (C_tr * X ^ (-(1 / 24 : ℝ))) := by
          apply Finset.sum_le_sum; intro m hm
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply Real.exp_le_exp.mpr
          have hm1 : (m : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
          exact mul_le_mul_of_nonneg_left (by linarith only [hm1]) hk.le
      _ = ((Finset.Icc M₀ M₁).card : ℝ) * (Real.exp (k * ((M₁ : ℝ) + 1)) * (C_tr * X ^ (-(1 / 24 : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((M₁ : ℝ) + 1) * (Real.exp (k * (M₁ : ℝ)) * Real.exp k * (C_tr * X ^ (-(1 / 24 : ℝ)))) := by
          have hexp_s : Real.exp (k * ((M₁ : ℝ) + 1)) = Real.exp (k * (M₁ : ℝ)) * Real.exp k := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_s]
          exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = C_tr * Real.exp k * (((M₁ : ℝ) + 1) * Real.exp (k * (M₁ : ℝ)) * X ^ (-(1 / 24 : ℝ))) := by ring
      _ ≤ C_tr * Real.exp k * (X ^ (1 / 48 : ℝ) * X ^ (1 / 48 : ℝ) * X ^ (-(1 / 24 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hX_pos.le _)
          exact mul_le_mul hM1_exp1 hM1_exp2 (Real.exp_pos _).le (by positivity)
      _ = C_tr * Real.exp k := by rw [hprod_rpow, mul_one]
      _ ≤ C_tr * Real.exp (2 * k) := by
          apply mul_le_mul_of_nonneg_left _ hCtr_pos.le
          exact Real.exp_le_exp.mpr (by linarith only [hk])
  -- Final assembly: ≤ K_tail * exp(k * C₂ * H) ≤ exp(C_out * H)
  have hM0_exp : Real.exp (k * (M₀ : ℝ)) ≤ Real.exp k * Real.exp (k * C₂ * H) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hM0_lt.le hk.le
    linarith only [hmul]
  have h1_le_expM : 1 ≤ Real.exp (k * C₂ * H) := Real.one_le_exp (by positivity)
  have htotal :
      progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => (Lval d) ^ k) ≤
        K_tail * Real.exp (k * C₂ * H) := by
    rw [hsum_split] at hmain
    have hA1 : Real.exp (k * (M₀ : ℝ)) * (1 + C_tr) ≤
        ((1 + C_tr) * Real.exp k) * Real.exp (k * C₂ * H) := by
      calc Real.exp (k * (M₀ : ℝ)) * (1 + C_tr)
          ≤ (Real.exp k * Real.exp (k * C₂ * H)) * (1 + C_tr) :=
            mul_le_mul_of_nonneg_right hM0_exp (by linarith only [hCtr_pos])
        _ = ((1 + C_tr) * Real.exp k) * Real.exp (k * C₂ * H) := by ring
    have hA2 : 2 * Real.exp k / (1 - Real.exp (-k)) + C_tr * Real.exp (2 * k) ≤
        (2 * Real.exp k / (1 - Real.exp (-k)) + C_tr * Real.exp (2 * k)) * Real.exp (k * C₂ * H) := by
      have hnn : 0 ≤ 2 * Real.exp k / (1 - Real.exp (-k)) + C_tr * Real.exp (2 * k) := by positivity
      calc 2 * Real.exp k / (1 - Real.exp (-k)) + C_tr * Real.exp (2 * k)
          = (2 * Real.exp k / (1 - Real.exp (-k)) + C_tr * Real.exp (2 * k)) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1_le_expM hnn
    have hsum_comb :
        ((1 + C_tr) * Real.exp k) * Real.exp (k * C₂ * H) +
        (2 * Real.exp k / (1 - Real.exp (-k)) + C_tr * Real.exp (2 * k)) * Real.exp (k * C₂ * H) =
        K_tail * Real.exp (k * C₂ * H) := by dsimp only [K_tail]; ring
    linarith only [hmain, hsum1_le, hsum2_le, hA1, hA2, hsum_comb]
  calc progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => (Lval d) ^ k)
      ≤ K_tail * Real.exp (k * C₂ * H) := htotal
    _ ≤ (1 + K_tail) * Real.exp (k * C₂ * H) := by
        apply mul_le_mul_of_nonneg_right (by linarith only) (Real.exp_pos _).le
    _ = Real.exp (Real.log (1 + K_tail) + k * C₂ * H) := by
        rw [Real.exp_add, Real.exp_log (by linarith only [hKtail_pos])]
    _ ≤ Real.exp (C_out * H) := by
        apply Real.exp_le_exp.mpr
        have hlog_nn : 0 ≤ Real.log (1 + K_tail) := Real.log_nonneg (by linarith only [hKtail_pos])
        have h1 : Real.log (1 + K_tail) * 1 ≤ Real.log (1 + K_tail) * H :=
          mul_le_mul_of_nonneg_left (by linarith only [hH_ge4]) hlog_nn
        have hCout_eq : C_out * H = k * C₂ * H + Real.log (1 + K_tail) * H + H := by
          dsimp only [C_out]; ring
        linarith only [h1, hCout_eq, hH_pos]

end ShaTwistTails.Proofs