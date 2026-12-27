-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Modified from the version 1 formalization. Earlier material retains its Apache-2.0 grant.
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.Kummer
public import ShaTwistTails.Proofs.LocalFactors
public import ShaTwistTails.Proofs.Period
public import ShaTwistTails.Proofs.Torsion
public import ShaTwistTails.Proofs.SymSquare
public import ShaTwistTails.Proofs.PrimeCount
public import ShaTwistTails.Proofs.PsiCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Section 2: Arithmetic reduction, prime sums, and twist decomposition

Proves:
- `eq_ar_log_Sd`: `|log S_d - (log L_d - D(d))| ≤ C_E` on rank-zero fundamental discriminants;
- `eq_ar_prime_sum_ap` and `eq_ar_prime_sum_cp`: `∑_{p ≤ y, p ∉ B} a_p² / p = log log y + O_E(1)` and
  `∑_{p ≤ y, p ∉ B, c_p = c} 1 / p = δ_c log log y + O_E(1)` (by discrete Abel summation from
  effective Chebotarev `[LO77]`);
- `isFundamentalDiscr_of_coprimeProg` and existence of admissible progressions (`a = 1, κ = ε(E)`);
- `fundamentalDiscr_decompose`: every fundamental discriminant splits as `d = d₀ * d'` with
  `d₀ ∈ badDiscFactors B` and `d'` a fundamental discriminant coprime to `B` with `d' ≡ 1 mod 4`;
- `twist_cp_eq` and `twist_galoisDensity_eq`: invariance of `c_p` (for `p ∉ B`) and `δ_c` under
  twisting by `d₀ ∈ badDiscFactors B`.
-/

@[expose] public section

open scoped BigOperators Classical
open Polynomial

namespace ShaTwistTails.Proofs

/-! ## 1. Equation (ar:log-Sd): `log S_d = log L_d - D(d) + O_E(1)` -/

/-- Elementary proof that for any prime `p ∉ B` (hence `p ∤ 6 (4 A³ + 27 B²)`),
the reduced depressed cubic `x³ + A x + B` over `𝔽_p` is separable and therefore has
`0, 1`, or `3` roots, giving `E.cp p ∈ {1, 2, 4}`. -/
lemma cp_values_of_not_mem_B (E : ShortEllipticCurve) {N : ℕ} (hN : 0 < N) {B : Finset ℕ}
    (hB_bad : ∀ p : ℕ, p.Prime → p ∣ 6 * N * (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs → p ∈ B)
    {p : ℕ} (hp : p.Prime) (hpB : p ∉ B) :
    E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4 := by
  haveI : Fact p.Prime := ⟨hp⟩
  unfold ShortEllipticCurve.cp
  -- Let S be the Finset of roots of f(x) = x³ + A x + B in ZMod p
  let f : Polynomial (ZMod p) := X ^ 3 + C (E.A : ZMod p) * X + C (E.B : ZMod p)
  have hf_deg : f.natDegree = 3 := by
    have hlt : (C (E.A : ZMod p) * X + C (E.B : ZMod p)).natDegree < (X ^ 3 : Polynomial (ZMod p)).natDegree := by
      rw [natDegree_X_pow]
      calc _ ≤ max (C (E.A : ZMod p) * X).natDegree (C (E.B : ZMod p)).natDegree := natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max (by calc _ ≤ (C (E.A : ZMod p)).natDegree + X.natDegree := natDegree_mul_le
            _ = 1 := by simp) (by simp)
        _ < 3 := by norm_num
    dsimp only [f]; rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hf_ne0 : f ≠ 0 := by intro h; rw [h] at hf_deg; simp at hf_deg
  -- Discriminant 4 A³ + 27 B² ≢ 0 mod p (since p ∉ B and p ∤ 6 N (4A³ + 27B²))
  have hD_ne0 : (4 * (E.A : ZMod p) ^ 3 + 27 * (E.B : ZMod p) ^ 2 : ZMod p) ≠ 0 := by
    intro h0
    have hcast : ((4 * E.A ^ 3 + 27 * E.B ^ 2 : ℤ) : ZMod p) = 0 := by push_cast; exact h0
    have hdvd_int : (p : ℤ) ∣ 4 * E.A ^ 3 + 27 * E.B ^ 2 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
    have hdvd_nat : p ∣ (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs := Int.natCast_dvd.mp hdvd_int
    exact hpB (hB_bad p hp (dvd_mul_of_dvd_right hdvd_nat _))
  -- Exact Bézout identity over ZMod p proves f is separable (no double root in ZMod p!)
  have hf_sep : f.Separable := by
    have hderiv : Polynomial.derivative f = C (3 : ZMod p) * X ^ 2 + C (E.A : ZMod p) := by
      dsimp only [f]; simp [derivative_pow, map_ofNat]
    rw [Polynomial.Separable]
    refine ⟨C (4 * (E.A : ZMod p) ^ 3 + 27 * (E.B : ZMod p) ^ 2)⁻¹ *
        (C (-18 * (E.A : ZMod p)) * X + C (27 * (E.B : ZMod p))),
      C (4 * (E.A : ZMod p) ^ 3 + 27 * (E.B : ZMod p) ^ 2)⁻¹ *
        (C (6 * (E.A : ZMod p)) * X ^ 2 + C (-9 * (E.B : ZMod p)) * X + C (4 * (E.A : ZMod p) ^ 2)), ?_⟩
    rw [hderiv]; dsimp only [f]
    have hbez :
        (C (-18 * (E.A : ZMod p)) * X + C (27 * (E.B : ZMod p))) *
          (X ^ 3 + C (E.A : ZMod p) * X + C (E.B : ZMod p)) +
        (C (6 * (E.A : ZMod p)) * X ^ 2 + C (-9 * (E.B : ZMod p)) * X + C (4 * (E.A : ZMod p) ^ 2)) *
          (C (3 : ZMod p) * X ^ 2 + C (E.A : ZMod p)) =
        C (4 * (E.A : ZMod p) ^ 3 + 27 * (E.B : ZMod p) ^ 2) := by
      simp only [map_add, map_mul, map_pow, map_neg, map_ofNat]; ring
    calc _ = C (4 * (E.A : ZMod p) ^ 3 + 27 * (E.B : ZMod p) ^ 2)⁻¹ *
              ((C (-18 * (E.A : ZMod p)) * X + C (27 * (E.B : ZMod p))) *
                (X ^ 3 + C (E.A : ZMod p) * X + C (E.B : ZMod p)) +
              (C (6 * (E.A : ZMod p)) * X ^ 2 + C (-9 * (E.B : ZMod p)) * X + C (4 * (E.A : ZMod p) ^ 2)) *
                (C (3 : ZMod p) * X ^ 2 + C (E.A : ZMod p))) := by ring
      _ = C (4 * (E.A : ZMod p) ^ 3 + 27 * (E.B : ZMod p) ^ 2)⁻¹ *
            C (4 * (E.A : ZMod p) ^ 3 + 27 * (E.B : ZMod p) ^ 2) := by rw [hbez]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hD_ne0, map_one]
  -- Count roots = f.roots.toFinset.card = f.roots.card ≤ 3, and cannot be 2!
  have hcard_eq : Nat.card { x : ZMod p // x ^ 3 + (E.A : ZMod p) * x + (E.B : ZMod p) = 0 } =
      f.roots.card := by
    have hnodup : f.roots.Nodup := Polynomial.nodup_roots hf_sep
    rw [Nat.card_eq_fintype_card, ← Multiset.toFinset_card_of_nodup hnodup]
    rw [Fintype.card_subtype]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset,
      Polynomial.mem_roots hf_ne0, Polynomial.IsRoot, f, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  rw [hcard_eq]
  have hle3 : f.roots.card ≤ 3 := hf_deg ▸ Polynomial.card_roots' f
  have hne2 : f.roots.card ≠ 2 := by
    intro h2
    -- If f has two distinct roots r₁, r₂, then r₃ = -(r₁ + r₂) is also a root,
    -- and separability forces r₃ ∉ {r₁, r₂}, contradicting card = 2!
    obtain ⟨r₁, r₂, hroots⟩ := Multiset.card_eq_two.mp h2
    have hr1 : f.eval r₁ = 0 := (Polynomial.mem_roots hf_ne0).mp (by rw [hroots]; simp)
    have hr2 : f.eval r₂ = 0 := (Polynomial.mem_roots hf_ne0).mp (by rw [hroots]; simp)
    have hnodup : f.roots.Nodup := Polynomial.nodup_roots hf_sep
    have hr1_ne_r2 : r₁ ≠ r₂ := by
      simp [hroots] at hnodup
      exact hnodup
    -- Express f(r₁) = 0 and f(r₂) = 0 to see r₃ = -(r₁ + r₂) is a root
    have hev1 : r₁ ^ 3 + (E.A : ZMod p) * r₁ + (E.B : ZMod p) = 0 := by
      simpa [f] using hr1
    have hev2 : r₂ ^ 3 + (E.A : ZMod p) * r₂ + (E.B : ZMod p) = 0 := by
      simpa [f] using hr2
    have hsub : (r₁ - r₂) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 + (E.A : ZMod p)) = 0 := by
      linear_combination hev1 - hev2
    have hAeq : (E.A : ZMod p) = -(r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) := by
      rcases mul_eq_zero.mp hsub with h0 | h0
      · exact absurd (sub_eq_zero.mp h0) hr1_ne_r2
      · linear_combination h0
    have hBeq : (E.B : ZMod p) = r₁ * r₂ * (r₁ + r₂) := by
      linear_combination hev1 - r₁ * hAeq
    let r₃ : ZMod p := -(r₁ + r₂)
    have hr3 : f.eval r₃ = 0 := by
      simp only [f, eval_add, eval_mul, eval_pow, eval_X, eval_C, r₃]
      rw [hAeq, hBeq]; ring
    have hr3_mem : r₃ ∈ f.roots := (Polynomial.mem_roots hf_ne0).mpr hr3
    have hr3_or : r₃ = r₁ ∨ r₃ = r₂ := by rw [hroots] at hr3_mem; simpa using hr3_mem
    -- If r₃ = r₁ or r₃ = r₂, then derivative f at r₁ (or r₂) vanishes, contradicting separability!
    have hderiv_ne : ∀ r : ZMod p, f.eval r = 0 → (Polynomial.derivative f).eval r ≠ 0 := by
      intro r hr hd0
      have hroot1 : X - C r ∣ f := Polynomial.dvd_iff_isRoot.mpr hr
      have hroot2 : X - C r ∣ Polynomial.derivative f := Polynomial.dvd_iff_isRoot.mpr hd0
      have hunit : IsUnit (X - C r) := by
        rcases hf_sep with ⟨u, v, huv⟩
        exact isUnit_of_dvd_one (huv ▸ dvd_add (dvd_mul_of_dvd_right hroot1 u) (dvd_mul_of_dvd_right hroot2 v))
      have hdeg0 : (X - C r).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
      have hdeg1 : (X - C r).natDegree = 1 := Polynomial.natDegree_X_sub_C r
      omega
    have hderiv_val : ∀ r : ZMod p, (Polynomial.derivative f).eval r = 3 * r ^ 2 + (E.A : ZMod p) := by
      intro r; dsimp only [f]; simp [derivative_pow]
    rcases hr3_or with h31 | h32
    · apply hderiv_ne r₁ hr1
      rw [hderiv_val r₁, hAeq]
      have : r₂ = -2 * r₁ := by linear_combination -h31
      rw [this]; ring
    · apply hderiv_ne r₂ hr2
      rw [hderiv_val r₂, hAeq]
      have : r₁ = -2 * r₂ := by linear_combination -h32
      rw [this]; ring
  omega

/-- For any `d₀ ≠ 0` coprime to prime `p`, the local Tamagawa factor `c_p` is invariant
under twisting `E` by `d₀`. -/
lemma twist_cp_eq (E : ShortEllipticCurve) {d₀ : ℤ} (hd₀ : d₀ ≠ 0)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ d₀.natAbs) :
    (E.twistCurve d₀ hd₀).cp p = E.cp p := by
  haveI : Fact p.Prime := ⟨hp⟩
  unfold ShortEllipticCurve.cp ShortEllipticCurve.twistCurve
  congr 1
  have hd_ne : (d₀ : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    exact hndvd (Int.natCast_dvd.mp h0)
  let e : { x : ZMod p // x ^ 3 + (E.A : ZMod p) * x + (E.B : ZMod p) = 0 } ≃
      { x : ZMod p // x ^ 3 + ((d₀ ^ 2 * E.A : ℤ) : ZMod p) * x + ((d₀ ^ 3 * E.B : ℤ) : ZMod p) = 0 } :=
    { toFun := fun ⟨x, hx⟩ => ⟨(d₀ : ZMod p) * x, by
        push_cast
        have hfac : ((d₀ : ZMod p) * x) ^ 3 + (d₀ : ZMod p) ^ 2 * (E.A : ZMod p) * ((d₀ : ZMod p) * x) +
            (d₀ : ZMod p) ^ 3 * (E.B : ZMod p) =
            (d₀ : ZMod p) ^ 3 * (x ^ 3 + (E.A : ZMod p) * x + (E.B : ZMod p)) := by ring
        rw [hfac, hx, mul_zero]⟩
      invFun := fun ⟨y, hy⟩ => ⟨(d₀ : ZMod p)⁻¹ * y, by
        push_cast at hy
        have hfac : ((d₀ : ZMod p)⁻¹ * y) ^ 3 + (E.A : ZMod p) * ((d₀ : ZMod p)⁻¹ * y) + (E.B : ZMod p) =
            ((d₀ : ZMod p)⁻¹) ^ 3 *
              (y ^ 3 + (d₀ : ZMod p) ^ 2 * (E.A : ZMod p) * y + (d₀ : ZMod p) ^ 3 * (E.B : ZMod p)) := by
          field_simp [hd_ne]
        rw [hfac, hy, mul_zero]⟩
      left_inv := fun ⟨x, _⟩ => by ext; simp [inv_mul_cancel_left₀ hd_ne]
      right_inv := fun ⟨y, _⟩ => by ext; simp [mul_inv_cancel_left₀ hd_ne] }
  exact (Nat.card_congr e).symm

/-- Real-period scaling `√|d| · Ω(E_d) ≍_E 1` (Section 2.1), proved from the minimal-model
scaling `u_min(d)^12 ∣ 16 d^6 (4 A³ + 27 B²)` and `v_2(d) ≤ 3`, `v_p(d) ≤ 1` for odd `p`. -/
lemma period_scaling_of_loc (E : ShortEllipticCurve) (bsd : RankZeroBSDInput E)
    (loc : LocalTwistArithmeticInput E bsd) :
    ∃ c_Ω C_Ω : ℝ, 0 < c_Ω ∧ c_Ω ≤ C_Ω ∧
      ∀ d : ℤ, Int.IsFundamentalDiscr d →
        c_Ω ≤ Real.sqrt (|d| : ℝ) * bsd.realPeriod d ∧
        Real.sqrt (|d| : ℝ) * bsd.realPeriod d ≤ C_Ω := by
  let Δ₀ : ℕ := (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs
  have hΔ₀_ne : Δ₀ ≠ 0 := Int.natAbs_ne_zero.mpr E.hΔ
  have h2Δ_ne : 2 * Δ₀ ≠ 0 := mul_ne_zero (by norm_num) hΔ₀_ne
  have h2Δ_ge1 : 1 ≤ 2 * Δ₀ := Nat.one_le_iff_ne_zero.mpr h2Δ_ne
  let c_Ω : ℝ := min (E.naivePeriod 1) (E.naivePeriod (-1))
  let C_Ω : ℝ := ((2 * Δ₀ : ℕ) : ℝ) * max (E.naivePeriod 1) (E.naivePeriod (-1))
  have hc_pos : 0 < c_Ω := lt_min loc.raw_period_eq.signPeriods_pos.1 loc.raw_period_eq.signPeriods_pos.2
  have hmax_ge : c_Ω ≤ max (E.naivePeriod 1) (E.naivePeriod (-1)) :=
    le_trans (min_le_left _ _) (le_max_left _ _)
  have hcC : c_Ω ≤ C_Ω := by
    dsimp only [C_Ω]
    have h1 : (1 : ℝ) ≤ ((2 * Δ₀ : ℕ) : ℝ) := by exact_mod_cast h2Δ_ge1
    calc c_Ω ≤ max (E.naivePeriod 1) (E.naivePeriod (-1)) := hmax_ge
      _ ≤ ((2 * Δ₀ : ℕ) : ℝ) * max (E.naivePeriod 1) (E.naivePeriod (-1)) :=
          le_mul_of_one_le_left (le_trans hc_pos.le hmax_ge) h1
  refine ⟨c_Ω, C_Ω, hc_pos, hcC, ?_⟩
  intro d hd
  have hd_ne : d ≠ 0 := hd.ne_zero
  have hdn_ne : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd_ne
  have hd_pos : (0 : ℝ) < (|d| : ℝ) := by exact_mod_cast abs_pos.mpr hd_ne
  have hsqrt_ne : Real.sqrt (|d| : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  let u : ℕ := loc.u_min d
  have hu1 : 1 ≤ u := loc.hu_min_pos d hd
  have hu_ne : u ≠ 0 := by omega
  -- Show u ∣ 2 * Δ₀ by comparing prime factorizations using v_2(d) ≤ 3 and v_p(d) ≤ 1 (p odd)
  have hu_dvd_disc : u ^ 12 ∣ 16 * d.natAbs ^ 6 * Δ₀ := by
    have h := loc.u_min_dvd_disc d hd
    have heq : (16 * d ^ 6 * (4 * E.A ^ 3 + 27 * E.B ^ 2)).natAbs =
        16 * d.natAbs ^ 6 * Δ₀ := by
      simp only [Int.natAbs_mul, Int.natAbs_pow, Δ₀]; norm_num
    rwa [heq] at h
  have hRHS_ne : 16 * d.natAbs ^ 6 * Δ₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 hdn_ne)) hΔ₀_ne
  have hu_dvd : u ∣ 2 * Δ₀ := by
    rw [← Nat.factorization_le_iff_dvd hu_ne h2Δ_ne]
    intro p
    by_cases hp : p.Prime
    · have hle_fac := (Nat.factorization_le_iff_dvd (pow_ne_zero 12 hu_ne) hRHS_ne).mpr hu_dvd_disc p
      rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Nat.factorization_mul (mul_ne_zero (by norm_num) (pow_ne_zero 6 hdn_ne)) hΔ₀_ne,
        Nat.factorization_mul (by norm_num) (pow_ne_zero 6 hdn_ne),
        Nat.factorization_pow, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add, Pi.add_apply,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hle_fac
      rw [Nat.factorization_mul (by norm_num) hΔ₀_ne, Finsupp.coe_add, Pi.add_apply]
      rw [Int.isFundamentalDiscr_def] at hd
      by_cases hp2 : p = 2
      · subst hp2
        have h16 : (16 : ℕ).factorization 2 = 4 := by
          rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.Prime.factorization_pow Nat.prime_two,
            Finsupp.single_eq_same]
        have h2f : (2 : ℕ).factorization 2 = 1 := Nat.prime_two.factorization_self
        have hd2 : d.natAbs.factorization 2 ≤ 3 := by
          by_contra hgt
          have h4 : 4 ≤ d.natAbs.factorization 2 := by omega
          have hdvd16 : 2 ^ 4 ∣ d.natAbs :=
            (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hdn_ne).mpr h4
          have hdvd16z : (16 : ℤ) ∣ d := by
            have := Int.natCast_dvd.mpr hdvd16
            norm_num at this; exact this
          obtain ⟨k, hk⟩ := hdvd16z
          exact (hd.2.1 (4 * k) (by linarith)).1 (dvd_mul_right 4 k)
        rw [h16] at hle_fac; rw [h2f]; omega
      · have h16 : (16 : ℕ).factorization p = 0 := by
          rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.Prime.factorization_pow Nat.prime_two,
            Finsupp.single_eq_of_ne hp2]
        have hdp : d.natAbs.factorization p ≤ 1 := by
          by_contra hgt
          have h2le : 2 ≤ d.natAbs.factorization p := by omega
          have hdvd2 : p ^ 2 ∣ d.natAbs :=
            (Nat.Prime.pow_dvd_iff_le_factorization hp hdn_ne).mpr h2le
          have hdvd2z : (p : ℤ) ^ 2 ∣ d := by
            have := Int.natCast_dvd.mpr hdvd2
            simpa [Nat.cast_pow] using this
          exact hd.2.2 p hp (hp.odd_of_ne_two hp2) hdvd2z
        rw [h16] at hle_fac; omega
    · rw [Nat.factorization_eq_zero_of_not_prime u hp]; exact Nat.zero_le _
  have hu_le : (u : ℝ) ≤ ((2 * Δ₀ : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h2Δ_ne) hu_dvd
  have hprod_eq : Real.sqrt (|d| : ℝ) * bsd.realPeriod d =
      (u : ℝ) * (if 0 < d then (E.naivePeriod 1) else (E.naivePeriod (-1))) := by
    rw [loc.raw_period_eq.period_eq d hd, mul_comm, div_mul_cancel₀ _ hsqrt_ne]
  rw [hprod_eq]
  have hω_lo : c_Ω ≤ (if 0 < d then (E.naivePeriod 1) else (E.naivePeriod (-1))) := by
    split_ifs <;> [exact min_le_left _ _; exact min_le_right _ _]
  have hω_hi : (if 0 < d then (E.naivePeriod 1) else (E.naivePeriod (-1))) ≤ max (E.naivePeriod 1) (E.naivePeriod (-1)) := by
    split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hu1_r : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
  constructor
  · calc c_Ω ≤ (if 0 < d then (E.naivePeriod 1) else (E.naivePeriod (-1))) := hω_lo
      _ ≤ (u : ℝ) * (if 0 < d then (E.naivePeriod 1) else (E.naivePeriod (-1))) :=
          le_mul_of_one_le_left (le_trans hc_pos.le hω_lo) hu1_r
  · exact mul_le_mul hu_le hω_hi (le_trans hc_pos.le hω_lo) (by positivity)

/-- Tamagawa product factorization `∏ c_p(E_d) ≍_E ∏_{p ∣ d, p ∉ B} E.cp p` (Section 2.1),
proved from `[LocalData]` Thm 4.1 Case 3 & Table 4 by scaling the auxiliary cubic by the unit
`d / p ∈ (ℤ / p ℤ)ˣ` at good primes `p ∉ B` and finiteness of `ZMod (64 ∏_{p ∈ B} p²)`. -/
lemma tamagawa_factorization_of_loc (E : ShortEllipticCurve) (bsd : RankZeroBSDInput E)
    (loc : LocalTwistArithmeticInput E bsd) :
    ∃ c_B C_B : ℝ, 0 < c_B ∧ c_B ≤ C_B ∧
      ∀ d : ℤ, Int.IsFundamentalDiscr d →
        c_B * (∏ p ∈ d.natAbs.primeFactors \ loc.B, (E.cp p : ℝ)) ≤ (bsd.tamagawaProd d : ℝ) ∧
        (bsd.tamagawaProd d : ℝ) ≤ C_B * (∏ p ∈ d.natAbs.primeFactors \ loc.B, (E.cp p : ℝ)) := by
  let M : ℕ := 64 * ∏ p ∈ loc.B, p ^ 2
  have hM_pos : 0 < M :=
    mul_pos (by norm_num) (Finset.prod_pos fun p hp => pow_pos (loc.B_prime p hp).pos 2)
  haveI : NeZero M := ⟨hM_pos.ne'⟩
  obtain ⟨c_bad, hc_bad_pos, htam⟩ := loc.local_factors.tamagawa_local
  let C_nat : ℕ := Finset.univ.sup c_bad
  have hC_ge1 : 1 ≤ C_nat := le_trans (hc_bad_pos 0) (Finset.le_sup (f := c_bad) (Finset.mem_univ 0))
  have h2B : 2 ∈ loc.B :=
    loc.B_contains_bad 2 Nat.prime_two
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) loc.N) _)
  refine ⟨1, (C_nat : ℝ), by norm_num, by exact_mod_cast hC_ge1, ?_⟩
  intro d hd
  have hgood_eq :
      (∏ p ∈ d.natAbs.primeFactors \ loc.B,
        (1 + Nat.card { x : ZMod p //
          x ^ 3 + (((d / (p : ℤ)) ^ 2 * E.A : ℤ) : ZMod p) * x +
            (((d / (p : ℤ)) ^ 3 * E.B : ℤ) : ZMod p) = 0 })) =
      ∏ p ∈ d.natAbs.primeFactors \ loc.B, E.cp p := by
    apply Finset.prod_congr rfl
    intro p hp
    have hp_mem := (Finset.mem_sdiff.mp hp).1
    have hpB : p ∉ loc.B := (Finset.mem_sdiff.mp hp).2
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
    have hp_dvd : p ∣ d.natAbs := (Nat.mem_primeFactors.mp hp_mem).2.1
    have hp_ne2 : p ≠ 2 := fun h => hpB (h ▸ h2B)
    have hpd_z : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hp_dvd
    let q : ℤ := d / (p : ℤ)
    have hmul_q : (p : ℤ) * q = d := Int.mul_ediv_cancel' hpd_z
    have hq_ne : q ≠ 0 := by
      intro hq0; rw [hq0, mul_zero] at hmul_q; exact hd.ne_zero hmul_q.symm
    have hq_ndvd : ¬ p ∣ q.natAbs := by
      intro hqp
      have hqp_z : (p : ℤ) ∣ q := Int.natCast_dvd.mpr hqp
      have hp2_d : (p : ℤ) ^ 2 ∣ d := by
        rw [sq, ← hmul_q]; exact mul_dvd_mul_left (p : ℤ) hqp_z
      rw [Int.isFundamentalDiscr_def] at hd
      exact hd.2.2 p hp_prime (hp_prime.odd_of_ne_two hp_ne2) hp2_d
    exact twist_cp_eq E hq_ne hp_prime hq_ndvd
  have htam_d := htam d hd
  rw [hgood_eq] at htam_d
  have hcast : (bsd.tamagawaProd d : ℝ) =
      (c_bad (d : ZMod M) : ℝ) * ∏ p ∈ d.natAbs.primeFactors \ loc.B, (E.cp p : ℝ) := by
    rw [htam_d, Nat.cast_mul, Nat.cast_prod]
  have hprod_nn : 0 ≤ ∏ p ∈ d.natAbs.primeFactors \ loc.B, (E.cp p : ℝ) :=
    Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hlo : (1 : ℝ) ≤ (c_bad (d : ZMod M) : ℝ) := by
    exact_mod_cast hc_bad_pos (d : ZMod M)
  have hhi : (c_bad (d : ZMod M) : ℝ) ≤ (C_nat : ℝ) := by
    exact_mod_cast Finset.le_sup (f := c_bad) (Finset.mem_univ (d : ZMod M))
  rw [hcast]
  exact ⟨mul_le_mul_of_nonneg_right hlo hprod_nn, mul_le_mul_of_nonneg_right hhi hprod_nn⟩

theorem eq_ar_log_Sd (E : ShortEllipticCurve) (bsd : RankZeroBSDInput E)
    (loc : LocalTwistArithmeticInput E bsd) :
    ∃ C_E : ℝ, 0 ≤ C_E ∧ ∀ d : ℤ, Int.IsFundamentalDiscr d →
      Module.rank ℤ (E.quadTwist d).toAffine.Point = 0 →
      |Real.log (normShaOrder E d) -
        (Real.log (bsd.LCont d 1).re - D_sum E loc.B d)| ≤ C_E := by
  obtain ⟨C_tors, hCtors1, htors⟩ := loc.torsion_bound
  obtain ⟨c_Ω, C_Ω, hcΩ, hcΩC, hper⟩ := period_scaling_of_loc E bsd loc
  obtain ⟨c_B, C_B, hcB, hcBC, htam⟩ := tamagawa_factorization_of_loc E bsd loc
  let C_E : ℝ := 2 * Real.log C_tors + |Real.log c_Ω| + |Real.log C_Ω| +
      |Real.log c_B| + |Real.log C_B|
  have hCE_nn : 0 ≤ C_E := by
    have : 0 ≤ Real.log C_tors := Real.log_nonneg hCtors1
    have := abs_nonneg (Real.log c_Ω)
    have := abs_nonneg (Real.log C_Ω)
    have := abs_nonneg (Real.log c_B)
    have := abs_nonneg (Real.log C_B)
    linarith
  refine ⟨C_E, hCE_nn, ?_⟩
  intro d hd hrank
  have hL_ne : (bsd.LCont d 1).re ≠ 0 := (bsd.rank_zero_iff d hd).mp hrank
  have hL_pos : 0 < (bsd.LCont d 1).re :=
    lt_of_le_of_ne (bsd.L_one_nonneg d hd) hL_ne.symm
  obtain ⟨ht1, ht2⟩ := htors d hd
  obtain ⟨hp1, hp2⟩ := hper d hd
  obtain ⟨hb1, hb2⟩ := htam d hd
  have ht_pos : (0 : ℝ) < (Nat.card (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hper_pos : 0 < Real.sqrt (|d| : ℝ) * bsd.realPeriod d := lt_of_lt_of_le hcΩ hp1
  have htam_pos : (0 : ℝ) < (bsd.tamagawaProd d : ℝ) :=
    Nat.cast_pos.mpr (bsd.tamagawaProd_pos d hd)
  have hprod_pos : 0 < ∏ p ∈ d.natAbs.primeFactors \ loc.B, (E.cp p : ℝ) := by
    apply Finset.prod_pos
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).1
    have hpB : p ∉ loc.B := (Finset.mem_sdiff.mp hp).2
    rcases cp_values_of_not_mem_B E loc.hN loc.B_contains_bad hp_prime hpB with h | h | h <;> rw [h] <;> norm_num
  have hD_eq : Real.log (∏ p ∈ d.natAbs.primeFactors \ loc.B, (E.cp p : ℝ)) =
      D_sum E loc.B d := by
    unfold D_sum
    rw [Real.log_prod]
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).1
    have hpB : p ∉ loc.B := (Finset.mem_sdiff.mp hp).2
    rcases cp_values_of_not_mem_B E loc.hN loc.B_contains_bad hp_prime hpB with h | h | h <;> rw [h] <;> norm_num
  have hbsd := bsd.exact_bsd_rank_zero d hd hrank
  have hlog_Sd :
      Real.log (normShaOrder E d) =
        Real.log (bsd.LCont d 1).re +
        2 * Real.log (Nat.card (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) : ℝ) -
        Real.log (Real.sqrt (|d| : ℝ) * bsd.realPeriod d) -
        Real.log (bsd.tamagawaProd d : ℝ) := by
    rw [hbsd, Real.log_div (mul_pos hL_pos (sq_pos_of_pos ht_pos)).ne'
      (mul_pos hper_pos htam_pos).ne',
      Real.log_mul hL_pos.ne' (sq_pos_of_pos ht_pos).ne',
      Real.log_pow, Real.log_mul hper_pos.ne' htam_pos.ne']
    push_cast
    ring
  have hlog_t1 : 0 ≤ Real.log (Nat.card (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast ht1)
  have hlog_t2 : Real.log (Nat.card (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) : ℝ) ≤
      Real.log C_tors := Real.log_le_log ht_pos ht2
  have hlog_p1 : Real.log c_Ω ≤ Real.log (Real.sqrt (|d| : ℝ) * bsd.realPeriod d) :=
    Real.log_le_log hcΩ hp1
  have hlog_p2 : Real.log (Real.sqrt (|d| : ℝ) * bsd.realPeriod d) ≤ Real.log C_Ω :=
    Real.log_le_log hper_pos hp2
  have hlog_b1 : Real.log c_B + D_sum E loc.B d ≤ Real.log (bsd.tamagawaProd d : ℝ) := by
    rw [← hD_eq, ← Real.log_mul hcB.ne' hprod_pos.ne']
    exact Real.log_le_log (mul_pos hcB hprod_pos) hb1
  have hlog_b2 : Real.log (bsd.tamagawaProd d : ℝ) ≤ Real.log C_B + D_sum E loc.B d := by
    have hCB_pos : 0 < C_B := lt_of_lt_of_le hcB hcBC
    rw [← hD_eq, ← Real.log_mul hCB_pos.ne' hprod_pos.ne']
    exact Real.log_le_log htam_pos hb2
  have hdiff : Real.log (normShaOrder E d) - (Real.log (bsd.LCont d 1).re - D_sum E loc.B d) =
      2 * Real.log (Nat.card (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) : ℝ) -
      Real.log (Real.sqrt (|d| : ℝ) * bsd.realPeriod d) -
      (Real.log (bsd.tamagawaProd d : ℝ) - D_sum E loc.B d) := by
    linarith [hlog_Sd]
  rw [hdiff, abs_le]
  have hcΩ_abs := abs_le.mp (le_refl |Real.log c_Ω|)
  have hCΩ_abs := abs_le.mp (le_refl |Real.log C_Ω|)
  have hcB_abs := abs_le.mp (le_refl |Real.log c_B|)
  have hCB_abs := abs_le.mp (le_refl |Real.log C_B|)
  have hCt_nn : 0 ≤ Real.log C_tors := Real.log_nonneg hCtors1
  constructor <;> dsimp only [C_E] <;> linarith

/-! ## 2. Equation (ar:prime-sums) -/

/-- Elementary weighted-AM-GM / exponential bound used in Abel summation:
for `a, b, ε > 0`, `ε * a * (a^{-(1+ε)} - b^{-(1+ε)}) ≤ (1 + ε) * (a^{-ε} - b^{-ε})`. -/
private lemma abel_rpow_step {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) :
    ε * a * (a ^ (-(1 + ε)) - b ^ (-(1 + ε))) ≤ (1 + ε) * (a ^ (-ε) - b ^ (-ε)) := by
  let r : ℝ := a / b
  have hr : 0 < r := div_pos ha hb
  let t : ℝ := -Real.log r
  have h1 : 1 + ε * t ≤ r ^ (-ε) := by
    rw [Real.rpow_def_of_pos hr]
    have heq : Real.log r * (-ε) = ε * t := by dsimp only [t]; ring
    rw [heq]; linarith [Real.add_one_le_exp (ε * t)]
  have h2 : 1 - t ≤ r := by
    have hr_exp : r = Real.exp (-t) := by dsimp only [t]; rw [neg_neg, Real.exp_log hr]
    rw [hr_exp]; linarith [Real.add_one_le_exp (-t)]
  have h3 : 1 + ε ≤ r ^ (-ε) + ε * r := by nlinarith
  have h4 : (1 + ε) * r ^ ε ≤ 1 + ε * r ^ (1 + ε) := by
    have hmul := mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hr ε).le
    have hl : r ^ (-ε) * r ^ ε = 1 := by
      rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
    have hr1 : r * r ^ ε = r ^ (1 + ε) := by
      rw [Real.rpow_add hr, Real.rpow_one]
    have hexp : (r ^ (-ε) + ε * r) * r ^ ε = 1 + ε * r ^ (1 + ε) := by
      rw [add_mul, mul_assoc, hl, hr1]
    linarith
  have h5 : ε * (1 - r ^ (1 + ε)) ≤ (1 + ε) * (1 - r ^ ε) := by linarith
  have hmul_a := mul_le_mul_of_nonneg_left h5 (Real.rpow_pos_of_pos ha (-ε)).le
  have ha_id1 : a ^ (-ε) = a * a ^ (-(1 + ε)) := by
    rw [show -(1 + ε) = -1 + (-ε) by ring, Real.rpow_add ha, Real.rpow_neg_one, ← mul_assoc,
      mul_inv_cancel₀ ha.ne', one_mul]
  have ha_id2 : a ^ (-ε) * r ^ ε = b ^ (-ε) := by
    dsimp only [r]
    rw [Real.div_rpow ha.le hb.le, mul_div_assoc', ← Real.rpow_add ha, neg_add_cancel,
      Real.rpow_zero, Real.rpow_neg hb.le, one_div]
  have ha_id3 : a ^ (-ε) * r ^ (1 + ε) = a * b ^ (-(1 + ε)) := by
    dsimp only [r]
    rw [Real.div_rpow ha.le hb.le, mul_div_assoc', ← Real.rpow_add ha,
      show -ε + (1 + ε) = 1 by ring, Real.rpow_one, Real.rpow_neg hb.le, div_eq_mul_inv]
  have hLHS : a ^ (-ε) * (ε * (1 - r ^ (1 + ε))) =
      ε * a * (a ^ (-(1 + ε)) - b ^ (-(1 + ε))) := by
    calc a ^ (-ε) * (ε * (1 - r ^ (1 + ε)))
        = ε * (a ^ (-ε) - a ^ (-ε) * r ^ (1 + ε)) := by ring
      _ = ε * (a * a ^ (-(1 + ε)) - a * b ^ (-(1 + ε))) := by rw [← ha_id1, ha_id3]
      _ = ε * a * (a ^ (-(1 + ε)) - b ^ (-(1 + ε))) := by ring
  have hRHS : a ^ (-ε) * ((1 + ε) * (1 - r ^ ε)) = (1 + ε) * (a ^ (-ε) - b ^ (-ε)) := by
    calc a ^ (-ε) * ((1 + ε) * (1 - r ^ ε))
        = (1 + ε) * (a ^ (-ε) - a ^ (-ε) * r ^ ε) := by ring
      _ = (1 + ε) * (a ^ (-ε) - b ^ (-ε)) := by rw [ha_id2]
  linarith

/-- First prime sum: `∑_{p ≤ y, p ∉ B} a_p² / p = log log y + O_E(1)`,
derived from the smoothed symmetric-square Euler-product log bound `sym2_euler_log` at
`1 + 1 / log y` via Mertens' first estimate (on `p ≤ y`), discrete Abel summation with
Chebyshev's bound `π(t) ≪ t / log t` (on `y < p ≤ M`), and Mertens' second estimate. -/
theorem eq_ar_prime_sum_ap (E : ShortEllipticCurve) (B : Finset ℕ)
    (primes : PrimeSumCitedInput E B) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 3 ≤ y →
      |(∑ p ∈ Nat.primesLE ⌊y⌋₊ \ B, (E.ap p) ^ 2 / (p : ℝ)) - Real.log (Real.log y)| ≤ C := by
  obtain ⟨C_π, hCπ, hpi⟩ := primes.chebyshev_pi
  obtain ⟨C_m1, hCm1, hm1⟩ := primes.mertens_first
  obtain ⟨C_m2, hCm2, hm2⟩ := primes.mertens_second
  obtain ⟨C_sym, hCsym, hsym⟩ := primes.sym2_product.sym2_euler_log primes.hasse_bound
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let CB : ℝ := ∑ p ∈ B, (1 : ℝ) / (p : ℝ)
  have hCB_nn : 0 ≤ CB := Finset.sum_nonneg fun _ _ => by positivity
  let C_tail : ℝ := 3 * (C_π / Real.log 3 + C_π * (1 + 1 / Real.log 3))
  refine ⟨C_sym + 3 * C_m1 + C_tail + C_m2 + CB, by positivity, ?_⟩
  intro y hy
  let N : ℕ := ⌊y⌋₊
  have hN3 : 3 ≤ N := Nat.le_floor (by exact_mod_cast hy)
  have hlogy : Real.log 3 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le hlog3 hlogy
  let ε : ℝ := 1 / Real.log y
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / Real.log 3 := one_div_le_one_div_of_le hlog3 hlogy
  obtain ⟨M₀, hM₀⟩ := hsym y hy
  let M : ℕ := max M₀ N
  have hNM : N ≤ M := le_max_right M₀ N
  have hM0_le : M₀ ≤ M := le_max_left M₀ N
  have hsym_M := hM₀ M hM0_le
  -- Bound |(E.ap p)² - 1| ≤ 3 for every prime p ∉ B via Hasse bound
  have hap3 : ∀ p : ℕ, p.Prime → p ∉ B → |(E.ap p) ^ 2 - 1| ≤ 3 := by
    intro p hp hpB
    have h1 := primes.hasse_bound p hp hpB
    have hsq : (E.ap p) ^ 2 ≤ 4 := by
      rw [← sq_abs (E.ap p)]
      exact le_trans (pow_le_pow_left₀ (abs_nonneg _) h1 2) (by norm_num)
    rw [abs_le]; constructor <;> linarith [sq_nonneg (E.ap p)]
  -- Split Nat.primesLE M \ B into P_lo (p ≤ N) and P_hi (N < p ≤ M)
  let P_lo := Nat.primesLE N \ B
  let P_hi := (Nat.primesLE M \ Nat.primesLE N) \ B
  have hdisj : Disjoint P_lo P_hi := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp2).1).2 (Finset.mem_sdiff.mp hp1).1
  have hunion : P_lo ∪ P_hi = Nat.primesLE M \ B := by
    ext p
    simp only [P_lo, P_hi, Finset.mem_union, Finset.mem_sdiff, Nat.primesLE, Nat.mem_primesBelow]
    constructor
    · rintro (⟨⟨hlt, hp⟩, hpB⟩ | ⟨⟨⟨hlt, hp⟩, _⟩, hpB⟩)
      · exact ⟨⟨by omega, hp⟩, hpB⟩
      · exact ⟨⟨hlt, hp⟩, hpB⟩
    · rintro ⟨⟨hlt, hp⟩, hpB⟩
      by_cases hle : p < N + 1
      · exact Or.inl ⟨⟨hle, hp⟩, hpB⟩
      · exact Or.inr ⟨⟨⟨hlt, hp⟩, fun h => hle h.1⟩, hpB⟩
  -- Step 1: Bound the smoothing removal on p ∈ P_lo using Mertens' first estimate
  have hlo_err :
      |∑ p ∈ P_lo, (((E.ap p) ^ 2 - 1) / (p : ℝ) -
        ((E.ap p) ^ 2 - 1) / (p : ℝ) ^ (1 + ε))| ≤ 3 * C_m1 := by
    calc |∑ p ∈ P_lo, (((E.ap p) ^ 2 - 1) / (p : ℝ) -
            ((E.ap p) ^ 2 - 1) / (p : ℝ) ^ (1 + ε))|
        ≤ ∑ p ∈ P_lo, |((E.ap p) ^ 2 - 1) / (p : ℝ) -
            ((E.ap p) ^ 2 - 1) / (p : ℝ) ^ (1 + ε)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ P_lo, (3 / Real.log y) * (Real.log (p : ℝ) / (p : ℝ)) := by
          apply Finset.sum_le_sum; intro p hp
          have hpr := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2
          have hpB := (Finset.mem_sdiff.mp hp).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
          have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
          have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
          have hfact : ((E.ap p) ^ 2 - 1) / (p : ℝ) - ((E.ap p) ^ 2 - 1) / (p : ℝ) ^ (1 + ε) =
              ((E.ap p) ^ 2 - 1) * ((1 - (p : ℝ) ^ (-ε)) / (p : ℝ)) := by
            rw [Real.rpow_add hp_pos, Real.rpow_one, Real.rpow_neg hp_pos.le]
            field_simp [hp_pos.ne', (Real.rpow_pos_of_pos hp_pos ε).ne']
          have h1m_nn : 0 ≤ 1 - (p : ℝ) ^ (-ε) := by
            have : (p : ℝ) ^ (-ε) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos hp_gt1.le (by linarith)
            linarith
          have h1m_le : 1 - (p : ℝ) ^ (-ε) ≤ ε * Real.log (p : ℝ) := by
            rw [Real.rpow_def_of_pos hp_pos]
            have hadd := Real.add_one_le_exp (-(ε * Real.log (p : ℝ)))
            have heq : Real.log (p : ℝ) * (-ε) = -(ε * Real.log (p : ℝ)) := by ring
            rw [heq]; linarith
          rw [hfact, abs_mul, abs_div, abs_of_nonneg h1m_nn, abs_of_pos hp_pos]
          calc |(E.ap p) ^ 2 - 1| * ((1 - (p : ℝ) ^ (-ε)) / (p : ℝ))
              ≤ 3 * ((ε * Real.log (p : ℝ)) / (p : ℝ)) :=
                mul_le_mul (hap3 p hpr hpB) (div_le_div_of_nonneg_right h1m_le hp_pos.le)
                  (div_nonneg h1m_nn hp_pos.le) (by norm_num)
            _ = (3 / Real.log y) * (Real.log (p : ℝ) / (p : ℝ)) := by dsimp only [ε]; ring
      _ = (3 / Real.log y) * ∑ p ∈ P_lo, Real.log (p : ℝ) / (p : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (3 / Real.log y) * ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p hp _ =>
            div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_le))
              (Nat.cast_nonneg p)
      _ ≤ (3 / Real.log y) * (C_m1 * Real.log y) :=
          mul_le_mul_of_nonneg_left (hm1 y (by linarith)) (by positivity)
      _ = 3 * C_m1 := by field_simp [hlogy_pos.ne']
  -- Step 2: Bound the tail p ∈ P_hi by discrete Abel summation from Chebyshev's bound
  have hhi_err :
      |∑ p ∈ P_hi, ((E.ap p) ^ 2 - 1) / (p : ℝ) ^ (1 + ε)| ≤ C_tail := by
    have htri : |∑ p ∈ P_hi, ((E.ap p) ^ 2 - 1) / (p : ℝ) ^ (1 + ε)| ≤
        3 * ∑ p ∈ Nat.primesLE M \ Nat.primesLE N, (p : ℝ) ^ (-(1 + ε)) := by
      calc |∑ p ∈ P_hi, ((E.ap p) ^ 2 - 1) / (p : ℝ) ^ (1 + ε)|
          ≤ ∑ p ∈ P_hi, |((E.ap p) ^ 2 - 1) / (p : ℝ) ^ (1 + ε)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ P_hi, 3 * (p : ℝ) ^ (-(1 + ε)) := by
            apply Finset.sum_le_sum; intro p hp
            have hpr := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1).2
            have hpB := (Finset.mem_sdiff.mp hp).2
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
            rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hp_pos _), div_eq_mul_inv,
              ← Real.rpow_neg hp_pos.le]
            exact mul_le_mul_of_nonneg_right (hap3 p hpr hpB) (Real.rpow_nonneg hp_pos.le _)
        _ = 3 * ∑ p ∈ P_hi, (p : ℝ) ^ (-(1 + ε)) := by rw [← Finset.mul_sum]
        _ ≤ 3 * ∑ p ∈ Nat.primesLE M \ Nat.primesLE N, (p : ℝ) ^ (-(1 + ε)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
                fun p _ _ => Real.rpow_nonneg (Nat.cast_nonneg p) _) (by norm_num)
    suffices htail_sum :
        ∑ p ∈ Nat.primesLE M \ Nat.primesLE N, (p : ℝ) ^ (-(1 + ε)) ≤
          C_π / Real.log 3 + C_π * (1 + 1 / Real.log 3) by
      dsimp only [C_tail]; linarith
    by_cases hMN : M ≤ N
    · have hemp : Nat.primesLE M \ Nat.primesLE N = ∅ := by
        ext p; simp only [Finset.mem_sdiff, Nat.primesLE, Nat.mem_primesBelow, Finset.notMem_empty,
          iff_false, not_and]
        rintro ⟨hlt, hp⟩ h; exact h (by omega) hp
      rw [hemp, Finset.sum_empty]; positivity
    · have hNM1 : N + 1 ≤ M := by omega
      let π : ℕ → ℝ := fun m => ((Nat.primesLE m).card : ℝ)
      let f : ℕ → ℝ := fun m => (m : ℝ) ^ (-(1 + ε))
      have hπ_diff : ∀ m : ℕ, 1 ≤ m → π m - π (m - 1) = if m.Prime then (1 : ℝ) else 0 := by
        intro m hm
        dsimp only [π]
        have hset : Nat.primesLE m =
            if m.Prime then insert m (Nat.primesLE (m - 1)) else Nat.primesLE (m - 1) := by
          split_ifs with hmp
          · ext p; simp only [Finset.mem_insert, Nat.primesLE, Nat.mem_primesBelow]
            constructor
            · rintro ⟨hlt, hp⟩; by_cases hpm : p = m
              · exact Or.inl hpm
              · exact Or.inr ⟨by omega, hp⟩
            · rintro (rfl | ⟨hlt, hp⟩)
              · exact ⟨Nat.lt_succ_self p, hmp⟩
              · exact ⟨by omega, hp⟩
          · ext p; simp only [Nat.primesLE, Nat.mem_primesBelow]
            constructor
            · rintro ⟨hlt, hp⟩
              have hne : p ≠ m := fun h => hmp (h ▸ hp)
              exact ⟨by omega, hp⟩
            · rintro ⟨hlt, hp⟩; exact ⟨by omega, hp⟩
        rw [hset]
        split_ifs with hmp
        · have hnot : m ∉ Nat.primesLE (m - 1) := by
            simp only [Nat.primesLE, Nat.mem_primesBelow]; rintro ⟨hlt, _⟩; omega
          rw [Finset.card_insert_of_notMem hnot]; push_cast; ring
        · ring
      have hsum_eq : ∑ p ∈ Nat.primesLE M \ Nat.primesLE N, f p =
          ∑ m ∈ Finset.Icc (N + 1) M, (π m - π (m - 1)) * f m := by
        have hset : Nat.primesLE M \ Nat.primesLE N = (Finset.Icc (N + 1) M).filter Nat.Prime := by
          ext p; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc,
            Nat.primesLE, Nat.mem_primesBelow]
          constructor
          · rintro ⟨⟨hlt, hp⟩, hnot⟩
            have hge : N + 1 ≤ p := by by_contra hlt'; exact hnot ⟨by omega, hp⟩
            exact ⟨⟨hge, Nat.lt_succ_iff.mp hlt⟩, hp⟩
          · rintro ⟨⟨hlo, hhi⟩, hp⟩
            exact ⟨⟨Nat.lt_succ_of_le hhi, hp⟩, fun h => by omega⟩
        rw [hset, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro m hm
        have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
        rw [hπ_diff m hm1]; split_ifs <;> simp
      have hSBP_all : ∀ M' : ℕ, N + 1 ≤ M' →
          ∑ m ∈ Finset.Icc (N + 1) M', (π m - π (m - 1)) * f m =
            π M' * f M' - π N * f (N + 1) +
              ∑ m ∈ Finset.Icc (N + 1) (M' - 1), π m * (f m - f (m + 1)) := by
        intro M' hM'
        induction M', hM' using Nat.le_induction with
        | base =>
            have hsub : N + 1 - 1 = N := by omega
            rw [Finset.Icc_self, Finset.sum_singleton, hsub, Finset.Icc_eq_empty (by omega),
              Finset.sum_empty]
            ring
        | succ k hk ih =>
            rw [Finset.sum_Icc_succ_top (by omega : N + 1 ≤ k + 1), ih]
            have hksub : k + 1 - 1 = k := by omega
            rw [hksub]
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_rhs =>
              rw [hk_eq, Finset.sum_Icc_succ_top (by omega : N + 1 ≤ (k - 1) + 1), ← hk_eq]
            ring
      have hSBP := hSBP_all M hNM1
      have hdrop : 0 ≤ π N * f (N + 1) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hbd_M : π M * f M ≤ C_π / Real.log 3 := by
        have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 3 ≤ M)
        have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
        have hlogM : Real.log 3 ≤ Real.log (M : ℝ) := Real.log_le_log (by norm_num) hM3
        have hπM : π M ≤ C_π * (M : ℝ) / Real.log (M : ℝ) := by
          simpa [π, Nat.floor_natCast] using hpi (M : ℝ) (by linarith)
        have hfM : f M ≤ (M : ℝ)⁻¹ := by
          dsimp only [f]
          rw [show -(1 + ε) = -1 + (-ε) by ring, Real.rpow_add hM_pos, Real.rpow_neg_one]
          have h1 : (M : ℝ) ^ (-ε) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
          exact mul_le_of_le_one_right (inv_nonneg.mpr hM_pos.le) h1
        calc π M * f M ≤ (C_π * (M : ℝ) / Real.log (M : ℝ)) * (M : ℝ)⁻¹ :=
              mul_le_mul hπM hfM (Real.rpow_nonneg hM_pos.le _) (by positivity)
          _ = C_π / Real.log (M : ℝ) := by field_simp [hM_pos.ne']
          _ ≤ C_π / Real.log 3 := div_le_div_of_nonneg_left hCπ.le hlog3 hlogM
      have hmid_le :
          ∑ m ∈ Finset.Icc (N + 1) (M - 1), π m * (f m - f (m + 1)) ≤
            C_π * (1 + 1 / Real.log 3) := by
        calc ∑ m ∈ Finset.Icc (N + 1) (M - 1), π m * (f m - f (m + 1))
            ≤ ∑ m ∈ Finset.Icc (N + 1) (M - 1),
                C_π * (1 + ε) * ((m : ℝ) ^ (-ε) - ((m + 1 : ℕ) : ℝ) ^ (-ε)) := by
              apply Finset.sum_le_sum; intro m hm
              have hm_lo : N + 1 ≤ m := (Finset.mem_Icc.mp hm).1
              have hy_lt_m : y < (m : ℝ) :=
                lt_of_lt_of_le (Nat.lt_floor_add_one y) (by exact_mod_cast hm_lo)
              have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
              have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
              have hlog_ge : Real.log y ≤ Real.log (m : ℝ) := Real.log_le_log (by linarith) hy_lt_m.le
              have hπm : π m ≤ C_π * ε * (m : ℝ) := by
                have h1 : π m ≤ C_π * (m : ℝ) / Real.log (m : ℝ) := by
                  simpa [π, Nat.floor_natCast] using hpi (m : ℝ) (by linarith)
                have h2 : C_π * (m : ℝ) / Real.log (m : ℝ) ≤ C_π * (m : ℝ) / Real.log y :=
                  div_le_div_of_nonneg_left (by positivity) hlogy_pos hlog_ge
                dsimp only [ε]; linarith [show C_π * (m : ℝ) / Real.log y = C_π * (1 / Real.log y) * (m : ℝ) by ring]
              have hf_diff_nn : 0 ≤ f m - f (m + 1) := by
                dsimp only [f]
                have hle : ((m + 1 : ℕ) : ℝ) ^ (-(1 + ε)) ≤ (m : ℝ) ^ (-(1 + ε)) :=
                  Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast Nat.le_succ m) (by linarith)
                linarith
              have hstep := abel_rpow_step hm_pos hm1_pos hε_pos
              calc π m * (f m - f (m + 1))
                  ≤ (C_π * ε * (m : ℝ)) * (f m - f (m + 1)) :=
                    mul_le_mul_of_nonneg_right hπm hf_diff_nn
                _ = C_π * (ε * (m : ℝ) * (f m - f (m + 1))) := by ring
                _ ≤ C_π * ((1 + ε) * ((m : ℝ) ^ (-ε) - ((m + 1 : ℕ) : ℝ) ^ (-ε))) :=
                    mul_le_mul_of_nonneg_left hstep hCπ.le
                _ = C_π * (1 + ε) * ((m : ℝ) ^ (-ε) - ((m + 1 : ℕ) : ℝ) ^ (-ε)) := by ring
          _ = C_π * (1 + ε) *
                ∑ m ∈ Finset.Icc (N + 1) (M - 1), ((m : ℝ) ^ (-ε) - ((m + 1 : ℕ) : ℝ) ^ (-ε)) := by
              rw [← Finset.mul_sum]
          _ ≤ C_π * (1 + ε) * 1 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              by_cases hK : M - 1 < N + 1
              · rw [Finset.Icc_eq_empty (by omega : ¬ N + 1 ≤ M - 1), Finset.sum_empty]; norm_num
              · have hK_ge : N + 1 ≤ M - 1 := Nat.le_of_not_lt hK
                have htele : ∀ K : ℕ, N + 1 ≤ K →
                    ∑ m ∈ Finset.Icc (N + 1) K, ((m : ℝ) ^ (-ε) - ((m + 1 : ℕ) : ℝ) ^ (-ε)) =
                      ((N + 1 : ℕ) : ℝ) ^ (-ε) - ((K + 1 : ℕ) : ℝ) ^ (-ε) := by
                  intro K hK'
                  induction K, hK' using Nat.le_induction with
                  | base => simp
                  | succ k hk ih =>
                      rw [Finset.sum_Icc_succ_top (by omega : N + 1 ≤ k + 1), ih]; ring
                rw [htele (M - 1) hK_ge]
                have h1 : ((N + 1 : ℕ) : ℝ) ^ (-ε) ≤ 1 :=
                  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ N + 1)) (by linarith)
                have h2 : 0 ≤ (((M - 1 + 1 : ℕ) : ℝ)) ^ (-ε) :=
                  Real.rpow_nonneg (Nat.cast_nonneg _) _
                linarith
          _ ≤ C_π * (1 + 1 / Real.log 3) := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left (by linarith) hCπ.le
      rw [hsum_eq, hSBP]; linarith
  -- Step 3: Combine smoothed Euler-product bound, smoothing removal, tail, and Mertens' second estimate
  have hsym_unsmoothed :
      |∑ p ∈ P_lo, ((E.ap p) ^ 2 - 1) / (p : ℝ)| ≤ C_sym + 3 * C_m1 + C_tail := by
    have hsplit_sym :
        ∑ p ∈ P_lo, ((E.ap p) ^ 2 - 1) / (p : ℝ) =
          (∑ p ∈ Nat.primesLE M \ B, ((E.ap p) ^ 2 - 1) / (p : ℝ) ^ (1 + ε)) +
          (∑ p ∈ P_lo, (((E.ap p) ^ 2 - 1) / (p : ℝ) -
            ((E.ap p) ^ 2 - 1) / (p : ℝ) ^ (1 + ε))) -
          (∑ p ∈ P_hi, ((E.ap p) ^ 2 - 1) / (p : ℝ) ^ (1 + ε)) := by
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_sub_distrib]; ring
    rw [hsplit_sym]
    have htri1 := abs_sub
      ((∑ p ∈ Nat.primesLE M \ B, ((E.ap p) ^ 2 - 1) / (p : ℝ) ^ (1 + ε)) +
        ∑ p ∈ P_lo, (((E.ap p) ^ 2 - 1) / (p : ℝ) - ((E.ap p) ^ 2 - 1) / (p : ℝ) ^ (1 + ε)))
      (∑ p ∈ P_hi, ((E.ap p) ^ 2 - 1) / (p : ℝ) ^ (1 + ε))
    have htri2 := abs_add_le
      (∑ p ∈ Nat.primesLE M \ B, ((E.ap p) ^ 2 - 1) / (p : ℝ) ^ (1 + ε))
      (∑ p ∈ P_lo, (((E.ap p) ^ 2 - 1) / (p : ℝ) - ((E.ap p) ^ 2 - 1) / (p : ℝ) ^ (1 + ε)))
    dsimp only [ε] at htri1 htri2 hlo_err hhi_err
    linarith
  have h2 := hm2 y hy
  have hsplit :
      (∑ p ∈ Nat.primesLE ⌊y⌋₊ \ B, (E.ap p) ^ 2 / (p : ℝ)) - Real.log (Real.log y) =
        (∑ p ∈ P_lo, ((E.ap p) ^ 2 - 1) / (p : ℝ)) +
        ((∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y)) -
        (∑ p ∈ Nat.primesLE ⌊y⌋₊ ∩ B, (1 : ℝ) / (p : ℝ)) := by
    have hsub : ∑ p ∈ P_lo, ((E.ap p) ^ 2 - 1) / (p : ℝ) =
        (∑ p ∈ Nat.primesLE ⌊y⌋₊ \ B, (E.ap p) ^ 2 / (p : ℝ)) -
        (∑ p ∈ Nat.primesLE ⌊y⌋₊ \ B, (1 : ℝ) / (p : ℝ)) := by
      dsimp only [P_lo, N]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro p _; ring
    have hsdiff :
        (∑ p ∈ Nat.primesLE ⌊y⌋₊ \ B, (1 : ℝ) / (p : ℝ)) +
        (∑ p ∈ Nat.primesLE ⌊y⌋₊ ∩ B, (1 : ℝ) / (p : ℝ)) =
        ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / (p : ℝ) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
    linarith
  have hinter : |∑ p ∈ Nat.primesLE ⌊y⌋₊ ∩ B, (1 : ℝ) / (p : ℝ)| ≤ CB := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => by positivity
  rw [hsplit]
  calc |(∑ p ∈ P_lo, ((E.ap p) ^ 2 - 1) / (p : ℝ)) +
          ((∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y)) -
          (∑ p ∈ Nat.primesLE ⌊y⌋₊ ∩ B, (1 : ℝ) / (p : ℝ))|
      ≤ |(∑ p ∈ P_lo, ((E.ap p) ^ 2 - 1) / (p : ℝ)) +
          ((∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y))| +
        |∑ p ∈ Nat.primesLE ⌊y⌋₊ ∩ B, (1 : ℝ) / (p : ℝ)| := abs_sub _ _
    _ ≤ |∑ p ∈ P_lo, ((E.ap p) ^ 2 - 1) / (p : ℝ)| +
        |(∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y)| +
        |∑ p ∈ Nat.primesLE ⌊y⌋₊ ∩ B, (1 : ℝ) / (p : ℝ)| := by
          linarith [abs_add_le
            (∑ p ∈ P_lo, ((E.ap p) ^ 2 - 1) / (p : ℝ))
            ((∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y))]
    _ ≤ C_sym + 3 * C_m1 + C_tail + C_m2 + CB := by linarith


/-- Elementary convergent integral bound `∑_{m=3}^N 1 / (m * (log m)²) ≤ 4` (for Abel summation). -/
lemma sum_inv_mul_log_sq_le (N : ℕ) :
    ∑ m ∈ Finset.Icc 3 N, (1 : ℝ) / ((m : ℝ) * (Real.log (m : ℝ)) ^ 2) ≤
      1 / (3 * (Real.log 3) ^ 2) + 1 / Real.log 3 := by
  by_cases hN : N < 3
  · have hemp : Finset.Icc 3 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  · push_neg at hN
    -- Split off m = 3 and bound each m ≥ 4 by ∫_{m-1}^m dt / (t (log t)²) = 1/log(m-1) - 1/log(m)
    have hsplit : Finset.Icc 3 N = insert 3 (Finset.Icc 4 N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : ∀ m ∈ Finset.Icc 4 N,
        (1 : ℝ) / ((m : ℝ) * (Real.log (m : ℝ)) ^ 2) ≤
          1 / Real.log ((m - 1 : ℕ) : ℝ) - 1 / Real.log (m : ℝ) := by
      intro m hm
      have hm4 : 4 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm1_gt1 : (1 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m - 1)
      have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
      have hlog1_pos : 0 < Real.log ((m - 1 : ℕ) : ℝ) := Real.log_pos hm1_gt1
      have hlog2_pos : 0 < Real.log (m : ℝ) := Real.log_pos hm_gt1
      have hle_m : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ m)
      have hlog_le : Real.log ((m - 1 : ℕ) : ℝ) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by linarith) hle_m
      have hlog_diff : (1 : ℝ) / (m : ℝ) ≤ Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by linarith
        have hpos2 : (0 : ℝ) < (m : ℝ) := by linarith
        rw [← Real.log_div hpos2.ne' hpos1.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hpos2 hpos1)
        have hcalc : 1 - ((m : ℝ) / ((m - 1 : ℕ) : ℝ))⁻¹ = 1 / (m : ℝ) := by
          rw [inv_div, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          field_simp [hpos2.ne']; ring
        linarith
      have hprod_le : Real.log ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ) ≤ (Real.log (m : ℝ)) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hlog_le hlog2_pos.le
      have hdiv_sub : 1 / Real.log ((m - 1 : ℕ) : ℝ) - 1 / Real.log (m : ℝ) =
          (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) /
            (Real.log ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) := by
        rw [div_sub_div _ _ hlog1_pos.ne' hlog2_pos.ne']; ring
      rw [hdiv_sub]
      calc (1 : ℝ) / ((m : ℝ) * (Real.log (m : ℝ)) ^ 2)
          = (1 / (m : ℝ)) / (Real.log (m : ℝ)) ^ 2 := by ring
        _ ≤ (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) / (Real.log (m : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_right hlog_diff (sq_nonneg _)
        _ ≤ (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) /
              (Real.log ((m - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) := by
            apply div_le_div_of_nonneg_left (by linarith) (mul_pos hlog1_pos hlog2_pos) hprod_le
    have htele : ∑ m ∈ Finset.Icc 4 N, (1 / Real.log ((m - 1 : ℕ) : ℝ) - 1 / Real.log (m : ℝ)) ≤
        1 / Real.log 3 := by
      by_cases hN4 : N < 4
      · have hemp : Finset.Icc 4 N = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
        positivity
      · push Not at hN4
        have hsum_eq :
            ∑ m ∈ Finset.Icc 4 N, (1 / Real.log ((m - 1 : ℕ) : ℝ) - 1 / Real.log (m : ℝ)) =
              1 / Real.log 3 - 1 / Real.log (N : ℝ) := by
          clear hstep hN hsplit
          induction N, hN4 using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
              rw [Finset.sum_Icc_succ_top (by omega : 4 ≤ k + 1), ih]
              have hksub : k + 1 - 1 = k := by omega
              rw [hksub]; ring
        rw [hsum_eq]
        have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        have : 0 ≤ 1 / Real.log (N : ℝ) := by positivity
        linarith
    have hsum_le := Finset.sum_le_sum hstep
    push_cast
    linarith

/-- Second prime sum: `∑_{p ≤ y, p ∉ B, c_p = c} 1 / p = δ_c log log y + O_E(1)`
derived by discrete Abel partial summation from effective Chebotarev `[LO77]`. -/
theorem eq_ar_prime_sum_cp (E : ShortEllipticCurve) (B : Finset ℕ)
    (primes : PrimeSumCitedInput E B) {c : ℕ} (hc : c ∈ ({1, 2, 4} : Finset ℕ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 3 ≤ y →
      |(∑ p ∈ (Nat.primesLE ⌊y⌋₊ \ B).filter (fun p => E.cp p = c), (1 : ℝ) / (p : ℝ)) -
        E.galoisDensity c * Real.log (Real.log y)| ≤ C := by
  obtain ⟨C_ch, hCch, hcheb⟩ := primes.chebotarev_effective c hc
  obtain ⟨hd1, hd2, hd4, hsumd⟩ := galoisDensity_props_proof E
  have hd_nn : 0 ≤ E.galoisDensity c := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact hd1
    · exact hd2
    · exact hd4.le
  have hd_le1 : E.galoisDensity c ≤ 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> linarith
  -- Set up A(m) = #{p ≤ m, p ∉ B, c_p = c} and L(m) = ∫_2^m dt / log t
  let A : ℕ → ℝ := fun m => (((Nat.primesLE m \ B).filter (fun p => E.cp p = c)).card : ℝ)
  let L : ℕ → ℝ := fun m => ∫ u in (2 : ℝ)..(m : ℝ), 1 / Real.log u
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let hAbel_const : ℝ := 1 / (3 * (Real.log 3) ^ 2) + 1 / Real.log 3
  -- Helper: A(m) - A(m-1) = 1_{m prime, m ∉ B, c_m = c} for m ≥ 1
  have hAdiff : ∀ m : ℕ, 1 ≤ m →
      A m - A (m - 1) = if m.Prime ∧ m ∉ B ∧ E.cp m = c then (1 : ℝ) else 0 := by
    intro m hm
    dsimp only [A]
    have hset : (Nat.primesLE m \ B).filter (fun p => E.cp p = c) =
        if m.Prime ∧ m ∉ B ∧ E.cp m = c then
          insert m ((Nat.primesLE (m - 1) \ B).filter (fun p => E.cp p = c))
        else
          (Nat.primesLE (m - 1) \ B).filter (fun p => E.cp p = c) := by
      split_ifs with hcond
      · ext p
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_sdiff,
          Nat.primesLE, Nat.mem_primesBelow]
        constructor
        · rintro ⟨⟨⟨hlt, hp⟩, hpB⟩, hcp⟩
          by_cases hpm : p = m
          · exact Or.inl hpm
          · exact Or.inr ⟨⟨⟨by omega, hp⟩, hpB⟩, hcp⟩
        · rintro (rfl | ⟨⟨⟨hlt, hp⟩, hpB⟩, hcp⟩)
          · exact ⟨⟨⟨Nat.lt_succ_self p, hcond.1⟩, hcond.2.1⟩, hcond.2.2⟩
          · exact ⟨⟨⟨by omega, hp⟩, hpB⟩, hcp⟩
      · ext p
        simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.primesLE, Nat.mem_primesBelow]
        constructor
        · rintro ⟨⟨⟨hlt, hp⟩, hpB⟩, hcp⟩
          have hne : p ≠ m := fun h => by subst h; exact hcond ⟨hp, hpB, hcp⟩
          exact ⟨⟨⟨by omega, hp⟩, hpB⟩, hcp⟩
        · rintro ⟨⟨⟨hlt, hp⟩, hpB⟩, hcp⟩
          exact ⟨⟨⟨by omega, hp⟩, hpB⟩, hcp⟩
    rw [hset]
    split_ifs with hcond
    · have hnot : m ∉ (Nat.primesLE (m - 1) \ B).filter (fun p => E.cp p = c) := by
        simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.primesLE, Nat.mem_primesBelow]
        rintro ⟨⟨⟨hlt, _⟩, _⟩, _⟩; omega
      rw [Finset.card_insert_of_notMem hnot]
      push_cast; ring
    · ring
  -- Rewrite the prime sum over p ∈ [3, N] as ∑_{m=3}^N (A(m) - A(m-1)) / m
  have hsum_A : ∀ N : ℕ, 3 ≤ N →
      ∑ p ∈ (Nat.primesLE N \ B).filter (fun p => E.cp p = c), (1 : ℝ) / (p : ℝ) =
        (if (2 : ℕ).Prime ∧ 2 ∉ B ∧ E.cp 2 = c then (1 / 2 : ℝ) else 0) +
        ∑ m ∈ Finset.Icc 3 N, (A m - A (m - 1)) / (m : ℝ) := by
    intro N hN
    have hRHS : ∑ m ∈ Finset.Icc 3 N, (A m - A (m - 1)) / (m : ℝ) =
        ∑ m ∈ (Finset.Icc 3 N).filter (fun m => m.Prime ∧ m ∉ B ∧ E.cp m = c),
          (1 : ℝ) / (m : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m hm
      have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
      rw [hAdiff m hm1]
      split_ifs <;> simp
    rw [hRHS]
    let S := (Nat.primesLE N \ B).filter (fun p => E.cp p = c)
    let S3 := (Finset.Icc 3 N).filter (fun m => m.Prime ∧ m ∉ B ∧ E.cp m = c)
    have hdecomp : S = if (2 : ℕ).Prime ∧ 2 ∉ B ∧ E.cp 2 = c then insert 2 S3 else S3 := by
      split_ifs with h2
      · ext p
        simp only [S, S3, Finset.mem_insert, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_Icc, Nat.primesLE, Nat.mem_primesBelow]
        constructor
        · rintro ⟨⟨⟨hlt, hp⟩, hpB⟩, hcp⟩
          have hp2 := hp.two_le
          by_cases hpeq : p = 2
          · exact Or.inl hpeq
          · exact Or.inr ⟨⟨by omega, by omega⟩, hp, hpB, hcp⟩
        · rintro (rfl | ⟨⟨_, hle⟩, hp, hpB, hcp⟩)
          · exact ⟨⟨⟨by omega, h2.1⟩, h2.2.1⟩, h2.2.2⟩
          · exact ⟨⟨⟨by omega, hp⟩, hpB⟩, hcp⟩
      · ext p
        simp only [S, S3, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc,
          Nat.primesLE, Nat.mem_primesBelow]
        constructor
        · rintro ⟨⟨⟨hlt, hp⟩, hpB⟩, hcp⟩
          have hp2 := hp.two_le
          have hne : p ≠ 2 := fun h => by subst h; exact h2 ⟨hp, hpB, hcp⟩
          exact ⟨⟨by omega, by omega⟩, hp, hpB, hcp⟩
        · rintro ⟨⟨_, hle⟩, hp, hpB, hcp⟩
          exact ⟨⟨⟨by omega, hp⟩, hpB⟩, hcp⟩
    change ∑ p ∈ S, (1 : ℝ) / (p : ℝ) = _
    rw [hdecomp]
    split_ifs with h2
    · have hnot : 2 ∉ S3 := by
        simp only [S3, Finset.mem_filter, Finset.mem_Icc]; rintro ⟨⟨h3, _⟩, _⟩; omega
      rw [Finset.sum_insert hnot]
      simp only [S3]; norm_num
    · simp only [zero_add, S3]
  -- Discrete summation by parts identity for any f : ℕ → ℝ and N ≥ 3
  have hSBP : ∀ (f : ℕ → ℝ) (N : ℕ), 3 ≤ N →
      ∑ m ∈ Finset.Icc 3 N, (f m - f (m - 1)) / (m : ℝ) =
        f N / (N : ℝ) - f 2 / 3 +
          ∑ m ∈ Finset.Icc 3 (N - 1), f m * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
    intro f N hN
    induction N, hN using Nat.le_induction with
    | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton, show (3 : ℕ) - 1 = 2 by rfl]
        have hemp : Finset.Icc 3 2 = ∅ := Finset.Icc_eq_empty (by norm_num)
        rw [hemp, Finset.sum_empty]
        push_cast; ring
    | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 3 ≤ k + 1), ih]
        have hksub : k + 1 - 1 = k := by omega
        rw [hksub]
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk_eq, Finset.sum_Icc_succ_top (by omega : 3 ≤ (k - 1) + 1), ← hk_eq]
        push_cast; ring
  -- Now compare ∑_{m=3}^N (L m - L (m-1)) / m with log log N - log log 2
  have hL_compare : ∀ N : ℕ, 3 ≤ N →
      |(∑ m ∈ Finset.Icc 3 N, (L m - L (m - 1)) / (m : ℝ)) -
        (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2))| ≤ 2 / Real.log 2 := by
    intro N hN
    -- For each m ≥ 3: (L m - L (m-1)) / m = (1/m) ∫_{m-1}^m dt / log t
    -- and ∫_{m-1}^m dt / (t log t) = log log m - log log (m-1).
    -- Their difference is bounded by (1/(m-1) - 1/m) / log 2!
    have hstep : ∀ m ∈ Finset.Icc 3 N,
        |(L m - L (m - 1)) / (m : ℝ) -
          (Real.log (Real.log (m : ℝ)) - Real.log (Real.log ((m - 1 : ℕ) : ℝ)))| ≤
          (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) / Real.log 2 := by
      intro m hm
      have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm1_ge2 : (2 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m - 1)
      have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      have hle_m : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ m)
      have hcont_invlog : ContinuousOn (fun u : ℝ => 1 / Real.log u) (Set.uIcc 2 (m : ℝ)) := by
        rw [Set.uIcc_of_le (by linarith)]
        intro u hu
        have hpos : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
        exact (continuousAt_const.div (Real.continuousAt_log (by linarith [hu.1])) hpos.ne').continuousWithinAt
      have hcont_invlog_sub : ContinuousOn (fun u : ℝ => 1 / Real.log u)
          (Set.uIcc ((m - 1 : ℕ) : ℝ) (m : ℝ)) :=
        hcont_invlog.mono (by
          rw [Set.uIcc_of_le hle_m, Set.uIcc_of_le (by linarith)]
          intro u hu; exact ⟨by linarith [hu.1], hu.2⟩)
      have hLdiff : L m - L (m - 1) = ∫ u in ((m - 1 : ℕ) : ℝ)..(m : ℝ), 1 / Real.log u := by
        dsimp only [L]
        have h1 : IntervalIntegrable (fun u : ℝ => 1 / Real.log u) MeasureTheory.volume 2 ((m - 1 : ℕ) : ℝ) :=
          (hcont_invlog.mono (by
            rw [Set.uIcc_of_le hm1_ge2, Set.uIcc_of_le (by linarith)]
            intro u hu; exact ⟨hu.1, by linarith [hu.2]⟩)).intervalIntegrable
        have h2 : IntervalIntegrable (fun u : ℝ => 1 / Real.log u) MeasureTheory.volume ((m - 1 : ℕ) : ℝ) (m : ℝ) :=
          hcont_invlog_sub.intervalIntegrable
        have := intervalIntegral.integral_add_adjacent_intervals h1 h2
        linarith
      have hloglog : Real.log (Real.log (m : ℝ)) - Real.log (Real.log ((m - 1 : ℕ) : ℝ)) =
          ∫ u in ((m - 1 : ℕ) : ℝ)..(m : ℝ), 1 / (u * Real.log u) := by
        symm
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ => Real.log (Real.log u))
        · intro u hu
          rw [Set.uIcc_of_le hle_m] at hu
          have hu_pos : 0 < u := by linarith [hu.1]
          have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
          have h1 : HasDerivAt (fun t : ℝ => Real.log t) u⁻¹ u := Real.hasDerivAt_log hu_pos.ne'
          have h2 := h1.log hlogu_pos.ne'
          convert h2 using 1
          rw [div_eq_mul_inv, one_mul, mul_inv, mul_comm, div_eq_mul_inv]
          ring
        · apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hle_m]
          intro u hu
          have hu_pos : 0 < u := by linarith [hu.1]
          have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
          exact (continuousAt_const.div
            (continuousAt_id.mul (Real.continuousAt_log hu_pos.ne'))
            (mul_pos hu_pos hlogu_pos).ne').continuousWithinAt
      rw [hLdiff, hloglog, div_eq_inv_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hcont_invlog_sub.intervalIntegrable.const_mul _)]
      · have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := ((m - 1 : ℕ) : ℝ)) (b := (m : ℝ))
          (f := fun u => (m : ℝ)⁻¹ * (1 / Real.log u) - 1 / (u * Real.log u))
          (C := (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) / Real.log 2) ?_
        · have hlen : |(m : ℝ) - ((m - 1 : ℕ) : ℝ)| = 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
            norm_num
          rw [Real.norm_eq_abs, hlen, mul_one] at hnorm
          exact hnorm
        · intro u hu
          rw [Set.uIoc_of_le hle_m] at hu
          have hu_ge : ((m - 1 : ℕ) : ℝ) ≤ u := hu.1.le
          have hu_le : u ≤ (m : ℝ) := hu.2
          have hu_pos : 0 < u := by linarith
          have hlogu_ge : Real.log 2 ≤ Real.log u := Real.log_le_log (by norm_num) (by linarith)
          have hlogu_pos : 0 < Real.log u := lt_of_lt_of_le hlog2 hlogu_ge
          have hfact : (m : ℝ)⁻¹ * (1 / Real.log u) - 1 / (u * Real.log u) =
              -((1 / u - 1 / (m : ℝ)) / Real.log u) := by
            have hm0 : (m : ℝ) ≠ 0 := by linarith
            field_simp [hu_pos.ne', hlogu_pos.ne', hm0]
            ring
          rw [Real.norm_eq_abs, hfact, abs_neg]
          have hsub_nn : 0 ≤ 1 / u - 1 / (m : ℝ) := by
            have := one_div_le_one_div_of_le hu_pos hu_le; linarith
          rw [abs_of_nonneg (div_nonneg hsub_nn hlogu_pos.le)]
          have hinv_le : 1 / u ≤ 1 / ((m - 1 : ℕ) : ℝ) :=
            one_div_le_one_div_of_le (by linarith) hu_ge
          exact div_le_div₀ (by linarith) (by linarith) hlog2 hlogu_ge
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hle_m]
        intro u hu
        have hu_pos : 0 < u := by linarith [hu.1]
        have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
        exact (continuousAt_const.div
          (continuousAt_id.mul (Real.continuousAt_log hu_pos.ne'))
          (mul_pos hu_pos hlogu_pos).ne').continuousWithinAt
    have htele_log :
        ∑ m ∈ Finset.Icc 3 N, (Real.log (Real.log (m : ℝ)) - Real.log (Real.log ((m - 1 : ℕ) : ℝ))) =
          Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2) := by
      clear hstep
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 3 ≤ k + 1), ih]
          have hksub : k + 1 - 1 = k := by omega
          rw [hksub]; ring
    have htele_inv :
        ∑ m ∈ Finset.Icc 3 N, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) ≤ 1 / 2 := by
      have heq : ∑ m ∈ Finset.Icc 3 N, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
          1 / 2 - 1 / (N : ℝ) := by
        clear hstep htele_log
        induction N, hN using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
            rw [Finset.sum_Icc_succ_top (by omega : 3 ≤ k + 1), ih]
            have hksub : k + 1 - 1 = k := by omega
            rw [hksub]; ring
      rw [heq]
      have : 0 ≤ 1 / (N : ℝ) := by positivity
      linarith
    rw [← htele_log, ← Finset.sum_sub_distrib]
    calc |∑ m ∈ Finset.Icc 3 N, ((L m - L (m - 1)) / (m : ℝ) -
            (Real.log (Real.log (m : ℝ)) - Real.log (Real.log ((m - 1 : ℕ) : ℝ))))|
        ≤ ∑ m ∈ Finset.Icc 3 N, |(L m - L (m - 1)) / (m : ℝ) -
            (Real.log (Real.log (m : ℝ)) - Real.log (Real.log ((m - 1 : ℕ) : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 3 N, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) / Real.log 2 :=
          Finset.sum_le_sum hstep
      _ = (∑ m ∈ Finset.Icc 3 N, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) / Real.log 2 := by
          rw [Finset.sum_div]
      _ ≤ (1 / 2) / Real.log 2 := div_le_div_of_nonneg_right htele_inv hlog2.le
      _ ≤ 2 / Real.log 2 := div_le_div_of_nonneg_right (by norm_num) hlog2.le
  -- Assemble the constant C
  refine ⟨1 + |Real.log (Real.log 2)| + 2 / Real.log 2 + C_ch / (Real.log 3) ^ 2 +
      C_ch * hAbel_const + 2 + 1 / Real.log 3, by positivity, ?_⟩
  intro y hy
  let N := ⌊y⌋₊
  have hN3 : 3 ≤ N := Nat.le_floor (by exact_mod_cast hy)
  have hN_le_y : (N : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt : y < (N : ℝ) + 1 := Nat.lt_floor_add_one y
  have hloglog_diff : |Real.log (Real.log y) - Real.log (Real.log (N : ℝ))| ≤ 1 / Real.log 3 := by
    have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hlogN : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN3R
    have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog3 hlogN
    have hlogy_ge : Real.log (N : ℝ) ≤ Real.log y := Real.log_le_log (by linarith) hN_le_y
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hlogN_pos hlogy_ge))]
    have hlog_step : Real.log y - Real.log (N : ℝ) ≤ 1 / (N : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      rw [← Real.log_div (by linarith) hNpos.ne']
      calc Real.log (y / (N : ℝ)) ≤ y / (N : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) hNpos)
        _ ≤ ((N : ℝ) + 1) / (N : ℝ) - 1 := by
            linarith [div_le_div_of_nonneg_right hy_lt.le hNpos.le]
        _ = 1 / (N : ℝ) := by field_simp [hNpos.ne']; ring
    rw [← Real.log_div (by linarith) hlogN_pos.ne']
    calc Real.log (Real.log y / Real.log (N : ℝ))
        ≤ Real.log y / Real.log (N : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) hlogN_pos)
      _ = (Real.log y - Real.log (N : ℝ)) / Real.log (N : ℝ) := by
          field_simp [hlogN_pos.ne']
      _ ≤ (1 / (N : ℝ)) / Real.log (N : ℝ) := div_le_div_of_nonneg_right hlog_step hlogN_pos.le
      _ ≤ 1 / Real.log 3 := by
          have h1N : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          exact div_le_div₀ (by norm_num) h1N hlog3 hlogN
  -- Apply SBP to E(m) = A(m) - δ_c L(m)
  let Err : ℕ → ℝ := fun m => A m - E.galoisDensity c * L m
  have hErr_bound : ∀ m : ℕ, 3 ≤ m → |Err m| ≤ C_ch * (m : ℝ) / (Real.log (m : ℝ)) ^ 2 := by
    intro m hm
    have h := hcheb (m : ℝ) (by exact_mod_cast hm)
    simpa [Err, A, L, Nat.floor_natCast] using h
  have hSBP_Err := hSBP Err N hN3
  have hSBP_A := hSBP A N hN3
  have hSBP_L := hSBP L N hN3
  have hdiff_sum :
      (∑ m ∈ Finset.Icc 3 N, (A m - A (m - 1)) / (m : ℝ)) -
        E.galoisDensity c * (∑ m ∈ Finset.Icc 3 N, (L m - L (m - 1)) / (m : ℝ)) =
        ∑ m ∈ Finset.Icc 3 N, (Err m - Err (m - 1)) / (m : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro m _; dsimp only [Err]; ring
  have hErr_2 : |Err 2 / 3| ≤ 1 := by
    have hL2 : L 2 = 0 := by dsimp only [L]; simp
    have hA2_nn : 0 ≤ A 2 := Nat.cast_nonneg _
    have hA2_le : A 2 ≤ 1 := by
      dsimp only [A]
      have hcard : ((Nat.primesLE 2 \ B).filter (fun p => E.cp p = c)).card ≤ 1 := by
        have hsub : (Nat.primesLE 2 \ B).filter (fun p => E.cp p = c) ⊆ {2} := by
          intro p hp
          have := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1)
          have hp2 := this.2.two_le
          exact Finset.mem_singleton.mpr (by omega)
        calc _ ≤ ({2} : Finset ℕ).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton 2
      exact_mod_cast hcard
    have : Err 2 = A 2 := by dsimp only [Err]; rw [hL2, mul_zero, sub_zero]
    rw [this, abs_of_nonneg (by linarith)]
    linarith
  have hErr_N : |Err N / (N : ℝ)| ≤ C_ch / (Real.log 3) ^ 2 := by
    have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    rw [abs_div, abs_of_pos hNpos]
    calc |Err N| / (N : ℝ)
        ≤ (C_ch * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) / (N : ℝ) :=
          div_le_div_of_nonneg_right (hErr_bound N hN3) hNpos.le
      _ = C_ch / (Real.log (N : ℝ)) ^ 2 := by field_simp [hNpos.ne']
      _ ≤ C_ch / (Real.log 3) ^ 2 := by
          apply div_le_div_of_nonneg_left hCch.le (sq_pos_of_pos hlog3)
          have hlogN : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN3R
          exact sq_le_sq' (by linarith) hlogN
  have hErr_mid :
      |∑ m ∈ Finset.Icc 3 (N - 1), Err m * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))| ≤
        C_ch * hAbel_const := by
    calc |∑ m ∈ Finset.Icc 3 (N - 1), Err m * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))|
        ≤ ∑ m ∈ Finset.Icc 3 (N - 1), |Err m * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 3 (N - 1), C_ch * (1 / ((m : ℝ) * (Real.log (m : ℝ)) ^ 2)) := by
          apply Finset.sum_le_sum
          intro m hm
          have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have hsub_eq : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
              1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
            push_cast; field_simp [hm_pos.ne', (show (m : ℝ) + 1 ≠ 0 by linarith)]; ring
          rw [hsub_eq, abs_mul, abs_of_pos (show 0 < 1 / ((m : ℝ) * ((m : ℝ) + 1)) by positivity)]
          calc |Err m| * (1 / ((m : ℝ) * ((m : ℝ) + 1)))
              ≤ (C_ch * (m : ℝ) / (Real.log (m : ℝ)) ^ 2) * (1 / ((m : ℝ) * ((m : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_right (hErr_bound m hm3) (by positivity)
            _ = C_ch * (1 / (((m : ℝ) + 1) * (Real.log (m : ℝ)) ^ 2)) := by
                field_simp [hm_pos.ne']
            _ ≤ C_ch * (1 / ((m : ℝ) * (Real.log (m : ℝ)) ^ 2)) := by
                apply mul_le_mul_of_nonneg_left _ hCch.le
                have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
                exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      _ = C_ch * ∑ m ∈ Finset.Icc 3 (N - 1), (1 : ℝ) / ((m : ℝ) * (Real.log (m : ℝ)) ^ 2) := by
          rw [Finset.mul_sum]
      _ ≤ C_ch * hAbel_const :=
          mul_le_mul_of_nonneg_left (sum_inv_mul_log_sq_le (N - 1)) hCch.le
  have hErr_total : |∑ m ∈ Finset.Icc 3 N, (Err m - Err (m - 1)) / (m : ℝ)| ≤
      C_ch / (Real.log 3) ^ 2 + 1 + C_ch * hAbel_const := by
    rw [hSBP_Err]
    calc |Err N / (N : ℝ) - Err 2 / 3 +
            ∑ m ∈ Finset.Icc 3 (N - 1), Err m * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))|
        ≤ |Err N / (N : ℝ) - Err 2 / 3| +
          |∑ m ∈ Finset.Icc 3 (N - 1), Err m * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))| :=
          abs_add_le _ _
      _ ≤ |Err N / (N : ℝ)| + |Err 2 / 3| +
          |∑ m ∈ Finset.Icc 3 (N - 1), Err m * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))| := by
          linarith [abs_sub (Err N / (N : ℝ)) (Err 2 / 3)]
      _ ≤ C_ch / (Real.log 3) ^ 2 + 1 + C_ch * hAbel_const := by linarith
  have h2term : |(if (2 : ℕ).Prime ∧ 2 ∉ B ∧ E.cp 2 = c then (1 / 2 : ℝ) else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  -- Combine all pieces cleanly
  rw [show ⌊y⌋₊ = N from rfl, hsum_A N hN3]
  have hdecomp_all :
      (if (2 : ℕ).Prime ∧ 2 ∉ B ∧ E.cp 2 = c then (1 / 2 : ℝ) else 0) +
        (∑ m ∈ Finset.Icc 3 N, (A m - A (m - 1)) / (m : ℝ)) -
        E.galoisDensity c * Real.log (Real.log y) =
      (if (2 : ℕ).Prime ∧ 2 ∉ B ∧ E.cp 2 = c then (1 / 2 : ℝ) else 0) +
      (∑ m ∈ Finset.Icc 3 N, (Err m - Err (m - 1)) / (m : ℝ)) +
      E.galoisDensity c * ((∑ m ∈ Finset.Icc 3 N, (L m - L (m - 1)) / (m : ℝ)) -
        (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2))) -
      E.galoisDensity c * Real.log (Real.log 2) -
      E.galoisDensity c * (Real.log (Real.log y) - Real.log (Real.log (N : ℝ))) := by
    linarith [hdiff_sum]
  rw [hdecomp_all]
  have hL_bd := hL_compare N hN3
  have hd_mul1 : |E.galoisDensity c * ((∑ m ∈ Finset.Icc 3 N, (L m - L (m - 1)) / (m : ℝ)) -
      (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2)))| ≤ 2 / Real.log 2 := by
    rw [abs_mul, abs_of_nonneg hd_nn]
    calc E.galoisDensity c * _ ≤ 1 * (2 / Real.log 2) :=
          mul_le_mul hd_le1 hL_bd (abs_nonneg _) (by norm_num)
      _ = 2 / Real.log 2 := one_mul _
  have hd_mul2 : |E.galoisDensity c * Real.log (Real.log 2)| ≤ |Real.log (Real.log 2)| := by
    rw [abs_mul, abs_of_nonneg hd_nn]
    exact mul_le_of_le_one_left (abs_nonneg _) hd_le1
  have hd_mul3 : |E.galoisDensity c * (Real.log (Real.log y) - Real.log (Real.log (N : ℝ)))| ≤
      1 / Real.log 3 := by
    rw [abs_mul, abs_of_nonneg hd_nn]
    calc E.galoisDensity c * _ ≤ 1 * (1 / Real.log 3) :=
          mul_le_mul hd_le1 hloglog_diff (abs_nonneg _) (by norm_num)
      _ = 1 / Real.log 3 := one_mul _
  -- Triangle inequality
  have htri := abs_sub
    ((if (2 : ℕ).Prime ∧ 2 ∉ B ∧ E.cp 2 = c then (1 / 2 : ℝ) else 0) +
      (∑ m ∈ Finset.Icc 3 N, (Err m - Err (m - 1)) / (m : ℝ)) +
      E.galoisDensity c * ((∑ m ∈ Finset.Icc 3 N, (L m - L (m - 1)) / (m : ℝ)) -
        (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2))) -
      E.galoisDensity c * Real.log (Real.log 2))
    (E.galoisDensity c * (Real.log (Real.log y) - Real.log (Real.log (N : ℝ))))
  have htri2 := abs_sub
    ((if (2 : ℕ).Prime ∧ 2 ∉ B ∧ E.cp 2 = c then (1 / 2 : ℝ) else 0) +
      (∑ m ∈ Finset.Icc 3 N, (Err m - Err (m - 1)) / (m : ℝ)) +
      E.galoisDensity c * ((∑ m ∈ Finset.Icc 3 N, (L m - L (m - 1)) / (m : ℝ)) -
        (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2))))
    (E.galoisDensity c * Real.log (Real.log 2))
  have htri3 := abs_add_le
    ((if (2 : ℕ).Prime ∧ 2 ∉ B ∧ E.cp 2 = c then (1 / 2 : ℝ) else 0) +
      (∑ m ∈ Finset.Icc 3 N, (Err m - Err (m - 1)) / (m : ℝ)))
    (E.galoisDensity c * ((∑ m ∈ Finset.Icc 3 N, (L m - L (m - 1)) / (m : ℝ)) -
      (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2))))
  have htri4 := abs_add_le
    (if (2 : ℕ).Prime ∧ 2 ∉ B ∧ E.cp 2 = c then (1 / 2 : ℝ) else 0)
    (∑ m ∈ Finset.Icc 3 N, (Err m - Err (m - 1)) / (m : ℝ))
  linarith

/-! ## 3. Progression arithmetic & twist invariances -/

/-- Any `d ∈ coprimeProgFinset N₀ κ a X` with `4 ∣ N₀` and `a ≡ 1 [ZMOD 4]` is a
fundamental discriminant. -/
lemma isFundamentalDiscr_of_coprimeProg {N₀ : ℕ} {κ a : ℤ} {X : ℝ}
    (h4 : 4 ∣ N₀) (ha : a ≡ 1 [ZMOD 4]) {d : ℤ} (hd : d ∈ coprimeProgFinset N₀ κ a X) :
    Int.IsFundamentalDiscr d := by
  have hf := (Finset.mem_filter.mp hd).2
  have hmod4 : d ≡ 1 [ZMOD 4] :=
    (Int.ModEq.of_dvd (by exact_mod_cast h4 : (4 : ℤ) ∣ (N₀ : ℤ)) hf.2.1).trans ha
  have hrem : d % 4 = 1 := by simpa [Int.ModEq] using hmod4
  have hd_form : d = 4 * (d / 4) + 1 := by omega
  rw [hd_form, Int.isFundamentalDiscr_four_mul_add_one, ← hd_form]
  exact hf.2.2

/-- `kroneckerNat d N = 1` whenever `d ≡ 1 [ZMOD lcm(8, N)]`. -/
lemma kroneckerNat_eq_one_of_modEq {N : ℕ} (hN : 0 < N) {d : ℤ}
    (hd : d ≡ 1 [ZMOD (Nat.lcm 8 N : ℤ)]) :
    kroneckerNat d N = 1 := by
  unfold kroneckerNat
  rw [if_neg hN.ne']
  have h8 : d ≡ 1 [ZMOD 8] :=
    Int.ModEq.of_dvd (by exact_mod_cast Nat.dvd_lcm_left 8 N : (8 : ℤ) ∣ (Nat.lcm 8 N : ℤ)) hd
  have hrem8 : d % 8 = 1 := by simpa [Int.ModEq] using h8
  have hk2 : kroneckerTwo d = 1 := by
    unfold kroneckerTwo
    have h2 : d % 2 ≠ 0 := by omega
    rw [if_neg h2, if_pos (Or.inl hrem8)]
  dsimp only
  rw [hk2, one_pow, one_mul]
  have hm_dvd : N / 2 ^ padicValNat 2 N ∣ N := Nat.div_dvd_of_dvd pow_padicValNat_dvd
  have hm_mod : d ≡ 1 [ZMOD ((N / 2 ^ padicValNat 2 N : ℕ) : ℤ)] :=
    Int.ModEq.of_dvd
      (by exact_mod_cast (hm_dvd.trans (Nat.dvd_lcm_right 8 N))) hd
  rw [jacobiSym.mod_left' hm_mod, jacobiSym.one_left]

/-- Admissibility of the canonical progression `a = 1, κ = ε(E)` for `E`. -/
lemma canonical_progression_admissible (E : ShortEllipticCurve) (bsd : RankZeroBSDInput E)
    (loc : LocalTwistArithmeticInput E bsd) :
    let N₀ := Nat.lcm 8 loc.N
    (loc.epsE = 1 ∨ loc.epsE = -1) ∧ Nat.Coprime (1 : ℤ).natAbs N₀ ∧ (1 : ℤ) ≡ 1 [ZMOD 4] ∧
    ∀ d : ℤ, Int.IsFundamentalDiscr d → 0 < loc.epsE * d → d ≡ 1 [ZMOD (N₀ : ℤ)] →
      bsd.rootNumber d = 1 := by
  refine ⟨loc.hepsE, by simp, rfl, ?_⟩
  intro d hd hpos hmod
  have hcop : Nat.Coprime d.natAbs (2 * loc.N) := by
    have hcop2 : Nat.Coprime d.natAbs 2 := by
      have h8 : d ≡ 1 [ZMOD 8] :=
        Int.ModEq.of_dvd (by exact_mod_cast Nat.dvd_lcm_left 8 loc.N : (8 : ℤ) ∣ (Nat.lcm 8 loc.N : ℤ)) hmod
      have h2 : d % 2 = 1 := by
        have : d % 8 = 1 := by simpa [Int.ModEq] using h8
        omega
      have hodd : ¬ (2 : ℕ) ∣ d.natAbs := by
        intro hdvd
        have h2z : (2 : ℤ) ∣ d := Int.natCast_dvd.mpr hdvd
        omega
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd |>.symm
    have hcopN : Nat.Coprime d.natAbs loc.N := by
      have hNmod : d ≡ 1 [ZMOD (loc.N : ℤ)] :=
        Int.ModEq.of_dvd (by exact_mod_cast Nat.dvd_lcm_right 8 loc.N : (loc.N : ℤ) ∣ (Nat.lcm 8 loc.N : ℤ)) hmod
      apply Nat.coprime_of_dvd
      intro q hq hqd hqN
      have hqz : (q : ℤ) ∣ (loc.N : ℤ) := by exact_mod_cast hqN
      have hqd1 : (q : ℤ) ∣ d - 1 := hqz.trans (Int.modEq_iff_dvd.mp hNmod.symm)
      have hqdz : (q : ℤ) ∣ d := Int.natCast_dvd.mpr hqd
      have hq1 : (q : ℤ) ∣ 1 := by
        have := dvd_sub hqdz hqd1
        simpa using this
      exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp hq1)
    exact hcop2.mul_right hcopN
  rw [loc.rootNumber_coprime d hd hcop, kroneckerNat_eq_one_of_modEq loc.hN hmod, mul_one]
  rcases loc.hepsE with h1 | hm1
  · rw [h1] at hpos ⊢
    rw [if_neg (by linarith)]; norm_num
  · rw [hm1] at hpos ⊢
    rw [if_pos (by linarith)]; norm_num

end ShaTwistTails.Proofs
