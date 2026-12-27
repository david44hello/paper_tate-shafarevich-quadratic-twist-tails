/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ShaTwistTails.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 1: Galois splitting densities and calculus of `Ψ_λ(u)`

This file proves:
- `galoisDensity_props`: `δ_1, δ_2 ≥ 0`, `δ_4 > 0`, and `δ_1 + δ_2 + δ_4 = 1` for every
  short integral elliptic curve `E`;
- `psi_calculus`: derivatives `Ψ_λ'`, `Ψ_λ'' ≥ 1`, `Ψ_λ''' < 0` (for `λ > 0`), and
  values at `0` (`μ_λ`, `σ_λ²`);
- `exists_unique_tilt_u` and quantitative bounds (`u ≤ V / H ≤ A`, `u ≥ (V / H) / σ_λ²`,
  and exact quadratic rate `-V² / (2 H)` at `λ = 0`).
-/

@[expose] public section

open Polynomial

namespace ShaTwistTails.Proofs

/-! ## 1. Separability of `f(x) = x³ + A x + B` and Galois densities -/

lemma cubicPoly_natDegree (E : ShortEllipticCurve) :
    E.cubicPoly.natDegree = 3 := by
  unfold ShortEllipticCurve.cubicPoly
  have h1 : (C (E.A : ℚ) * X + C (E.B : ℚ)).natDegree < (X ^ 3 : ℚ[X]).natDegree := by
    rw [natDegree_X_pow]
    calc (C (E.A : ℚ) * X + C (E.B : ℚ)).natDegree
        ≤ max (C (E.A : ℚ) * X).natDegree (C (E.B : ℚ)).natDegree := natDegree_add_le _ _
      _ ≤ max 1 0 := by
          apply max_le_max
          · calc (C (E.A : ℚ) * X).natDegree ≤ (C (E.A : ℚ)).natDegree + X.natDegree :=
                natDegree_mul_le
              _ = 1 := by simp
          · simp
      _ < 3 := by norm_num
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]

lemma cubicPoly_monic (E : ShortEllipticCurve) :
    E.cubicPoly.Monic := by
  unfold ShortEllipticCurve.cubicPoly
  have h1 : (C (E.A : ℚ) * X + C (E.B : ℚ)).natDegree < (X ^ 3 : ℚ[X]).natDegree := by
    rw [natDegree_X_pow]
    calc (C (E.A : ℚ) * X + C (E.B : ℚ)).natDegree
        ≤ max (C (E.A : ℚ) * X).natDegree (C (E.B : ℚ)).natDegree := natDegree_add_le _ _
      _ ≤ max 1 0 := by
          apply max_le_max
          · calc (C (E.A : ℚ) * X).natDegree ≤ (C (E.A : ℚ)).natDegree + X.natDegree :=
                natDegree_mul_le
              _ = 1 := by simp
          · simp
      _ < 3 := by norm_num
  rw [add_assoc]
  exact (monic_X_pow 3).add_of_left (degree_lt_degree h1)

lemma cubicPoly_separable (E : ShortEllipticCurve) :
    E.cubicPoly.Separable := by
  have hD : (4 * (E.A : ℚ) ^ 3 + 27 * (E.B : ℚ) ^ 2 : ℚ) ≠ 0 := by
    exact_mod_cast E.hΔ
  have hderiv : Polynomial.derivative E.cubicPoly =
      C (3 : ℚ) * X ^ 2 + C (E.A : ℚ) := by
    unfold ShortEllipticCurve.cubicPoly
    simp [derivative_pow, map_ofNat]
  rw [Polynomial.Separable]
  refine ⟨C (4 * (E.A : ℚ) ^ 3 + 27 * (E.B : ℚ) ^ 2)⁻¹ *
      (C (-18 * (E.A : ℚ)) * X + C (27 * (E.B : ℚ))),
    C (4 * (E.A : ℚ) ^ 3 + 27 * (E.B : ℚ) ^ 2)⁻¹ *
      (C (6 * (E.A : ℚ)) * X ^ 2 + C (-9 * (E.B : ℚ)) * X + C (4 * (E.A : ℚ) ^ 2)), ?_⟩
  rw [hderiv]
  unfold ShortEllipticCurve.cubicPoly
  have hbez :
      (C (-18 * (E.A : ℚ)) * X + C (27 * (E.B : ℚ))) *
        (X ^ 3 + C (E.A : ℚ) * X + C (E.B : ℚ)) +
      (C (6 * (E.A : ℚ)) * X ^ 2 + C (-9 * (E.B : ℚ)) * X + C (4 * (E.A : ℚ) ^ 2)) *
        (C (3 : ℚ) * X ^ 2 + C (E.A : ℚ)) =
      C (4 * (E.A : ℚ) ^ 3 + 27 * (E.B : ℚ) ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat]
    ring
  calc C (4 * (E.A : ℚ) ^ 3 + 27 * (E.B : ℚ) ^ 2)⁻¹ *
          (C (-18 * (E.A : ℚ)) * X + C (27 * (E.B : ℚ))) *
          (X ^ 3 + C (E.A : ℚ) * X + C (E.B : ℚ)) +
        C (4 * (E.A : ℚ) ^ 3 + 27 * (E.B : ℚ) ^ 2)⁻¹ *
          (C (6 * (E.A : ℚ)) * X ^ 2 + C (-9 * (E.B : ℚ)) * X + C (4 * (E.A : ℚ) ^ 2)) *
          (C (3 : ℚ) * X ^ 2 + C (E.A : ℚ))
      = C (4 * (E.A : ℚ) ^ 3 + 27 * (E.B : ℚ) ^ 2)⁻¹ *
          ((C (-18 * (E.A : ℚ)) * X + C (27 * (E.B : ℚ))) *
            (X ^ 3 + C (E.A : ℚ) * X + C (E.B : ℚ)) +
          (C (6 * (E.A : ℚ)) * X ^ 2 + C (-9 * (E.B : ℚ)) * X + C (4 * (E.A : ℚ) ^ 2)) *
            (C (3 : ℚ) * X ^ 2 + C (E.A : ℚ))) := by ring
    _ = C (4 * (E.A : ℚ) ^ 3 + 27 * (E.B : ℚ) ^ 2)⁻¹ *
          C (4 * (E.A : ℚ) ^ 3 + 27 * (E.B : ℚ) ^ 2) := by rw [hbez]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hD, map_one]

lemma card_rootSet_cubicPoly (E : ShortEllipticCurve) :
    Nat.card (E.cubicPoly.rootSet E.cubicPoly.SplittingField) = 3 := by
  classical
  have hsep : E.cubicPoly.Separable := cubicPoly_separable E
  have hdeg : E.cubicPoly.natDegree = 3 := cubicPoly_natDegree E
  have hsplit : (E.cubicPoly.map (algebraMap ℚ E.cubicPoly.SplittingField)).Splits :=
    SplittingField.splits E.cubicPoly
  have hnodup : (E.cubicPoly.map (algebraMap ℚ E.cubicPoly.SplittingField)).roots.Nodup :=
    Polynomial.nodup_roots (hsep.map)
  have hcard_roots :
      (E.cubicPoly.map (algebraMap ℚ E.cubicPoly.SplittingField)).roots.card = 3 := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplit, Polynomial.natDegree_map, hdeg]
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card (E.cubicPoly.rootSet E.cubicPoly.SplittingField)
      = (E.cubicPoly.map (algebraMap ℚ E.cubicPoly.SplittingField)).roots.toFinset.card := by
        simp only [Polynomial.rootSet, Polynomial.aroots]
        exact Fintype.card_coe _
    _ = (E.cubicPoly.map (algebraMap ℚ E.cubicPoly.SplittingField)).roots.card :=
        Multiset.toFinset_card_of_nodup hnodup
    _ = 3 := hcard_roots

lemma fixedRootCount_one (E : ShortEllipticCurve) :
    E.fixedRootCount 1 = 3 := by
  unfold ShortEllipticCurve.fixedRootCount
  have heq : { r : E.cubicPoly.rootSet E.cubicPoly.SplittingField // (1 : E.cubicPoly.Gal) • r = r } ≃
      E.cubicPoly.rootSet E.cubicPoly.SplittingField :=
    { toFun := Subtype.val
      invFun := fun r => ⟨r, one_smul _ r⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr heq, card_rootSet_cubicPoly]

lemma fixedRootCount_mem_zero_one_three (E : ShortEllipticCurve) (σ : E.cubicPoly.Gal) :
    E.fixedRootCount σ = 0 ∨ E.fixedRootCount σ = 1 ∨ E.fixedRootCount σ = 3 := by
  classical
  have hcard : Fintype.card (E.cubicPoly.rootSet E.cubicPoly.SplittingField) = 3 := by
    rw [← Nat.card_eq_fintype_card]; exact card_rootSet_cubicPoly E
  let p : Equiv.Perm (E.cubicPoly.rootSet E.cubicPoly.SplittingField) := MulAction.toPerm σ
  let S : Finset (E.cubicPoly.rootSet E.cubicPoly.SplittingField) :=
    Finset.univ.filter fun r => p r = r
  have hfix : E.fixedRootCount σ = S.card := by
    unfold ShortEllipticCurve.fixedRootCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  rw [hfix]
  have hle : S.card ≤ 3 := by
    calc S.card ≤ (Finset.univ : Finset _).card := Finset.card_le_univ S
      _ = 3 := by simpa using hcard
  have hne2 : S.card ≠ 2 := by
    intro h2
    have hc : Sᶜ.card = 1 := by
      have := Finset.card_add_card_compl S
      rw [hcard, h2] at this
      omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
    have hx_not : x ∉ S := by
      have : x ∈ Sᶜ := by rw [hx]; exact Finset.mem_singleton_self x
      exact Finset.mem_compl.mp this
    have hpx_not : p x ∉ S := by
      intro hmem
      have hfix_px : p (p x) = p x := (Finset.mem_filter.mp hmem).2
      have hpx_eq : p x = x := p.injective hfix_px
      exact hx_not (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpx_eq⟩)
    have hpx_compl : p x ∈ Sᶜ := Finset.mem_compl.mpr hpx_not
    rw [hx, Finset.mem_singleton] at hpx_compl
    exact hx_not (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpx_compl⟩)
  omega

/-- Proof of Section 1 Galois density properties (`δ_1, δ_2 ≥ 0`, `δ_4 > 0`, `δ_1 + δ_2 + δ_4 = 1`). -/
theorem galoisDensity_props_proof (E : ShortEllipticCurve) :
    0 ≤ E.galoisDensity 1 ∧ 0 ≤ E.galoisDensity 2 ∧ 0 < E.galoisDensity 4 ∧
      E.galoisDensity 1 + E.galoisDensity 2 + E.galoisDensity 4 = 1 := by
  classical
  have hG_pos : 0 < Nat.card E.cubicPoly.Gal := Nat.card_pos
  have hG_posR : (0 : ℝ) < (Nat.card E.cubicPoly.Gal : ℝ) := Nat.cast_pos.mpr hG_pos
  have h1 : 0 ≤ E.galoisDensity 1 := by
    unfold ShortEllipticCurve.galoisDensity; positivity
  have h2 : 0 ≤ E.galoisDensity 2 := by
    unfold ShortEllipticCurve.galoisDensity; positivity
  have h4 : 0 < E.galoisDensity 4 := by
    unfold ShortEllipticCurve.galoisDensity
    apply div_pos _ hG_posR
    have hne : Nonempty { σ : E.cubicPoly.Gal // E.fixedRootCount σ + 1 = 4 } :=
      ⟨⟨1, by rw [fixedRootCount_one]⟩⟩
    exact Nat.cast_pos.mpr Nat.card_pos
  have hsum : E.galoisDensity 1 + E.galoisDensity 2 + E.galoisDensity 4 = 1 := by
    unfold ShortEllipticCurve.galoisDensity
    rw [← add_div, ← add_div, div_eq_one_iff_eq hG_posR.ne']
    have hnat :
        Nat.card { σ : E.cubicPoly.Gal // E.fixedRootCount σ + 1 = 1 } +
        Nat.card { σ : E.cubicPoly.Gal // E.fixedRootCount σ + 1 = 2 } +
        Nat.card { σ : E.cubicPoly.Gal // E.fixedRootCount σ + 1 = 4 } =
          Nat.card E.cubicPoly.Gal := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
      let S1 := Finset.univ.filter fun σ : E.cubicPoly.Gal => E.fixedRootCount σ + 1 = 1
      let S2 := Finset.univ.filter fun σ : E.cubicPoly.Gal => E.fixedRootCount σ + 1 = 2
      let S4 := Finset.univ.filter fun σ : E.cubicPoly.Gal => E.fixedRootCount σ + 1 = 4
      change S1.card + S2.card + S4.card = (Finset.univ : Finset E.cubicPoly.Gal).card
      have hd12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_filter]; intro σ _ h1' h2'; omega
      have hd124 : Disjoint (S1 ∪ S2) S4 := by
        rw [Finset.disjoint_left]
        intro σ h12 h4'
        simp only [S1, S2, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h12 h4'
        omega
      rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd124]
      congr 1
      ext σ
      simp only [S1, S2, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases fixedRootCount_mem_zero_one_three E σ with h | h | h <;> omega
    exact_mod_cast hnat
  exact ⟨h1, h2, h4, hsum⟩

/-! ## 2. Calculus of `Ψ_λ(u)` -/

private lemma hasDerivAt_rpow_neg_mul {c lam : ℝ} (hc : 0 < c) (u : ℝ) :
    HasDerivAt (fun t : ℝ => c ^ (-lam * t)) (-lam * Real.log c * c ^ (-lam * u)) u := by
  have h1 : HasDerivAt (fun t : ℝ => -lam * t) (-lam) u := by
    simpa using (hasDerivAt_id u).const_mul (-lam)
  have h2 := h1.const_rpow hc
  convert h2 using 1
  ring

/-- Proof of Section 1 calculus properties for `Ψ_λ`. -/
theorem psi_calculus_proof (E : ShortEllipticCurve) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (_hlam1 : lam ≤ 1) :
    (∀ u : ℝ, HasDerivAt (Psi E lam) (PsiDeriv E lam u) u) ∧
    (∀ u : ℝ, HasDerivAt (PsiDeriv E lam) (PsiDeriv2 E lam u) u) ∧
    (∀ u : ℝ, HasDerivAt (PsiDeriv2 E lam) (PsiDeriv3 E lam u) u) ∧
    PsiDeriv E lam 0 = muLambda E lam ∧
    PsiDeriv2 E lam 0 = sigmaSqLambda E lam ∧
    (∀ u : ℝ, 1 ≤ PsiDeriv2 E lam u) ∧
    (0 < lam → ∀ u : ℝ, PsiDeriv3 E lam u < 0) := by
  obtain ⟨hd1, hd2, hd4, _⟩ := galoisDensity_props_proof E
  have hD1 : ∀ u : ℝ, HasDerivAt (Psi E lam) (PsiDeriv E lam u) u := by
    intro u
    unfold Psi PsiDeriv
    have hpoly : HasDerivAt (fun t : ℝ => t * (t - 1) / 2) (u - 1 / 2) u := by
      have h1 : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
      have h2 : HasDerivAt (fun t : ℝ => t - 1) 1 u := h1.sub_const 1
      have h3 := (h1.mul h2).div_const 2
      convert h3 using 1
      ring
    have h1 := ((hasDerivAt_rpow_neg_mul (c := (1 : ℝ)) (lam := lam) (by norm_num) u).sub_const 1).const_mul (E.galoisDensity 1)
    have h2 := ((hasDerivAt_rpow_neg_mul (c := (2 : ℝ)) (lam := lam) (by norm_num) u).sub_const 1).const_mul (E.galoisDensity 2)
    have h4 := ((hasDerivAt_rpow_neg_mul (c := (4 : ℝ)) (lam := lam) (by norm_num) u).sub_const 1).const_mul (E.galoisDensity 4)
    convert ((hpoly.add h1).add h2).add h4 using 1
    ring
  have hD2 : ∀ u : ℝ, HasDerivAt (PsiDeriv E lam) (PsiDeriv2 E lam u) u := by
    intro u
    unfold PsiDeriv PsiDeriv2
    have hlin : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 u := by
      simpa using (hasDerivAt_id u).sub_const (1 / 2 : ℝ)
    have h1 := (hasDerivAt_rpow_neg_mul (c := (1 : ℝ)) (lam := lam) (by norm_num) u).const_mul (E.galoisDensity 1 * Real.log 1)
    have h2 := (hasDerivAt_rpow_neg_mul (c := (2 : ℝ)) (lam := lam) (by norm_num) u).const_mul (E.galoisDensity 2 * Real.log 2)
    have h4 := (hasDerivAt_rpow_neg_mul (c := (4 : ℝ)) (lam := lam) (by norm_num) u).const_mul (E.galoisDensity 4 * Real.log 4)
    have hsum := ((h1.add h2).add h4).const_mul lam
    convert hlin.sub hsum using 1
    ring
  have hD3 : ∀ u : ℝ, HasDerivAt (PsiDeriv2 E lam) (PsiDeriv3 E lam u) u := by
    intro u
    unfold PsiDeriv2 PsiDeriv3
    have hc : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 u := hasDerivAt_const u 1
    have h1 := (hasDerivAt_rpow_neg_mul (c := (1 : ℝ)) (lam := lam) (by norm_num) u).const_mul (E.galoisDensity 1 * (Real.log 1) ^ 2)
    have h2 := (hasDerivAt_rpow_neg_mul (c := (2 : ℝ)) (lam := lam) (by norm_num) u).const_mul (E.galoisDensity 2 * (Real.log 2) ^ 2)
    have h4 := (hasDerivAt_rpow_neg_mul (c := (4 : ℝ)) (lam := lam) (by norm_num) u).const_mul (E.galoisDensity 4 * (Real.log 4) ^ 2)
    have hsum := ((h1.add h2).add h4).const_mul (lam ^ 2)
    convert hc.add hsum using 1
    ring
  have h0_1 : PsiDeriv E lam 0 = muLambda E lam := by
    unfold PsiDeriv muLambda; simp
  have h0_2 : PsiDeriv2 E lam 0 = sigmaSqLambda E lam := by
    unfold PsiDeriv2 sigmaSqLambda; simp
  have hge1 : ∀ u : ℝ, 1 ≤ PsiDeriv2 E lam u := by
    intro u
    unfold PsiDeriv2
    have ht1 : 0 ≤ E.galoisDensity 1 * (Real.log 1) ^ 2 * (1 : ℝ) ^ (-lam * u) := by positivity
    have ht2 : 0 ≤ E.galoisDensity 2 * (Real.log 2) ^ 2 * (2 : ℝ) ^ (-lam * u) := by positivity
    have ht4 : 0 ≤ E.galoisDensity 4 * (Real.log 4) ^ 2 * (4 : ℝ) ^ (-lam * u) := by
      have : 0 ≤ (4 : ℝ) ^ (-lam * u) := by positivity
      have : 0 ≤ E.galoisDensity 4 := hd4.le
      positivity
    have hnonneg : 0 ≤ lam ^ 2 *
        (E.galoisDensity 1 * (Real.log 1) ^ 2 * (1 : ℝ) ^ (-lam * u) +
         E.galoisDensity 2 * (Real.log 2) ^ 2 * (2 : ℝ) ^ (-lam * u) +
         E.galoisDensity 4 * (Real.log 4) ^ 2 * (4 : ℝ) ^ (-lam * u)) := by positivity
    linarith
  have hneg3 : 0 < lam → ∀ u : ℝ, PsiDeriv3 E lam u < 0 := by
    intro hlam u
    unfold PsiDeriv3
    have hlog1 : Real.log 1 = 0 := Real.log_one
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have ht2 : 0 ≤ E.galoisDensity 2 * (Real.log 2) ^ 3 * (2 : ℝ) ^ (-lam * u) := by positivity
    have ht4 : 0 < E.galoisDensity 4 * (Real.log 4) ^ 3 * (4 : ℝ) ^ (-lam * u) := by positivity
    have hpos : 0 < lam ^ 3 *
        (E.galoisDensity 1 * (Real.log 1) ^ 3 * (1 : ℝ) ^ (-lam * u) +
         E.galoisDensity 2 * (Real.log 2) ^ 3 * (2 : ℝ) ^ (-lam * u) +
         E.galoisDensity 4 * (Real.log 4) ^ 3 * (4 : ℝ) ^ (-lam * u)) := by
      rw [hlog1]
      have : 0 < E.galoisDensity 2 * (Real.log 2) ^ 3 * (2 : ℝ) ^ (-lam * u) +
          E.galoisDensity 4 * (Real.log 4) ^ 3 * (4 : ℝ) ^ (-lam * u) := by linarith
      simpa using mul_pos (pow_pos hlam 3) this
    linarith
  exact ⟨hD1, hD2, hD3, h0_1, h0_2, hge1, hneg3⟩

lemma psiDeriv_sub_ge_sub (E : ShortEllipticCurve) {lam u₁ u₂ : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hu : u₁ ≤ u₂) :
    u₂ - u₁ ≤ PsiDeriv E lam u₂ - PsiDeriv E lam u₁ := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · simp
  · obtain ⟨_, hD2, _, _, _, hge1, _⟩ := psi_calculus_proof E hlam0 hlam1
    have hcont : ContinuousOn (PsiDeriv E lam) (Set.Icc u₁ u₂) :=
      fun t _ => (hD2 t).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo u₁ u₂, HasDerivAt (PsiDeriv E lam) (PsiDeriv2 E lam t) t :=
      fun t _ => hD2 t
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (PsiDeriv E lam) (PsiDeriv2 E lam) hlt hcont hdiff
    have h1 := hge1 c
    have hpos : 0 < u₂ - u₁ := sub_pos.mpr hlt
    rw [eq_div_iff hpos.ne'] at hc
    nlinarith

lemma psiDeriv_sub_le_sigmaSq_mul (E : ShortEllipticCurve) {lam u₁ u₂ : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hu1 : 0 ≤ u₁) (hu : u₁ ≤ u₂) :
    PsiDeriv E lam u₂ - PsiDeriv E lam u₁ ≤ sigmaSqLambda E lam * (u₂ - u₁) := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · simp
  · obtain ⟨_, hD2, _, _, _, _, _⟩ := psi_calculus_proof E hlam0 hlam1
    obtain ⟨hd1, hd2, hd4, _⟩ := galoisDensity_props_proof E
    have hcont : ContinuousOn (PsiDeriv E lam) (Set.Icc u₁ u₂) :=
      fun t _ => (hD2 t).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo u₁ u₂, HasDerivAt (PsiDeriv E lam) (PsiDeriv2 E lam t) t :=
      fun t _ => hD2 t
    obtain ⟨c, hcI, hc⟩ := exists_hasDerivAt_eq_slope (PsiDeriv E lam) (PsiDeriv2 E lam) hlt hcont hdiff
    have hc0 : 0 ≤ c := le_trans hu1 hcI.1.le
    have hle : PsiDeriv2 E lam c ≤ sigmaSqLambda E lam := by
      unfold PsiDeriv2 sigmaSqLambda
      have h2le : (2 : ℝ) ^ (-lam * c) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
      have h4le : (4 : ℝ) ^ (-lam * c) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
      have h1eq : (1 : ℝ) ^ (-lam * c) = 1 := Real.one_rpow _
      rw [h1eq]
      have hlog1 : Real.log 1 = 0 := Real.log_one
      have h2m : E.galoisDensity 2 * (Real.log 2) ^ 2 * (2 : ℝ) ^ (-lam * c) ≤
          E.galoisDensity 2 * (Real.log 2) ^ 2 := by
        have : 0 ≤ E.galoisDensity 2 * (Real.log 2) ^ 2 := by positivity
        nlinarith
      have h4m : E.galoisDensity 4 * (Real.log 4) ^ 2 * (4 : ℝ) ^ (-lam * c) ≤
          E.galoisDensity 4 * (Real.log 4) ^ 2 := by
        have : 0 ≤ E.galoisDensity 4 * (Real.log 4) ^ 2 := by
          have := hd4.le; positivity
        nlinarith
      have hlam_sq : 0 ≤ lam ^ 2 := sq_nonneg lam
      nlinarith
    have hpos : 0 < u₂ - u₁ := sub_pos.mpr hlt
    rw [eq_div_iff hpos.ne'] at hc
    nlinarith

/-- Proof of existence and uniqueness of the positive tilt `u` solving
`Ψ_λ'(u) = μ_λ + V / H`. -/
theorem exists_unique_tilt_u_proof (E : ShortEllipticCurve) {lam A H V : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (_hA : 0 < A) (hH : 0 < H)
    (hV0 : 0 < V) (_hVA : V ≤ A * H) :
    ∃! u : ℝ, 0 < u ∧ PsiDeriv E lam u = muLambda E lam + V / H := by
  obtain ⟨_, hD2, _, h0, _, _, _⟩ := psi_calculus_proof E hlam0 hlam1
  have hVH : 0 < V / H := div_pos hV0 hH
  have hcont : ContinuousOn (PsiDeriv E lam) (Set.Icc 0 (V / H)) :=
    fun t _ => (hD2 t).continuousAt.continuousWithinAt
  have hlow : PsiDeriv E lam 0 ≤ muLambda E lam + V / H := by rw [h0]; linarith
  have hhigh : muLambda E lam + V / H ≤ PsiDeriv E lam (V / H) := by
    have := psiDeriv_sub_ge_sub E hlam0 hlam1 hVH.le
    rw [h0] at this; linarith
  obtain ⟨u, huI, hu_eq⟩ := intermediate_value_Icc hVH.le hcont ⟨hlow, hhigh⟩
  have hu_pos : 0 < u := by
    rcases eq_or_lt_of_le huI.1 with rfl | hlt
    · rw [h0] at hu_eq; linarith
    · exact hlt
  refine ⟨u, ⟨hu_pos, hu_eq⟩, ?_⟩
  rintro u' ⟨_, hu'_eq⟩
  rcases lt_trichotomy u' u with hlt | rfl | hgt
  · have := psiDeriv_sub_ge_sub E hlam0 hlam1 hlt.le
    linarith
  · rfl
  · have := psiDeriv_sub_ge_sub E hlam0 hlam1 hgt.le
    linarith

/-- Quantitative bounds on the tilt solution `u`: `V / (H σ_λ²) ≤ u ≤ V / H ≤ A`. -/
lemma tilt_u_bounds (E : ShortEllipticCurve) {lam A H V u : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hH : 0 < H) (hVA : V ≤ A * H)
    (hu_pos : 0 < u) (hu_eq : PsiDeriv E lam u = muLambda E lam + V / H) :
    V / (H * sigmaSqLambda E lam) ≤ u ∧ u ≤ V / H ∧ u ≤ A := by
  obtain ⟨_, _, _, h0, _, _, _⟩ := psi_calculus_proof E hlam0 hlam1
  have hge := psiDeriv_sub_ge_sub E hlam0 hlam1 hu_pos.le
  rw [h0, hu_eq] at hge
  have hu_le_VH : u ≤ V / H := by linarith
  have hu_le_A : u ≤ A := by
    calc u ≤ V / H := hu_le_VH
      _ ≤ (A * H) / H := div_le_div_of_nonneg_right hVA hH.le
      _ = A := mul_div_cancel_right₀ A hH.ne'
  have hle := psiDeriv_sub_le_sigmaSq_mul E hlam0 hlam1 le_rfl hu_pos.le
  rw [h0, hu_eq] at hle
  have hsig_pos : 0 < sigmaSqLambda E lam := by
    obtain ⟨hd1, hd2, hd4, _⟩ := galoisDensity_props_proof E
    unfold sigmaSqLambda
    have : 0 ≤ E.galoisDensity 4 := hd4.le
    positivity
  have hlow : V / (H * sigmaSqLambda E lam) ≤ u := by
    rw [div_le_iff₀ (mul_pos hH hsig_pos)]
    have hV : V / H ≤ sigmaSqLambda E lam * u := by linarith
    have := (div_le_iff₀ hH).mp hV
    linarith
  exact ⟨hlow, hu_le_VH, hu_le_A⟩

/-- At `λ = 0`, the Legendre transform `H (Ψ_0(u) - u Ψ_0'(u))` is exactly `-V² / (2 H)`. -/
lemma psi_lambda_zero_rate (E : ShortEllipticCurve) {H V u : ℝ} (hH : H ≠ 0)
    (hu_eq : PsiDeriv E 0 u = muLambda E 0 + V / H) :
    H * (Psi E 0 u - u * PsiDeriv E 0 u) = -(V ^ 2 / (2 * H)) := by
  have hPsi : Psi E 0 u = u * (u - 1) / 2 := by
    unfold Psi; simp
  have hD : PsiDeriv E 0 u = u - 1 / 2 := by
    unfold PsiDeriv; simp
  have hmu : muLambda E 0 = -(1 / 2 : ℝ) := by
    unfold muLambda; simp
  rw [hD, hmu] at hu_eq
  have hu : u = V / H := by linarith
  rw [hPsi, hD, hu]
  field_simp [hH]
  ring

end ShaTwistTails.Proofs
