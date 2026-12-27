/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.BlockMGF
public import ShaTwistTails.Proofs.BlockWeights
public import ShaTwistTails.Proofs.LocalizedTransfer
public import ShaTwistTails.Proofs.Prop31
public import ShaTwistTails.Proofs.TaylorBlock
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Shared primitives for Section 6 (`LocalUpper` and `LocalLower`)

Proves:
1. Pointwise cutoff bounds `\eqref{eq:cut}`:
   - `prefixP_eq_P_sum`: `∑_{i=1}^j P_i^{(j)} = P(x_j, d)`;
   - `D_sum_sub_prefixD_bounds`: `0 ≤ D(d) - ∑_{i=1}^j D_i ≤ 4 / θ_j` for `0 < |d| ≤ 3 X`;
   - `cut_upper`: `log L_d - λ D(d) ≤ S^{[j]} + C_E / θ_j`;
2. One-sided Taylor bound `exp_u_prefixS_le_prefixWNorm` on the retained prefix (`|P_h| ≤ m_h / C₀`,
   with no condition on `D_h`);
3. Cosh-Chernoff subgaussian even-moment bound `indepExp_linearSum_even_moment` for both Block 1
   and Harper multiscale stopping (`i ≥ 2`);
4. `progAvg_zero_mul_Lval_eq` (`ν₀[L_d f] = (c₁ / c₀) ν₁[f]`) and finite-sum Cauchy–Schwarz
   `progAvg_zero_cauchy_schwarz`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace ShaTwistTails.Proofs

private lemma localCut_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have h0a : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
      have hga : 0 ≤ g a := le_trans h0a (hle a (Finset.mem_insert_self a s))
      exact mul_le_mul (hle a (Finset.mem_insert_self a s))
        (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)) hga

/-! ## 1. Pointwise cutoff bounds `\eqref{eq:cut}` -/

lemma chiQuad_values (d : ℤ) (p : ℕ) :
    chiQuad d p = 0 ∨ chiQuad d p = 1 ∨ chiQuad d p = -1 := by
  unfold chiQuad
  exact jacobiSym.trichotomy d p

lemma chiQuad_zero_iff_dvd (d : ℤ) {p : ℕ} (hp : p.Prime) :
    chiQuad d p = 0 ↔ p ∣ d.natAbs := by
  unfold chiQuad
  rw [jacobiSym.eq_zero_iff]
  have hp0 : p ≠ 0 := hp.ne_zero
  simp only [hp0, ne_eq, not_false_eq_true, true_and]
  rw [Int.gcd]
  constructor
  · intro hne
    have hdvd := Nat.gcd_dvd_right d.natAbs p
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exact absurd h1 hne
    · rw [← hp_eq]; exact Nat.gcd_dvd_left d.natAbs p
  · intro hdvd
    have hgcd : Nat.gcd d.natAbs p = p := Nat.gcd_eq_right hdvd
    rw [Int.natAbs_natCast, hgcd]; exact hp.ne_one

lemma one_sub_chiQuad_sq_eq (d : ℤ) {p : ℕ} (hp : p.Prime) :
    (1 - (chiQuad d p : ℝ) ^ 2) = if p ∣ d.natAbs then (1 : ℝ) else 0 := by
  split_ifs with hdvd
  · have h0 : chiQuad d p = 0 := (chiQuad_zero_iff_dvd d hp).mpr hdvd
    simp [h0]
  · have hne : chiQuad d p ≠ 0 := fun h => hdvd ((chiQuad_zero_iff_dvd d hp).mp h)
    rcases chiQuad_values d p with h0 | h1 | hm1
    · exact absurd h0 hne
    · simp [h1]
    · simp [hm1]

/-- `∑_{i=1}^j blockP E B X j i (chiQuad d) = P_sum E B (blockX X j) d`. -/
lemma prefixP_eq_P_sum (E : ShortEllipticCurve) (B : Finset ℕ) {X : ℝ} (hX : 16 ≤ X)
    (j : ℕ) (d : ℤ) :
    ∑ i ∈ Finset.Icc 1 j, blockP E B X j i (chiQuad d) = P_sum E B (blockX X j) d := by
  unfold blockP P_sum
  rw [← Finset.sum_biUnion]
  · rw [biUnion_primeBlock_eq B hX j]
  · intro i hi k hk hik
    exact primeBlock_disjoint B hX (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hk).1 hik

/-- `∑_{i=1}^j blockD E B X i (chiQuad d)` equals the sum of `log c_p` over primes
`p ∣ d`, `p ∉ B`, `p ≤ ⌊blockX X j⌋₊`. -/
lemma prefixD_eq_sum_dvd (E : ShortEllipticCurve) (B : Finset ℕ) {X : ℝ} (hX : 16 ≤ X)
    (j : ℕ) {d : ℤ} (hd : d ≠ 0) :
    ∑ i ∈ Finset.Icc 1 j, blockD E B X i (chiQuad d) =
      ∑ p ∈ (d.natAbs.primeFactors \ B).filter (fun p => p ≤ ⌊blockX X j⌋₊),
        Real.log (E.cp p : ℝ) := by
  unfold blockD
  rw [← Finset.sum_biUnion]
  · rw [biUnion_primeBlock_eq B hX j]
    have hcongr :
        ∑ p ∈ Nat.primesLE ⌊blockX X j⌋₊ \ B,
          Real.log (E.cp p : ℝ) * (1 - (chiQuad d p : ℝ) ^ 2) =
        ∑ p ∈ (Nat.primesLE ⌊blockX X j⌋₊ \ B).filter (fun p => p ∣ d.natAbs),
          Real.log (E.cp p : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro p hp
      have hpr : p.Prime := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2
      rw [one_sub_chiQuad_sq_eq d hpr]
      split_ifs <;> ring
    rw [hcongr]
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.primesLE, Nat.mem_primesBelow,
      Nat.mem_primeFactors, ne_eq, Int.natAbs_eq_zero, hd, not_false_eq_true, and_true]
    constructor
    · rintro ⟨⟨⟨hlt, hpr⟩, hpB⟩, hdvd⟩
      exact ⟨⟨⟨hpr, hdvd⟩, hpB⟩, by omega⟩
    · rintro ⟨⟨⟨hpr, hdvd⟩, hpB⟩, hle⟩
      exact ⟨⟨⟨by omega, hpr⟩, hpB⟩, hdvd⟩
  · intro i hi k hk hik
    exact primeBlock_disjoint B hX (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hk).1 hik

/-- Second inequality of `\eqref{eq:cut}`:
for `0 < |d| ≤ 3 X`, `X ≥ 16`, `240 ≤ logLog X`, and `1 ≤ j`,
`0 ≤ D(d) - ∑_{i=1}^j D_i ≤ 4 / θ_j`. -/
lemma D_sum_sub_prefixD_bounds (E : ShortEllipticCurve) (B : Finset ℕ)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    {X : ℝ} (hX : 16 ≤ X) (hH : 240 ≤ logLog X)
    {j : ℕ} (hj : 1 ≤ j) {d : ℤ} (hd0 : d ≠ 0) (hd_le : (|d| : ℝ) ≤ 3 * X) :
    let Dj := ∑ i ∈ Finset.Icc 1 j, blockD E B X i (chiQuad d)
    0 ≤ D_sum E B d - Dj ∧ D_sum E B d - Dj ≤ 4 / blockTheta (logLog X) j := by
  intro Dj
  have hDj_eq : Dj = ∑ p ∈ (d.natAbs.primeFactors \ B).filter (fun p => p ≤ ⌊blockX X j⌋₊),
      Real.log (E.cp p : ℝ) := prefixD_eq_sum_dvd E B hX j hd0
  let Stail := (d.natAbs.primeFactors \ B).filter (fun p => ⌊blockX X j⌋₊ < p)
  have hsplit : D_sum E B d - Dj = ∑ p ∈ Stail, Real.log (E.cp p : ℝ) := by
    unfold D_sum
    rw [hDj_eq]
    have hunion : d.natAbs.primeFactors \ B =
        ((d.natAbs.primeFactors \ B).filter (fun p => p ≤ ⌊blockX X j⌋₊)) ∪ Stail := by
      ext p; simp only [Stail, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h; by_cases hle : p ≤ ⌊blockX X j⌋₊
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, by omega⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint
        ((d.natAbs.primeFactors \ B).filter (fun p => p ≤ ⌊blockX X j⌋₊)) Stail := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hsum : ∑ p ∈ d.natAbs.primeFactors \ B, Real.log (E.cp p : ℝ) =
        ∑ p ∈ (d.natAbs.primeFactors \ B).filter (fun p => p ≤ ⌊blockX X j⌋₊), Real.log (E.cp p : ℝ) +
        ∑ p ∈ Stail, Real.log (E.cp p : ℝ) := by
      conv_lhs => rw [hunion]
      exact Finset.sum_union hdisj
    rw [hsum]; ring
  rw [hsplit]
  have hterm_bounds : ∀ p ∈ Stail, 0 ≤ Real.log (E.cp p : ℝ) ∧ Real.log (E.cp p : ℝ) ≤ 2 := by
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).1
    have hpr : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hmem).1).1
    have hpB : p ∉ B := (Finset.mem_sdiff.mp hmem).2
    rcases hcp p hpr hpB with h | h | h
    · rw [h]; norm_num
    · rw [h]; constructor
      · exact Real.log_nonneg (by norm_num)
      · have : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        simpa using Real.log_le_log (by norm_num) this
    · rw [h]; constructor
      · exact Real.log_nonneg (by norm_num)
      · have h2 : (4 : ℝ) ≤ Real.exp 2 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        simpa using Real.log_le_log (by norm_num) h2
  refine ⟨Finset.sum_nonneg fun p hp => (hterm_bounds p hp).1, ?_⟩
  -- Bound Stail.card ≤ 2 / θ_j via ∏_{p ∈ Stail} p ∣ d.natAbs ≤ 3 X
  have hprod_dvd : (∏ p ∈ Stail, p) ∣ d.natAbs := by
    have hsub : Stail ⊆ d.natAbs.primeFactors := fun p hp =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
    exact Finset.prod_primes_dvd d.natAbs
      (fun p hp => (Nat.mem_primeFactors.mp (hsub hp)).1.prime)
      (fun p hp => (Nat.mem_primeFactors.mp (hsub hp)).2.1)
  have hprod_le_nat : ∏ p ∈ Stail, p ≤ d.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hd0) hprod_dvd
  have hprod_le : (∏ p ∈ Stail, (p : ℝ)) ≤ 3 * X := by
    have h1 : (∏ p ∈ Stail, (p : ℝ)) = ((∏ p ∈ Stail, p : ℕ) : ℝ) := by push_cast; rfl
    rw [h1]
    have h2 : ((d.natAbs : ℕ) : ℝ) = (|d| : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    calc ((∏ p ∈ Stail, p : ℕ) : ℝ) ≤ (d.natAbs : ℝ) := by exact_mod_cast hprod_le_nat
      _ = (|d| : ℝ) := h2
      _ ≤ 3 * X := hd_le
  have hxj_pos : 0 < blockX X j := by linarith [blockX_ge_three hX hH hj]
  have hpow_le : (blockX X j) ^ Stail.card ≤ ∏ p ∈ Stail, (p : ℝ) := by
    calc (blockX X j) ^ Stail.card = ∏ _p ∈ Stail, blockX X j := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ Stail, (p : ℝ) := by
          apply localCut_prod_le_prod _ (fun _ _ => hxj_pos.le)
          intro p hp
          have hgt : ⌊blockX X j⌋₊ < p := (Finset.mem_filter.mp hp).2
          have h1 : blockX X j < (⌊blockX X j⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 : (⌊blockX X j⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hgt
          linarith
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hth_pos : 0 < blockTheta (logLog X) j := blockTheta_pos (by linarith) j
  have hlog_xj : Real.log (blockX X j) = blockTheta (logLog X) j * Real.log X := by
    unfold blockX; rw [if_neg (by omega : j ≠ 0), Real.log_rpow hX_pos]
  have hcard_le : (Stail.card : ℝ) ≤ 2 / blockTheta (logLog X) j := by
    have hlog_ineq : (Stail.card : ℝ) * Real.log (blockX X j) ≤ Real.log (3 * X) := by
      have h := Real.log_le_log (pow_pos hxj_pos Stail.card) (le_trans hpow_le hprod_le)
      rwa [Real.log_pow] at h
    have hlog3X : Real.log (3 * X) ≤ 2 * Real.log X := by
      rw [Real.log_mul (by norm_num) hX_pos.ne']
      have : Real.log 3 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
      linarith
    rw [hlog_xj] at hlog_ineq
    rw [le_div_iff₀ hth_pos]
    have hmul : (Stail.card : ℝ) * blockTheta (logLog X) j * Real.log X ≤ 2 * Real.log X := by
      linarith
    exact le_of_mul_le_mul_right hmul hlogX_pos
  calc ∑ p ∈ Stail, Real.log (E.cp p : ℝ)
      ≤ ∑ _p ∈ Stail, (2 : ℝ) := Finset.sum_le_sum fun p hp => (hterm_bounds p hp).2
    _ = (Stail.card : ℝ) * 2 := by simp
    _ ≤ (2 / blockTheta (logLog X) j) * 2 := by linarith
    _ = 4 / blockTheta (logLog X) j := by ring

/-- First inequality of `\eqref{eq:cut}` combined with `D(d) ≥ D_j`:
for `0 < Lval d`, `|d| ≤ 3 X`, `1 ≤ j`, `θ_j ≤ 1`, `0 ≤ lam ≤ 1`,
`log L_d - λ D(d) ≤ S^{[j]} + C_E / θ_j`. -/
lemma cut_upper (E : ShortEllipticCurve) (B : Finset ℕ)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    {C_E X lam : ℝ} (hCE : 0 < C_E) (hX : 16 ≤ X) (hH : 240 ≤ logLog X)
    (hlam0 : 0 ≤ lam)
    {j : ℕ} (hj : 1 ≤ j) (hthj : blockTheta (logLog X) j ≤ 1)
    {d : ℤ} (hd0 : d ≠ 0) (hd_le : (|d| : ℝ) ≤ 3 * X)
    {Lval : ℤ → ℝ} (hLpos : 0 < Lval d)
    (hrh : ∀ x : ℝ, 2 ≤ x → x ≤ X →
      Real.log (Lval d) ≤ P_sum E B x d + C_E * (Real.log X / Real.log x)) :
    Real.log (Lval d) - lam * D_sum E B d ≤
      prefixS E B X lam j j (chiQuad d) + C_E / blockTheta (logLog X) j := by
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hth_pos : 0 < blockTheta (logLog X) j := blockTheta_pos (by linarith) j
  have hxj_ge2 : 2 ≤ blockX X j := by linarith [blockX_ge_three hX hH hj]
  have hxj_leX : blockX X j ≤ X := by
    unfold blockX; rw [if_neg (by omega : j ≠ 0)]
    calc X ^ blockTheta (logLog X) j ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hthj
      _ = X := Real.rpow_one X
  have h1 := hrh (blockX X j) hxj_ge2 hxj_leX
  have hlog_xj : Real.log (blockX X j) = blockTheta (logLog X) j * Real.log X := by
    unfold blockX; rw [if_neg (by omega : j ≠ 0), Real.log_rpow hX_pos]
  have hratio : Real.log X / Real.log (blockX X j) = 1 / blockTheta (logLog X) j := by
    rw [hlog_xj]; field_simp [hlogX_pos.ne', hth_pos.ne']
  rw [hratio, ← prefixP_eq_P_sum E B hX j d] at h1
  have hD := (D_sum_sub_prefixD_bounds E B hcp hX hH hj hd0 hd_le).1
  have hS_eq : prefixS E B X lam j j (chiQuad d) =
      (∑ i ∈ Finset.Icc 1 j, blockP E B X j i (chiQuad d)) -
      lam * (∑ i ∈ Finset.Icc 1 j, blockD E B X i (chiQuad d)) := by
    unfold prefixS blockS
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hlamD : lam * (∑ i ∈ Finset.Icc 1 j, blockD E B X i (chiQuad d)) ≤ lam * D_sum E B d :=
    mul_le_mul_of_nonneg_left (by linarith) hlam0
  rw [hS_eq]
  have hCE_eq : C_E * (1 / blockTheta (logLog X) j) = C_E / blockTheta (logLog X) j := by ring
  linarith

/-! ## 2. One-sided Taylor bound on a retained prefix (no condition on `D_i`) -/

/-- On a retained prefix `|P_h^{(j)}| ≤ m_h / C₀` (`h = 1..j`, `C₀ ≥ 2(K+1)e²`), with `r = 0`:
`exp(u * S^{[j]}) ≤ 2 * (∏_{h=1}^j Z_h) * W^{[j]}` (requiring NO condition on `D_h`!). -/
lemma exp_u_prefixS_le_prefixWNorm (E : ShortEllipticCurve) (B : Finset ℕ) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    {X K C₀ u lam δ : ℝ} (hH : 240 ≤ logLog X) (hK : 1 ≤ K)
    (hC0 : 2 * (K + 1) * Real.exp 2 ≤ C₀)
    (hu0 : 0 ≤ u) (huK : u ≤ K) (hlam0 : 0 ≤ lam)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hδ_exp : 8 * Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) ≤ 1)
    {j : ℕ} (hjJ : j ≤ blockJ (logLog X) δ)
    (χ : ℕ → ℤ) (hχ : ∀ p : ℕ, χ p = 0 ∨ χ p = 1 ∨ χ p = -1)
    (hgoodP : ∀ h ∈ Finset.Icc 1 j, |blockP E B X j h χ| ≤ (blockM (logLog X) h : ℝ) / C₀) :
    Real.exp (u * prefixS E B X lam j j χ) ≤
      2 * (∏ h ∈ Finset.Icc 1 j, blockZ E B X u lam 0 j h) *
        prefixWNorm E B X u lam 0 j j χ := by
  have hprod_eq : (∏ h ∈ Finset.Icc 1 j, blockZ E B X u lam 0 j h) *
      prefixWNorm E B X u lam 0 j j χ =
      ∏ h ∈ Finset.Icc 1 j, blockW E B X u lam 0 j h χ := by
    unfold prefixWNorm blockWNorm
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro h _
    exact mul_div_cancel₀ _ (blockZ_pos E B h2B hhasse X u lam 0 j h).ne'
  rw [mul_assoc, hprod_eq]
  have hstep : ∀ h ∈ Finset.Icc 1 j,
      Real.exp (u * blockS E B X lam j h χ) ≤
        Real.exp (2 * Real.exp (-(blockM (logLog X) h : ℝ))) *
          blockW E B X u lam 0 j h χ := by
    intro h hh
    have hm_ge2 : 2 ≤ blockM (logLog X) h := blockM_ge_two (by linarith) h
    have hm1 : 1 ≤ blockM (logLog X) h := by omega
    have hP_le := hgoodP h hh
    have hzP : |u * blockP E B X j h χ| ≤ (blockM (logLog X) h : ℝ) / (2 * Real.exp 2) := by
      rw [abs_mul, abs_of_nonneg hu0]
      calc u * |blockP E B X j h χ|
          ≤ (K + 1) * ((blockM (logLog X) h : ℝ) / C₀) :=
            mul_le_mul (by linarith) hP_le (abs_nonneg _) (by linarith)
        _ ≤ (K + 1) * ((blockM (logLog X) h : ℝ) / (2 * (K + 1) * Real.exp 2)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hC0) (by linarith)
        _ = (blockM (logLog X) h : ℝ) / (2 * Real.exp 2) := by
            have hK1 : K + 1 ≠ 0 := by linarith
            field_simp [hK1]
    have hrel := taylorPoly_rel_approx hm1 hzP
    have hem_half : Real.exp (-(blockM (logLog X) h : ℝ)) ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ (blockM (logLog X) h : ℝ) := by exact_mod_cast hm_ge2
      have h1 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
      exact le_trans h1 (Real.exp_le_exp.mpr h2)
    have hTP_ge : (1 - Real.exp (-(blockM (logLog X) h : ℝ))) *
        Real.exp (u * blockP E B X j h χ) ≤
        taylorPoly (blockM (logLog X) h) (u * blockP E B X j h χ) := by
      have := (abs_le.mp hrel).1; linarith
    have hinv_le : (1 - Real.exp (-(blockM (logLog X) h : ℝ)))⁻¹ ≤
        Real.exp (2 * Real.exp (-(blockM (logLog X) h : ℝ))) := by
      set t := Real.exp (-(blockM (logLog X) h : ℝ))
      have ht_pos : 0 < t := Real.exp_pos _
      have ht_le : t ≤ 1 / 2 := hem_half
      have h1mt_pos : 0 < 1 - t := by linarith
      rw [inv_le_iff_one_le_mul₀ h1mt_pos]
      have h1 : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
      have h2 : 1 ≤ (1 + 2 * t) * (1 - t) := by nlinarith
      exact le_trans h2 (mul_le_mul_of_nonneg_right h1 h1mt_pos.le)
    have hP_exp : Real.exp (u * blockP E B X j h χ) ≤
        Real.exp (2 * Real.exp (-(blockM (logLog X) h : ℝ))) *
          taylorPoly (blockM (logLog X) h) (u * blockP E B X j h χ) := by
      have hpos1 : 0 < 1 - Real.exp (-(blockM (logLog X) h : ℝ)) := by linarith
      have hdiv := (le_div_iff₀' hpos1).mpr hTP_ge
      rw [div_eq_inv_mul] at hdiv
      exact le_trans hdiv (mul_le_mul_of_nonneg_right hinv_le
        (taylorPoly_even_pos (blockM_even _ _) _).le)
    have hD_exp : Real.exp (-u * lam * blockD E B X h χ) ≤
        taylorPoly (blockM (logLog X) h) (-u * lam * blockD E B X h χ) := by
      apply taylorPoly_ge_exp_of_nonpos (blockM_even _ _)
      have hDnn := blockD_nonneg E B hcp X h χ hχ
      have : 0 ≤ u * lam * blockD E B X h χ := mul_nonneg (mul_nonneg hu0 hlam0) hDnn
      linarith
    have hS_eq : u * blockS E B X lam j h χ =
        u * blockP E B X j h χ + (-u * lam * blockD E B X h χ) := by
      unfold blockS; ring
    rw [hS_eq, Real.exp_add]
    unfold blockW
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
    calc Real.exp (u * blockP E B X j h χ) * Real.exp (-u * lam * blockD E B X h χ)
        ≤ (Real.exp (2 * Real.exp (-(blockM (logLog X) h : ℝ))) *
            taylorPoly (blockM (logLog X) h) (u * blockP E B X j h χ)) *
            taylorPoly (blockM (logLog X) h) (-u * lam * blockD E B X h χ) :=
          mul_le_mul hP_exp hD_exp (Real.exp_pos _).le
            (mul_nonneg (Real.exp_pos _).le (taylorPoly_even_pos (blockM_even _ _) _).le)
      _ = Real.exp (2 * Real.exp (-(blockM (logLog X) h : ℝ))) *
            (taylorPoly (blockM (logLog X) h) (u * blockP E B X j h χ) *
              taylorPoly (blockM (logLog X) h) (-u * lam * blockD E B X h χ)) := by ring
  have hsum_m : 2 * ∑ h ∈ Finset.Icc 1 j, Real.exp (-(blockM (logLog X) h : ℝ)) ≤ 1 / 2 := by
    have hs := sum_exp_neg_blockM_le (by linarith) hδ0 hδ1 hjJ
    linarith
  have hexp_half : Real.exp (2 * ∑ h ∈ Finset.Icc 1 j, Real.exp (-(blockM (logLog X) h : ℝ))) ≤ 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact le_trans (Real.exp_le_exp.mpr hsum_m) h1
  unfold prefixS
  rw [Finset.mul_sum, Real.exp_sum]
  calc ∏ h ∈ Finset.Icc 1 j, Real.exp (u * blockS E B X lam j h χ)
      ≤ ∏ h ∈ Finset.Icc 1 j,
          (Real.exp (2 * Real.exp (-(blockM (logLog X) h : ℝ))) * blockW E B X u lam 0 j h χ) :=
        localCut_prod_le_prod _ (fun _ _ => (Real.exp_pos _).le) hstep
    _ = (∏ h ∈ Finset.Icc 1 j, Real.exp (2 * Real.exp (-(blockM (logLog X) h : ℝ)))) *
          (∏ h ∈ Finset.Icc 1 j, blockW E B X u lam 0 j h χ) := Finset.prod_mul_distrib
    _ = Real.exp (2 * ∑ h ∈ Finset.Icc 1 j, Real.exp (-(blockM (logLog X) h : ℝ))) *
          (∏ h ∈ Finset.Icc 1 j, blockW E B X u lam 0 j h χ) := by
        rw [← Real.exp_sum, ← Finset.mul_sum]
    _ ≤ 2 * ∏ h ∈ Finset.Icc 1 j, blockW E B X u lam 0 j h χ :=
        mul_le_mul_of_nonneg_right hexp_half
          (Finset.prod_nonneg fun h _ => (blockW_pos E B X u lam 0 j h χ).le)

/-! ## 3. Cosh–Chernoff subgaussian even-moment bound under `E_0` -/

/-- Classic elementary inequality `(exp x + exp (-x)) / 2 ≤ exp (x² / 2)` for all `x : ℝ`. -/
private lemma localCut_cosh_le_exp_half_sq (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  -- Reduce to x ≥ 0 by evenness
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → (Real.exp y + Real.exp (-y)) / 2 ≤ Real.exp (y ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · have h := hnonneg (-x) (by linarith)
      have h1 : (-x) ^ 2 = x ^ 2 := neg_sq x
      rw [h1, neg_neg, add_comm] at h; exact h
  intro y hy
  -- Step 1: for t ≥ 0, (exp t - exp (-t)) / 2 ≤ t * (exp t + exp (-t)) / 2
  have hsinh : ∀ t : ℝ, 0 ≤ t →
      (Real.exp t - Real.exp (-t)) / 2 ≤ t * ((Real.exp t + Real.exp (-t)) / 2) := by
    let h : ℝ → ℝ := fun t => t * ((Real.exp t + Real.exp (-t)) / 2) - (Real.exp t - Real.exp (-t)) / 2
    have hderiv : ∀ t : ℝ, HasDerivAt h (t * ((Real.exp t - Real.exp (-t)) / 2)) t := by
      intro t
      have he1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
      have he2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      have hcosh : HasDerivAt (fun s => (Real.exp s + Real.exp (-s)) / 2)
          ((Real.exp t - Real.exp (-t)) / 2) t := by
        convert (he1.add he2).div_const 2 using 1
      have hsinh' : HasDerivAt (fun s => (Real.exp s - Real.exp (-s)) / 2)
          ((Real.exp t + Real.exp (-t)) / 2) t := by
        convert (he1.sub he2).div_const 2 using 1; ring
      have hmul := (hasDerivAt_id' t).mul hcosh
      convert hmul.sub hsinh' using 1; ring
    have hmono : MonotoneOn h (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
      · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hderiv t).deriv]
        have hpos : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith [ht.le])
        exact mul_nonneg ht.le (by linarith)
    intro t ht
    have h0 : h 0 ≤ h t := hmono (le_refl (0 : ℝ)) ht ht
    have hz : h 0 = 0 := by simp [h]
    dsimp only [h] at h0; linarith
  -- Step 2: f(t) = exp(-t²/2) * (exp t + exp (-t)) / 2 is antitone on [0, ∞), f(0) = 1
  let f : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2)) * ((Real.exp t + Real.exp (-t)) / 2)
  have hfderiv : ∀ t : ℝ, HasDerivAt f
      (Real.exp (-(t ^ 2 / 2)) *
        ((Real.exp t - Real.exp (-t)) / 2 - t * ((Real.exp t + Real.exp (-t)) / 2))) t := by
    intro t
    have hq : HasDerivAt (fun s => -(s ^ 2 / 2)) (-t) t := by
      convert (((hasDerivAt_pow 2 t).div_const 2).neg) using 1; ring
    have heq := hq.exp
    have he1 := Real.hasDerivAt_exp t
    have he2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hcosh : HasDerivAt (fun s => (Real.exp s + Real.exp (-s)) / 2)
        ((Real.exp t - Real.exp (-t)) / 2) t := by
      convert (he1.add he2).div_const 2 using 1
    convert heq.mul hcosh using 1; ring
  have hanti : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hfderiv t).continuousAt).continuousOn
    · exact fun t _ => (hfderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hfderiv t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hsinh t ht.le])
  have hfy : f y ≤ f 0 := hanti (le_refl (0 : ℝ)) hy hy
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0] at hfy
  dsimp only [f] at hfy
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at hfy
  exact hfy

/-- Subgaussian even-moment bound under `E_0`:
for any finite set `S` of odd primes (`3 ≤ p`, `|a_p| ≤ 2`), any weights `c : ℕ → ℝ`,
`σ_sq ≥ ∑ p ∈ S, (c p) ^ 2` (`σ_sq > 0`), and `s ≥ 1`,
`E_0[(∑_{p ∈ S} c_p χ_p)^{2 s}] ≤ 2 * (2 * e * σ_sq * s)^s`. -/
theorem indepExp_linearSum_even_moment (E : ShortEllipticCurve) (S : Finset ℕ)
    (hS_gd : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2)
    (c : ℕ → ℝ) {σ_sq : ℝ} (hσ_pos : 0 < σ_sq) (hσ_ge : ∑ p ∈ S, (c p) ^ 2 ≤ σ_sq)
    {s : ℕ} (hs : 1 ≤ s) :
    indepExp E 0 S (fun assign => (∑ p ∈ S, c p * (extAssign S assign p : ℝ)) ^ (2 * s)) ≤
      2 * (2 * Real.exp 1 * σ_sq * (s : ℝ)) ^ s := by
  -- Step 1: MGF bound E_0[exp(t ∑ c_p χ_p)] ≤ exp(t² σ_sq / 2) for every t : ℝ
  have hmgf : ∀ t : ℝ,
      indepExp E 0 S (fun assign => Real.exp (t * ∑ p ∈ S, c p * (extAssign S assign p : ℝ))) ≤
        Real.exp (t ^ 2 * σ_sq / 2) := by
    intro t
    have hprod_eq :
        indepExp E 0 S (fun assign => Real.exp (t * ∑ p ∈ S, c p * (extAssign S assign p : ℝ))) =
        ∏ p ∈ S, indepExpSingle E 0 p (fun x => Real.exp (t * c p * (x : ℝ))) := by
      have hcongr :
          (fun assign : S → Fin 3 => Real.exp (t * ∑ p ∈ S, c p * (extAssign S assign p : ℝ))) =
          (fun assign : S → Fin 3 => ∏ p : S, Real.exp (t * c p.1 * (val3 (assign p) : ℝ))) := by
        funext assign
        rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_coe_sort S]
        apply Finset.prod_congr rfl; intro p _
        simp only [extAssign, p.2, ↓reduceDIte]; congr 1; ring
      rw [hcongr]
      unfold indepExp indepExpSingle
      rw [← Finset.prod_coe_sort S, Fintype.prod_sum]
      apply Finset.sum_congr rfl; intro assign _
      rw [← Finset.prod_mul_distrib]
    rw [hprod_eq]
    have hsingle : ∀ p ∈ S,
        indepExpSingle E 0 p (fun x => Real.exp (t * c p * (x : ℝ))) ≤
          Real.exp ((t * c p) ^ 2 / 2) := by
      intro p hp
      have hp3 : 3 ≤ p := (hS_gd p hp).1
      have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
      unfold indepExpSingle probR
      simp only [↓reduceIte, Fin.sum_univ_three, val3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, prob0, Int.cast_zero, mul_zero, Real.exp_zero, mul_one,
        one_ne_zero, Int.cast_one, Int.cast_neg, neg_eq_zero, or_true, true_or, mul_neg]
      have hcosh := localCut_cosh_le_exp_half_sq (t * c p)
      have h1_le : (1 : ℝ) ≤ Real.exp ((t * c p) ^ 2 / 2) :=
        Real.one_le_exp (by positivity)
      have hsum_eq :
          1 / ((p : ℝ) + 1) +
            (p : ℝ) / (2 * ((p : ℝ) + 1)) * Real.exp (t * c p) +
            (p : ℝ) / (2 * ((p : ℝ) + 1)) * Real.exp (-(t * c p)) =
          1 / ((p : ℝ) + 1) + ((p : ℝ) / ((p : ℝ) + 1)) * ((Real.exp (t * c p) + Real.exp (-(t * c p))) / 2) := by
        field_simp [hp1.ne']; ring
      rw [hsum_eq]
      calc 1 / ((p : ℝ) + 1) + ((p : ℝ) / ((p : ℝ) + 1)) * ((Real.exp (t * c p) + Real.exp (-(t * c p))) / 2)
          ≤ 1 / ((p : ℝ) + 1) * Real.exp ((t * c p) ^ 2 / 2) +
              ((p : ℝ) / ((p : ℝ) + 1)) * Real.exp ((t * c p) ^ 2 / 2) := by
            apply add_le_add
            · exact le_mul_of_one_le_right (by positivity) h1_le
            · exact mul_le_mul_of_nonneg_left hcosh (by positivity)
        _ = ((1 + (p : ℝ)) / ((p : ℝ) + 1)) * Real.exp ((t * c p) ^ 2 / 2) := by ring
        _ = Real.exp ((t * c p) ^ 2 / 2) := by
            have : (1 + (p : ℝ)) / ((p : ℝ) + 1) = 1 := by field_simp [hp1.ne']; ring
            rw [this, one_mul]
    have hsingle_nn : ∀ p ∈ S,
        0 ≤ indepExpSingle E 0 p (fun x => Real.exp (t * c p * (x : ℝ))) := fun p hp => by
      unfold indepExpSingle
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (probR_nonneg E 0 (hS_gd p hp).1 (hS_gd p hp).2 _) (Real.exp_pos _).le
    calc ∏ p ∈ S, indepExpSingle E 0 p (fun x => Real.exp (t * c p * (x : ℝ)))
        ≤ ∏ p ∈ S, Real.exp ((t * c p) ^ 2 / 2) := localCut_prod_le_prod _ hsingle_nn hsingle
      _ = Real.exp (∑ p ∈ S, (t * c p) ^ 2 / 2) := (Real.exp_sum _ _).symm
      _ = Real.exp (t ^ 2 * (∑ p ∈ S, (c p) ^ 2) / 2) := by
          congr 1; rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ Real.exp (t ^ 2 * σ_sq / 2) := by
          apply Real.exp_le_exp.mpr
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hσ_ge (sq_nonneg t)) (by norm_num)
  -- Step 2: Chernoff with t = √(2 s / σ_sq)
  let t : ℝ := Real.sqrt (2 * (s : ℝ) / σ_sq)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_sq : t ^ 2 = 2 * (s : ℝ) / σ_sq := Real.sq_sqrt (by positivity)
  have hpt : ∀ assign : S → Fin 3,
      let u := ∑ p ∈ S, c p * (extAssign S assign p : ℝ)
      u ^ (2 * s) ≤ ((Nat.factorial (2 * s) : ℝ) / t ^ (2 * s)) *
        (Real.exp (t * u) + Real.exp ((-t) * u)) := by
    intro assign
    dsimp only
    set u := ∑ p ∈ S, c p * (extAssign S assign p : ℝ)
    have hpow : (t * |u|) ^ (2 * s) / (Nat.factorial (2 * s) : ℝ) ≤ Real.exp (t * |u|) :=
      Real.pow_div_factorial_le_exp (t * |u|) (mul_nonneg ht_pos.le (abs_nonneg u)) (2 * s)
    have hexp_abs : Real.exp (t * |u|) ≤ Real.exp (t * u) + Real.exp ((-t) * u) := by
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu]; linarith [Real.exp_pos ((-t) * u)]
      · rw [abs_of_nonpos hu, show t * -u = (-t) * u by ring]
        linarith [Real.exp_pos (t * u)]
    have hu_eq : (t * |u|) ^ (2 * s) = t ^ (2 * s) * u ^ (2 * s) := by
      rw [mul_pow, pow_mul, pow_mul, sq_abs, ← pow_mul, ← pow_mul]
    rw [hu_eq] at hpow
    have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * s) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hmul := (div_le_iff₀ hfac_pos).mp (le_trans hpow hexp_abs)
    have htpow_pos : 0 < t ^ (2 * s) := pow_pos ht_pos (2 * s)
    calc u ^ (2 * s) = (t ^ (2 * s) * u ^ (2 * s)) / t ^ (2 * s) := by field_simp [htpow_pos.ne']
      _ ≤ ((Real.exp (t * u) + Real.exp ((-t) * u)) * (Nat.factorial (2 * s) : ℝ)) / t ^ (2 * s) :=
          div_le_div_of_nonneg_right hmul htpow_pos.le
      _ = ((Nat.factorial (2 * s) : ℝ) / t ^ (2 * s)) * (Real.exp (t * u) + Real.exp ((-t) * u)) := by ring
  have hmono := indepExp_mono E 0 S hS_gd hpt
  rw [indepExp_const_mul, indepExp_add] at hmono
  have hm1 := hmgf t
  have hm2 := hmgf (-t)
  rw [neg_sq] at hm2
  have hexp_s : Real.exp (t ^ 2 * σ_sq / 2) = (Real.exp 1) ^ s := by
    rw [ht_sq, show 2 * (s : ℝ) / σ_sq * σ_sq / 2 = (s : ℝ) * 1 by field_simp [hσ_pos.ne'],
      Real.exp_nat_mul]
  have hfac_le : (Nat.factorial (2 * s) : ℝ) ≤ (2 * (s : ℝ)) ^ (2 * s) := by
    have h1 : Nat.factorial (2 * s) ≤ (2 * s) ^ (2 * s) := Nat.factorial_le_pow (2 * s)
    exact_mod_cast h1
  have htpow_eq : t ^ (2 * s) = (2 * (s : ℝ) / σ_sq) ^ s := by
    rw [pow_mul, ht_sq]
  calc indepExp E 0 S (fun assign => (∑ p ∈ S, c p * (extAssign S assign p : ℝ)) ^ (2 * s))
      ≤ ((Nat.factorial (2 * s) : ℝ) / t ^ (2 * s)) * (2 * Real.exp (t ^ 2 * σ_sq / 2)) := by
        have : 0 ≤ (Nat.factorial (2 * s) : ℝ) / t ^ (2 * s) := by positivity
        nlinarith
    _ ≤ ((2 * (s : ℝ)) ^ (2 * s) / (2 * (s : ℝ) / σ_sq) ^ s) * (2 * (Real.exp 1) ^ s) := by
        rw [hexp_s, htpow_eq]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hfac_le (by positivity)) (by positivity)
    _ = 2 * (2 * Real.exp 1 * σ_sq * (s : ℝ)) ^ s := by
        have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
        have h1 : (2 * (s : ℝ)) ^ (2 * s) / (2 * (s : ℝ) / σ_sq) ^ s = (2 * (s : ℝ) * σ_sq) ^ s := by
          rw [pow_mul, ← div_pow]
          congr 1; field_simp [hσ_pos.ne', hs_pos.ne']
        rw [h1]
        calc (2 * (s : ℝ) * σ_sq) ^ s * (2 * (Real.exp 1) ^ s)
            = 2 * ((2 * (s : ℝ) * σ_sq) ^ s * (Real.exp 1) ^ s) := by ring
          _ = 2 * (2 * Real.exp 1 * σ_sq * (s : ℝ)) ^ s := by
              rw [← mul_pow]; congr 2; ring

/-! ## 4. Progression average identities (`ν₀[L_d f] = (c₁/c₀) ν₁[f]` and Cauchy–Schwarz) -/

/-- Exact ratio identity `\eqref{eq:ratio}`: `∫ L_d f dν_0 = (c₁ / c₀) ∫ f dν_1`. -/
lemma progAvg_zero_mul_Lval_eq (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) {c0 c1 X : ℝ}
    (hc0 : c0 ≠ 0) (hc1 : c1 ≠ 0) (hX : X ≠ 0) (Lval : ℤ → ℝ) (f : ℤ → ℝ) :
    progAvg N₀ κ a Φ (c0 * X) X Lval 0 (fun d => Lval d * f d) =
      (c1 / c0) * progAvg N₀ κ a Φ (c1 * X) X Lval 1 f := by
  unfold progAvg
  simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, mul_one]
  have hscalar : (c0 * X)⁻¹ = (c1 / c0) * (c1 * X)⁻¹ := by
    field_simp [hc0, hc1, hX]
  rw [hscalar, mul_assoc]
  congr 1; congr 1
  apply Finset.sum_congr rfl; intro d _; ring

/-- Finite-sum Cauchy–Schwarz for `progAvg ... 0`:
`(∫ f g dν₀)² ≤ (∫ f² dν₀) * (∫ g² dν₀)`. -/
lemma progAvg_zero_cauchy_schwarz (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) {M X : ℝ}
    (hM : 0 < M) (Lval : ℤ → ℝ) (f g : ℤ → ℝ) :
    (progAvg N₀ κ a Φ M X Lval 0 (fun d => f d * g d)) ^ 2 ≤
      progAvg N₀ κ a Φ M X Lval 0 (fun d => (f d) ^ 2) *
      progAvg N₀ κ a Φ M X Lval 0 (fun d => (g d) ^ 2) := by
  unfold progAvg
  simp only [↓reduceIte, mul_one]
  let w : ℤ → ℝ := fun d => Φ.Φ ((κ : ℝ) * (d : ℝ) / X)
  have hw_nn : ∀ d : ℤ, 0 ≤ w d := fun d => Φ.nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (coprimeProgFinset N₀ κ a X)
    (fun d => Real.sqrt (w d) * f d) (fun d => Real.sqrt (w d) * g d)
  have hL : ∑ d ∈ coprimeProgFinset N₀ κ a X,
      (Real.sqrt (w d) * f d) * (Real.sqrt (w d) * g d) =
      ∑ d ∈ coprimeProgFinset N₀ κ a X, w d * (f d * g d) := by
    apply Finset.sum_congr rfl; intro d _
    have hsq : Real.sqrt (w d) * Real.sqrt (w d) = w d := Real.mul_self_sqrt (hw_nn d)
    calc (Real.sqrt (w d) * f d) * (Real.sqrt (w d) * g d)
        = (Real.sqrt (w d) * Real.sqrt (w d)) * (f d * g d) := by ring
      _ = w d * (f d * g d) := by rw [hsq]
  have hR1 : ∑ d ∈ coprimeProgFinset N₀ κ a X, (Real.sqrt (w d) * f d) ^ 2 =
      ∑ d ∈ coprimeProgFinset N₀ κ a X, w d * (f d) ^ 2 := by
    apply Finset.sum_congr rfl; intro d _
    rw [mul_pow, Real.sq_sqrt (hw_nn d)]
  have hR2 : ∑ d ∈ coprimeProgFinset N₀ κ a X, (Real.sqrt (w d) * g d) ^ 2 =
      ∑ d ∈ coprimeProgFinset N₀ κ a X, w d * (g d) ^ 2 := by
    apply Finset.sum_congr rfl; intro d _
    rw [mul_pow, Real.sq_sqrt (hw_nn d)]
  rw [hL, hR1, hR2] at hcs
  rw [mul_pow]
  have heq : M⁻¹ * (∑ d ∈ coprimeProgFinset N₀ κ a X, w d * (f d) ^ 2) *
      (M⁻¹ * (∑ d ∈ coprimeProgFinset N₀ κ a X, w d * (g d) ^ 2)) =
      (M⁻¹) ^ 2 * ((∑ d ∈ coprimeProgFinset N₀ κ a X, w d * (f d) ^ 2) *
        (∑ d ∈ coprimeProgFinset N₀ κ a X, w d * (g d) ^ 2)) := by ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)

end ShaTwistTails.Proofs
