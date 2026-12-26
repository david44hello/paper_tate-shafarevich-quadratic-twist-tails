/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.Arithmetic
public import ShaTwistTails.Proofs.PsiCalculus
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Section 6.3 arithmetic & invariance lemmas for fixed twists `E_{d₀}`

Proves:
1. `canonicalSmoothWeight`: explicit smooth bump `Φ : SmoothWeight` from `ContDiffBump`;
2. `kroneckerNat_modEq`: periodicity of `kroneckerNat · N` modulo `Nat.lcm 8 N`;
3. `fundamentalDiscr_decompose`: every fundamental discriminant `d` splits as `d = d₀ * d'` with
   `d₀ ∈ badDiscFactors B`, `d₀ ≠ 0`, `d'` fundamental discriminant coprime to `B`, `d' ≡ 1 [ZMOD 4]`,
   and `D_sum E B d = D_sum (E.twistCurve d₀ hd₀) B d'`;
4. `twist_galoisDensity_eq`: `(E.twistCurve d₀ hd₀).galoisDensity c = E.galoisDensity c` for all
   `d₀ ≠ 0` and `c : ℕ` (hence invariance of `Psi`, `PsiDeriv`, `PsiDeriv2`, `muLambda`, `sigmaLambda`);
5. `twist_ap_sq_eq`: `((E.twistCurve d₀ hd₀).ap p)² = (E.ap p)²` for all `p ∉ B` (`p ∤ 6 (4A³+27B²)`
   and `p ∤ d₀`);
6. `twist_primes_input`: constructs `PrimeSumCitedInput (E.twistCurve d₀ hd₀) B` from
   `PrimeSumCitedInput E B`.
-/

@[expose] public section

open scoped ContDiff BigOperators Classical
open Polynomial

namespace ShaTwistTails.Proofs

/-! ## 1. Explicit smooth bump `SmoothWeight` -/

/-- Explicit smooth compactly supported weight `Φ` with `0 ≤ Φ`, `supp Φ ⊆ [1/2, 5/2]`,
and `Φ = 1` on `[1, 2]`, constructed from Mathlib's `ContDiffBump`. -/
noncomputable def canonicalSmoothWeight : SmoothWeight :=
  let f : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  { Φ := f
    smooth := f.contDiff
    nonneg := fun t => f.nonneg' t
    supp_subset := fun t ht => by
      apply f.zero_of_le_dist
      rw [Real.dist_eq]
      by_contra hlt; push Not at hlt
      have habs := abs_lt.mp hlt
      exact ht ⟨by linarith, by linarith⟩
    eq_one_on := fun t ht => by
      apply f.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩ }

/-! ## 2. Periodicity of `kroneckerNat · N` modulo `Nat.lcm 8 N` -/

lemma kroneckerTwo_modEq {d₁ d₂ : ℤ} (h8 : d₁ ≡ d₂ [ZMOD 8]) :
    kroneckerTwo d₁ = kroneckerTwo d₂ := by
  have hrem8 : d₁ % 8 = d₂ % 8 := h8
  have hrem2 : d₁ % 2 = d₂ % 2 := by omega
  unfold kroneckerTwo
  rw [hrem2, hrem8]

lemma kroneckerNat_modEq {N : ℕ} {d₁ d₂ : ℤ} (hmod : d₁ ≡ d₂ [ZMOD (Nat.lcm 8 N : ℤ)]) :
    kroneckerNat d₁ N = kroneckerNat d₂ N := by
  unfold kroneckerNat
  split_ifs with h0
  · rfl
  · dsimp only
    have h8 : d₁ ≡ d₂ [ZMOD 8] :=
      Int.ModEq.of_dvd (by exact_mod_cast Nat.dvd_lcm_left 8 N : (8 : ℤ) ∣ (Nat.lcm 8 N : ℤ)) hmod
    have hm_dvd : N / 2 ^ padicValNat 2 N ∣ N := Nat.div_dvd_of_dvd pow_padicValNat_dvd
    have hm_mod : d₁ ≡ d₂ [ZMOD ((N / 2 ^ padicValNat 2 N : ℕ) : ℤ)] :=
      Int.ModEq.of_dvd (by exact_mod_cast (hm_dvd.trans (Nat.dvd_lcm_right 8 N))) hmod
    rw [kroneckerTwo_modEq h8, jacobiSym.mod_left' hm_mod]

/-! ## 3. Fundamental discriminant decomposition `d = d₀ * d'` -/

lemma finset_prod_odd {S : Finset ℕ} (hS : ∀ p ∈ S, Odd p) : Odd (∏ p ∈ S, p) := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.prod_insert has]
      exact (hS a (Finset.mem_insert_self a s)).mul
        (ih fun p hp => hS p (Finset.mem_insert_of_mem hp))

lemma finset_prod_primes_squarefree {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.prod_insert has]
      have ha : a.Prime := hS a (Finset.mem_insert_self a s)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
        apply Nat.Coprime.prod_right; intro p hp
        have hpr : p.Prime := hS p (Finset.mem_insert_of_mem hp)
        have hne : a ≠ p := fun h => has (h ▸ hp)
        exact (Nat.coprime_primes ha hpr).mpr hne
      exact (Nat.squarefree_mul hcop).mpr ⟨ha.squarefree, ih fun p hp => hS p (Finset.mem_insert_of_mem hp)⟩

lemma finset_prod_primes_primeFactors {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.prod_insert has]
      have ha : a.Prime := hS a (Finset.mem_insert_self a s)
      have hs_pos : ∏ p ∈ s, p ≠ 0 :=
        (Finset.prod_pos fun p hp => (hS p (Finset.mem_insert_of_mem hp)).pos).ne'
      rw [Nat.primeFactors_mul ha.ne_zero hs_pos, ha.primeFactors,
        ih fun p hp => hS p (Finset.mem_insert_of_mem hp), Finset.singleton_union]

/-- Every fundamental discriminant `d` splits as `d = d₀ * d'` with `d₀ ∈ badDiscFactors B`,
`d₀ ≠ 0`, `Int.IsFundamentalDiscr d'`, `d' ≡ 1 [ZMOD 4]`, `∀ p ∈ B, ¬ p ∣ d'.natAbs`,
and `D_sum E B d = D_sum (E.twistCurve d₀ hd₀) B d'`. -/
theorem fundamentalDiscr_decompose (E : ShortEllipticCurve) {B : Finset ℕ}
    (hB_prime : ∀ p ∈ B, p.Prime) (h2B : 2 ∈ B)
    {d : ℤ} (hd : Int.IsFundamentalDiscr d) :
    ∃ (d₀ d' : ℤ) (hd₀ : d₀ ≠ 0),
      d = d₀ * d' ∧
      d₀ ∈ badDiscFactors B ∧
      Int.IsFundamentalDiscr d' ∧
      d' ≡ 1 [ZMOD 4] ∧
      (∀ p ∈ B, ¬ p ∣ d'.natAbs) ∧
      D_sum E B d = D_sum (E.twistCurve d₀ hd₀) B d' := by
  have hd_ne : d ≠ 0 := hd.ne_zero
  let S_good : Finset ℕ := d.natAbs.primeFactors \ B
  let q : ℕ := ∏ p ∈ S_good, p
  have hS_props : ∀ p ∈ S_good, p.Prime ∧ Odd p ∧ p ∉ B ∧ p ∣ d.natAbs := by
    intro p hp
    have h1 := Finset.mem_sdiff.mp hp
    have h2 := Nat.mem_primeFactors.mp h1.1
    have hne2 : p ≠ 2 := fun h => h1.2 (h ▸ h2B)
    exact ⟨h2.1, h2.1.odd_of_ne_two hne2, h1.2, h2.2.1⟩
  have hq_pos : 0 < q := Finset.prod_pos fun p hp => (hS_props p hp).1.pos
  have hq_odd : Odd q := finset_prod_odd fun p hp => (hS_props p hp).2.1
  have hq_sqf : Squarefree q := finset_prod_primes_squarefree fun p hp => (hS_props p hp).1
  have hq_pf : q.primeFactors = S_good := finset_prod_primes_primeFactors fun p hp => (hS_props p hp).1
  have hq_dvd : q ∣ d.natAbs :=
    Finset.prod_primes_dvd d.natAbs (fun p hp => (hS_props p hp).1.prime) (fun p hp => (hS_props p hp).2.2.2)
  let d' : ℤ := if q % 4 = 1 then (q : ℤ) else -(q : ℤ)
  have hd'_natAbs : d'.natAbs = q := by
    dsimp only [d']; split_ifs <;> simp
  have hd'_mod4 : d' ≡ 1 [ZMOD 4] := by
    rcases hq_odd with ⟨k, hk⟩
    dsimp only [d']
    change (if q % 4 = 1 then (q : ℤ) else -(q : ℤ)) % 4 = 1 % 4
    split_ifs with h1 <;> omega
  have hd'_rem4 : d' % 4 = 1 := by simpa [Int.ModEq] using hd'_mod4
  have hd'_sqf : Squarefree d' := by
    intro u hu
    have hu_nat : u.natAbs * u.natAbs ∣ q := by
      rw [← hd'_natAbs, ← Int.natAbs_mul]
      exact Int.natAbs_dvd_natAbs.mpr hu
    have hunit : IsUnit u.natAbs := hq_sqf u.natAbs hu_nat
    have h1 : u.natAbs = 1 := Nat.isUnit_iff.mp hunit
    exact Int.isUnit_iff_natAbs_eq.mpr h1
  have hd'_fund : Int.IsFundamentalDiscr d' := by
    have hform : d' = 4 * (d' / 4) + 1 := by omega
    rw [hform, Int.isFundamentalDiscr_four_mul_add_one, ← hform]
    exact hd'_sqf
  have hd'_dvd : d' ∣ d := by
    have h1 : (q : ℤ) ∣ d := Int.natCast_dvd.mpr hq_dvd
    dsimp only [d']; split_ifs
    · exact h1
    · exact neg_dvd.mpr h1
  let d₀ : ℤ := d / d'
  have hd_eq : d = d₀ * d' := (Int.ediv_mul_cancel hd'_dvd).symm
  have hd₀_ne : d₀ ≠ 0 := by intro h0; rw [h0, zero_mul] at hd_eq; exact hd_ne hd_eq
  -- Prove Int.IsFundamentalDiscr d₀
  have hd₀_fund : Int.IsFundamentalDiscr d₀ := by
    rw [Int.isFundamentalDiscr_def] at hd ⊢
    refine ⟨?_, ?_, ?_⟩
    · have hmod : d₀ % 4 = d % 4 := by
        have h1 : d % 4 = ((d₀ % 4) * (d' % 4)) % 4 := by rw [hd_eq, Int.mul_emod]
        rw [hd'_rem4, mul_one, Int.emod_emod] at h1
        exact h1.symm
      rw [hmod]; exact hd.1
    · intro x hx
      have hd4 : d = 4 * (x * d') := by rw [hd_eq, hx]; ring
      obtain ⟨hnd4, hne1⟩ := hd.2.1 (x * d') hd4
      refine ⟨fun h4x => hnd4 (dvd_mul_of_dvd_left h4x d'), ?_⟩
      have hmod : (x * d') % 4 = x % 4 := by
        rw [Int.mul_emod, hd'_rem4, mul_one, Int.emod_emod]
      rwa [← hmod]
    · intro p hp hodd hp2
      exact hd.2.2 p hp hodd (hd_eq.symm ▸ dvd_mul_of_dvd_left hp2 d')
  -- Every prime factor of d₀.natAbs lies in B!
  have hd₀_pf : ∀ p ∈ d₀.natAbs.primeFactors, p ∈ B := by
    intro p hp
    have hpr : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hpd0 : p ∣ d₀.natAbs := (Nat.mem_primeFactors.mp hp).2.1
    have hpd : p ∣ d.natAbs := by
      have : d.natAbs = d₀.natAbs * d'.natAbs := by rw [hd_eq, Int.natAbs_mul]
      rw [this]; exact dvd_mul_of_dvd_left hpd0 _
    by_contra hpB
    have hp_Sg : p ∈ S_good := Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpd, Int.natAbs_ne_zero.mpr hd_ne⟩, hpB⟩
    have hp_q : p ∣ q := Finset.dvd_prod_of_mem _ hp_Sg
    have hp2_d : (p : ℤ) ^ 2 ∣ d := by
      rw [hd_eq, sq]
      have h1 : (p : ℤ) ∣ d₀ := Int.natCast_dvd.mpr hpd0
      have h2 : (p : ℤ) ∣ d' := by
        have hq' : (p : ℤ) ∣ (q : ℤ) := by exact_mod_cast hp_q
        dsimp only [d']; split_ifs; exact hq'; exact dvd_neg.mpr hq'
      exact mul_dvd_mul h1 h2
    exact hd.2.2 p hpr (hS_props p hp_Sg).2.1 hp2_d
  -- Bound |d₀| ≤ 8 * ∏ p ∈ B, p so d₀ ∈ badDiscFactors B
  have hd₀_mem : d₀ ∈ badDiscFactors B := by
    unfold badDiscFactors
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_Icc.mpr ?_, hd₀_fund, hd₀_pf⟩
    -- Write d₀.natAbs = 2^v * m with v ≤ 3 and m odd squarefree dividing ∏ p ∈ B, p
    have hd0_nat_pos : 0 < d₀.natAbs := Int.natAbs_pos.mpr hd₀_ne
    let v : ℕ := padicValNat 2 d₀.natAbs
    let m : ℕ := d₀.natAbs / 2 ^ v
    have h2v_dvd : 2 ^ v ∣ d₀.natAbs := pow_padicValNat_dvd
    have hdecomp : d₀.natAbs = 2 ^ v * m := (Nat.mul_div_cancel' h2v_dvd).symm
    have hv_le3 : v ≤ 3 := by
      by_contra hgt; push Not at hgt
      have h16_nat : 16 ∣ d₀.natAbs :=
        dvd_trans (show 16 ∣ 2 ^ v from by
          have : (16 : ℕ) = 2 ^ 4 := by norm_num
          rw [this]; exact Nat.pow_dvd_pow 2 hgt) h2v_dvd
      have h16 : (16 : ℤ) ∣ d₀ := Int.natCast_dvd.mpr h16_nat
      obtain ⟨k, hk⟩ := h16
      have hd04 : d₀ = 4 * (4 * k) := by rw [hk]; ring
      exact (hd₀_fund.2.1 (4 * k) hd04).1 (dvd_mul_right 4 k)
    have hm_dvd : m ∣ ∏ p ∈ B, p := by
      have hm_pos : 0 < m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
        rw [hm0, mul_zero] at hdecomp
        exact hd0_nat_pos.ne' hdecomp
      have hm_odd : ¬ 2 ∣ m := by
        intro h2m
        have hpow_succ : 2 ^ (v + 1) ∣ d₀.natAbs := by
          rw [hdecomp, pow_succ]; exact mul_dvd_mul_left (2 ^ v) h2m
        have hle := (padicValNat_dvd_iff_le hd0_nat_pos.ne').mp hpow_succ
        dsimp only [v] at hle; omega
      have hm_sqf : Squarefree m := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hp2
        have hne2 : p ≠ 2 := fun h => hm_odd (h ▸ dvd_trans (dvd_mul_right p p) hp2)
        have hodd : Odd p := hp.odd_of_ne_two hne2
        have hp2_d0 : (p : ℤ) ^ 2 ∣ d₀ := by
          have : p ^ 2 ∣ d₀.natAbs := by
            rw [hdecomp, sq]; exact dvd_mul_of_dvd_right hp2 _
          simpa using Int.natCast_dvd.mpr this
        exact hd₀_fund.2.2 p hp hodd hp2_d0
      have hm_eq_prod : ∏ p ∈ m.primeFactors, p = m :=
        Nat.prod_primeFactors_of_squarefree hm_sqf
      rw [← hm_eq_prod]
      have hsub : m.primeFactors ⊆ B := by
        intro p hp
        have hpr := (Nat.mem_primeFactors.mp hp).1
        have hpm := (Nat.mem_primeFactors.mp hp).2.1
        exact hd₀_pf p (Nat.mem_primeFactors.mpr ⟨hpr, by rw [hdecomp]; exact dvd_mul_of_dvd_right hpm _, hd0_nat_pos.ne'⟩)
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have hprodB_pos : 0 < ∏ p ∈ B, p := Finset.prod_pos fun p hp => (hB_prime p hp).pos
    have hm_le : m ≤ ∏ p ∈ B, p := Nat.le_of_dvd hprodB_pos hm_dvd
    have h2v_le : 2 ^ v ≤ 8 := by
      have : 2 ^ v ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hv_le3
      simpa using this
    have hnat_le : d₀.natAbs ≤ 8 * ∏ p ∈ B, p := by
      rw [hdecomp]; exact Nat.mul_le_mul h2v_le hm_le
    have habs_le : |d₀| ≤ 8 * ∏ p ∈ B, (p : ℤ) := by
      have h1 : (d₀.natAbs : ℤ) = |d₀| := Int.natCast_natAbs d₀
      have h2 : ((8 * ∏ p ∈ B, p : ℕ) : ℤ) = 8 * ∏ p ∈ B, (p : ℤ) := by push_cast; rfl
      rw [← h1, ← h2]; exact_mod_cast hnat_le
    exact abs_le.mp habs_le
  -- Coprimality of d' to B
  have hd'_copB : ∀ p ∈ B, ¬ p ∣ d'.natAbs := by
    intro p hpB hpd'
    rw [hd'_natAbs] at hpd'
    have hmem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hB_prime p hpB, hpd', hq_pos.ne'⟩
    rw [hq_pf] at hmem
    exact (Finset.mem_sdiff.mp hmem).2 hpB
  -- D_sum E B d = D_sum (E.twistCurve d₀ hd₀_ne) B d'
  have hD_eq : D_sum E B d = D_sum (E.twistCurve d₀ hd₀_ne) B d' := by
    unfold D_sum
    have hpf_eq : d'.natAbs.primeFactors \ B = d.natAbs.primeFactors \ B := by
      rw [hd'_natAbs, hq_pf]
      ext p; simp only [S_good, Finset.mem_sdiff]; tauto
    rw [hpf_eq]
    apply Finset.sum_congr rfl; intro p hp
    have hpr : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).1
    have hpB : p ∉ B := (Finset.mem_sdiff.mp hp).2
    have hndvd : ¬ p ∣ d₀.natAbs := fun h => hpB (hd₀_pf p (Nat.mem_primeFactors.mpr ⟨hpr, h, Int.natAbs_ne_zero.mpr hd₀_ne⟩))
    rw [twist_cp_eq E hd₀_ne hpr hndvd]
  exact ⟨d₀, d', hd₀_ne, hd_eq, hd₀_mem, hd'_fund, hd'_mod4, hd'_copB, hD_eq⟩

/-! ## 4. Invariance of `galoisDensity` under quadratic twist `E_{d₀}` -/

/-- For any nonzero `d₀ : ℤ` and any `c : ℕ`, the Galois splitting density `δ_c` of
`E_{d₀}` equals that of `E`. -/
theorem twist_galoisDensity_eq (E : ShortEllipticCurve) {d₀ : ℤ} (hd₀ : d₀ ≠ 0) (c : ℕ) :
    (E.twistCurve d₀ hd₀).galoisDensity c = E.galoisDensity c := by
  let E' := E.twistCurve d₀ hd₀
  let L := E.cubicPoly.SplittingField
  let d₀q : ℚ := (d₀ : ℚ)
  have hd₀q : d₀q ≠ 0 := Int.cast_ne_zero.mpr hd₀
  have hd₀L : (algebraMap ℚ L) d₀q ≠ 0 := (map_ne_zero (algebraMap ℚ L)).mpr hd₀q
  -- Key root equivalence in L: r is a root of f ↔ d₀ * r is a root of f'
  have hfeval : ∀ x : L,
      Polynomial.aeval (algebraMap ℚ L d₀q * x) E'.cubicPoly =
        (algebraMap ℚ L d₀q) ^ 3 * Polynomial.aeval x E.cubicPoly := by
    intro x
    simp only [E', ShortEllipticCurve.twistCurve, ShortEllipticCurve.cubicPoly,
      map_add, map_mul, map_pow, aeval_X, aeval_C, Int.cast_mul, Int.cast_pow,
      map_intCast]
    dsimp only [d₀q]
    have h1 : ((d₀ : ℚ) : L) = algebraMap ℚ L (d₀ : ℚ) := rfl
    simp only [map_intCast]
    ring
  have hfeval_inv : ∀ y : L,
      Polynomial.aeval ((algebraMap ℚ L d₀q)⁻¹ * y) E.cubicPoly =
        ((algebraMap ℚ L d₀q)⁻¹) ^ 3 * Polynomial.aeval y E'.cubicPoly := by
    intro y
    have h := hfeval ((algebraMap ℚ L d₀q)⁻¹ * y)
    rw [mul_inv_cancel_left₀ hd₀L] at h
    have h3 : (algebraMap ℚ L d₀q) ^ 3 ≠ 0 := pow_ne_zero 3 hd₀L
    calc Polynomial.aeval ((algebraMap ℚ L d₀q)⁻¹ * y) E.cubicPoly
        = ((algebraMap ℚ L d₀q)⁻¹) ^ 3 * ((algebraMap ℚ L d₀q) ^ 3 *
            Polynomial.aeval ((algebraMap ℚ L d₀q)⁻¹ * y) E.cubicPoly) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hd₀L, one_pow, one_mul]
      _ = ((algebraMap ℚ L d₀q)⁻¹) ^ 3 * Polynomial.aeval y E'.cubicPoly := by rw [← h]
  have hf_ne : E.cubicPoly ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    have h3 : E.cubicPoly.natDegree = 3 := by
      unfold ShortEllipticCurve.cubicPoly
      have hlt : (C (E.A : ℚ) * X + C (E.B : ℚ)).natDegree < (X ^ 3 : Polynomial ℚ).natDegree := by
        rw [natDegree_X_pow]
        calc _ ≤ max (C (E.A : ℚ) * X).natDegree (C (E.B : ℚ)).natDegree := natDegree_add_le _ _
          _ ≤ max 1 0 := max_le_max (by calc _ ≤ (C (E.A : ℚ)).natDegree + X.natDegree := natDegree_mul_le
              _ = 1 := by simp) (by simp)
          _ < 3 := by norm_num
      rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
    rw [h3] at hdeg; simp at hdeg
  have hf'_ne : E'.cubicPoly ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    have h3 : E'.cubicPoly.natDegree = 3 := by
      unfold ShortEllipticCurve.cubicPoly
      have hlt : (C (E'.A : ℚ) * X + C (E'.B : ℚ)).natDegree < (X ^ 3 : Polynomial ℚ).natDegree := by
        rw [natDegree_X_pow]
        calc _ ≤ max (C (E'.A : ℚ) * X).natDegree (C (E'.B : ℚ)).natDegree := natDegree_add_le _ _
          _ ≤ max 1 0 := max_le_max (by calc _ ≤ (C (E'.A : ℚ)).natDegree + X.natDegree := natDegree_mul_le
              _ = 1 := by simp) (by simp)
          _ < 3 := by norm_num
      rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
    rw [h3] at hdeg; simp at hdeg
  -- Show L is a splitting field of E'.cubicPoly over ℚ!
  have hL_splits_f : (E.cubicPoly.map (algebraMap ℚ L)).Splits :=
    Polynomial.SplittingField.splits E.cubicPoly
  have hL_splits_f' : (E'.cubicPoly.map (algebraMap ℚ L)).Splits := by
    -- Express E'.cubicPoly.map (algebraMap ℚ L) as C d₀^3 * (E.cubicPoly.map ...).comp (C d₀⁻¹ * X)
    have hpoly_eq : E'.cubicPoly.map (algebraMap ℚ L) =
        C ((algebraMap ℚ L d₀q) ^ 3) *
          (E.cubicPoly.map (algebraMap ℚ L)).comp (C ((algebraMap ℚ L d₀q)⁻¹) * X) := by
      simp only [E', ShortEllipticCurve.twistCurve, ShortEllipticCurve.cubicPoly,
        Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
        Int.cast_mul, Int.cast_pow, map_mul, map_pow]
      dsimp only [d₀q]
      have hinv1 : (algebraMap ℚ L (d₀ : ℚ)) ^ 3 * ((algebraMap ℚ L (d₀ : ℚ))⁻¹) ^ 3 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hd₀L, one_pow]
      have hinv2 : (algebraMap ℚ L (d₀ : ℚ)) ^ 3 * (algebraMap ℚ L (d₀ : ℚ))⁻¹ =
          (algebraMap ℚ L (d₀ : ℚ)) ^ 2 := by
        rw [pow_succ, mul_assoc, mul_inv_cancel₀ hd₀L, mul_one]
      rw [mul_pow, mul_add, mul_add, ← mul_assoc]
      simp only [← C_pow, ← C_mul]
      rw [hinv1, map_one, one_mul]
      congr 1
      · congr 1
        have : C ((algebraMap ℚ L (d₀ : ℚ)) ^ 3) * (C ((algebraMap ℚ L) (E.A : ℚ)) * (C ((algebraMap ℚ L (d₀ : ℚ))⁻¹) * X)) =
            C ((algebraMap ℚ L (d₀ : ℚ)) ^ 3 * (algebraMap ℚ L (d₀ : ℚ))⁻¹ * (algebraMap ℚ L) (E.A : ℚ)) * X := by
          rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]; congr 2; ring
        rw [this, hinv2]
    rw [hpoly_eq]
    -- Since E.cubicPoly.map splits, it is a product of linear factors, hence its comp by c*X also splits!
    have hcomp_splits : ((E.cubicPoly.map (algebraMap ℚ L)).comp (C ((algebraMap ℚ L d₀q)⁻¹) * X)).Splits := by
      rw [Polynomial.splits_iff_exists_multiset] at hL_splits_f ⊢
      obtain ⟨s, hs⟩ := hL_splits_f
      refine ⟨s.map (fun r => algebraMap ℚ L d₀q * r), ?_⟩
      have hlc : (E.cubicPoly.map (algebraMap ℚ L)).leadingCoeff = 1 := by
        have hmon : E.cubicPoly.Monic := by
          unfold ShortEllipticCurve.cubicPoly
          have hlt : (C (E.A : ℚ) * X + C (E.B : ℚ)).natDegree < (X ^ 3 : Polynomial ℚ).natDegree := by
            rw [natDegree_X_pow]
            calc _ ≤ max (C (E.A : ℚ) * X).natDegree (C (E.B : ℚ)).natDegree := natDegree_add_le _ _
              _ ≤ max 1 0 := max_le_max (by calc _ ≤ (C (E.A : ℚ)).natDegree + X.natDegree := natDegree_mul_le
                  _ = 1 := by simp) (by simp)
              _ < 3 := by norm_num
          rw [add_assoc]; exact (monic_X_pow 3).add_of_left (Polynomial.degree_lt_degree hlt)
        exact (hmon.map (algebraMap ℚ L)).leadingCoeff
      have hs_card : s.card = 3 := by
        have hdeg := congrArg Polynomial.natDegree hs
        rw [hlc, map_one, one_mul, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card] at hdeg
        have h3 : (E.cubicPoly.map (algebraMap ℚ L)).natDegree = 3 := by
          rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ L).injective]
          unfold ShortEllipticCurve.cubicPoly
          have hlt : (C (E.A : ℚ) * X + C (E.B : ℚ)).natDegree < (X ^ 3 : Polynomial ℚ).natDegree := by
            rw [natDegree_X_pow]
            calc _ ≤ max (C (E.A : ℚ) * X).natDegree (C (E.B : ℚ)).natDegree := natDegree_add_le _ _
              _ ≤ max 1 0 := max_le_max (by calc _ ≤ (C (E.A : ℚ)).natDegree + X.natDegree := natDegree_mul_le
                  _ = 1 := by simp) (by simp)
              _ < 3 := by norm_num
          rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
        omega
      rw [hs, hlc, map_one, one_mul, Polynomial.multiset_prod_comp, Multiset.map_map]
      have hfactor : ∀ r : L, (X - C r).comp (C ((algebraMap ℚ L d₀q)⁻¹) * X) =
          C ((algebraMap ℚ L d₀q)⁻¹) * (X - C (algebraMap ℚ L d₀q * r)) := by
        intro r
        simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub, ← C_mul,
          inv_mul_cancel_left₀ hd₀L]
      have hprod_eq : (s.map ((fun p : Polynomial L => p.comp (C ((algebraMap ℚ L d₀q)⁻¹) * X)) ∘ fun x => X - C x)).prod =
          C (((algebraMap ℚ L d₀q)⁻¹) ^ s.card) *
            ((s.map fun r => algebraMap ℚ L d₀q * r).map fun r => X - C r).prod := by
        simp_rw [Function.comp_def, hfactor, Multiset.map_map, Function.comp_def]
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, ← C_pow]
      rw [hprod_eq]
      have hlc2 : (C (((algebraMap ℚ L d₀q)⁻¹) ^ s.card) *
            ((s.map fun r => algebraMap ℚ L d₀q * r).map fun r => X - C r).prod).leadingCoeff =
          ((algebraMap ℚ L d₀q)⁻¹) ^ s.card := by
        have hmon : (((s.map fun r => algebraMap ℚ L d₀q * r).map fun r => X - C r).prod).Monic :=
          Polynomial.monic_multiset_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one]
      rw [hlc2]
    exact (Polynomial.Splits.C _).mul hcomp_splits
  have hL_adjoin : Algebra.adjoin ℚ (E'.cubicPoly.rootSet L) = ⊤ := by
    have htop := Polynomial.SplittingField.adjoin_rootSet (f := E.cubicPoly)
    rw [eq_top_iff, ← htop, Algebra.adjoin_le_iff]
    intro r hr
    have hre : Polynomial.aeval r E.cubicPoly = 0 := (Polynomial.mem_rootSet_of_ne hf_ne).mp hr
    have hrm : algebraMap ℚ L d₀q * r ∈ E'.cubicPoly.rootSet L := by
      rw [Polynomial.mem_rootSet_of_ne hf'_ne, hfeval, hre, mul_zero]
    have hmem1 : algebraMap ℚ L d₀q * r ∈ Algebra.adjoin ℚ (E'.cubicPoly.rootSet L) :=
      Algebra.subset_adjoin hrm
    have hinv_mem : algebraMap ℚ L d₀q⁻¹ ∈ Algebra.adjoin ℚ (E'.cubicPoly.rootSet L) :=
      Subalgebra.algebraMap_mem _ d₀q⁻¹
    have hmul := Subalgebra.mul_mem _ hinv_mem hmem1
    have heq : algebraMap ℚ L d₀q⁻¹ * (algebraMap ℚ L d₀q * r) = r := by
      rw [map_inv₀, inv_mul_cancel_left₀ hd₀L]
    rwa [heq] at hmul
  haveI : Polynomial.IsSplittingField ℚ L E'.cubicPoly := ⟨hL_splits_f', hL_adjoin⟩
  -- Construct AlgEquiv φ : L ≃ₐ[ℚ] E'.cubicPoly.SplittingField
  let φ : L ≃ₐ[ℚ] E'.cubicPoly.SplittingField := Polynomial.IsSplittingField.algEquiv L E'.cubicPoly
  -- Group equiv on Galois groups: σ ↦ φ ∘ σ ∘ φ⁻¹
  let eGal : E.cubicPoly.Gal ≃ E'.cubicPoly.Gal :=
    { toFun := fun σ => (φ.symm.trans σ).trans φ
      invFun := fun τ => (φ.trans τ).trans φ.symm
      left_inv := fun σ => by ext x; change φ.symm (φ (σ (φ.symm (φ x)))) = σ x; simp
      right_inv := fun τ => by ext x; change φ (φ.symm (τ (φ (φ.symm x)))) = τ x; simp }
  -- Root-set bijection r ↦ φ (d₀ * r) intertwined with eGal
  let eRoot : E.cubicPoly.rootSet L ≃ E'.cubicPoly.rootSet E'.cubicPoly.SplittingField :=
    { toFun := fun ⟨r, hr⟩ => ⟨φ (algebraMap ℚ L d₀q * r), by
        rw [Polynomial.mem_rootSet_of_ne hf'_ne]
        have hre : Polynomial.aeval r E.cubicPoly = 0 := (Polynomial.mem_rootSet_of_ne hf_ne).mp hr
        have h1 : Polynomial.aeval (algebraMap ℚ L d₀q * r) E'.cubicPoly = 0 := by rw [hfeval, hre, mul_zero]
        have h2 : Polynomial.aeval (φ (algebraMap ℚ L d₀q * r)) E'.cubicPoly =
            φ (Polynomial.aeval (algebraMap ℚ L d₀q * r) E'.cubicPoly) :=
          Polynomial.aeval_algHom_apply φ.toAlgHom _ _
        rw [h2, h1, map_zero]⟩
      invFun := fun ⟨y, hy⟩ => ⟨(algebraMap ℚ L d₀q)⁻¹ * φ.symm y, by
        rw [Polynomial.mem_rootSet_of_ne hf_ne, hfeval_inv]
        have hye : Polynomial.aeval y E'.cubicPoly = 0 := (Polynomial.mem_rootSet_of_ne hf'_ne).mp hy
        have h1 : Polynomial.aeval (φ.symm y) E'.cubicPoly =
            φ.symm (Polynomial.aeval y E'.cubicPoly) :=
          Polynomial.aeval_algHom_apply φ.symm.toAlgHom _ _
        rw [h1, hye, map_zero, mul_zero]⟩
      left_inv := fun ⟨r, _⟩ => by
        apply Subtype.ext; dsimp only
        rw [AlgEquiv.symm_apply_apply, inv_mul_cancel_left₀ hd₀L]
      right_inv := fun ⟨y, _⟩ => by
        apply Subtype.ext; dsimp only
        rw [mul_inv_cancel_left₀ hd₀L, AlgEquiv.apply_symm_apply] }
  -- Intertwining: (eGal σ) • (eRoot r) = eRoot (σ • r)
  have hinter : ∀ (σ : E.cubicPoly.Gal) (r : E.cubicPoly.rootSet L),
      (eGal σ • eRoot r = eRoot r) ↔ (σ • r = r) := by
    intro σ ⟨r, hr⟩
    constructor
    · intro h
      have hv : (eGal σ • eRoot ⟨r, hr⟩).1 = (eRoot ⟨r, hr⟩).1 := congrArg Subtype.val h
      change φ (σ (φ.symm (φ (algebraMap ℚ L d₀q * r)))) = φ (algebraMap ℚ L d₀q * r) at hv
      rw [AlgEquiv.symm_apply_apply] at hv
      have hv2 : σ (algebraMap ℚ L d₀q * r) = algebraMap ℚ L d₀q * r := φ.injective hv
      have hcomm : σ (algebraMap ℚ L d₀q) = algebraMap ℚ L d₀q := σ.commutes d₀q
      rw [map_mul, hcomm] at hv2
      exact Subtype.ext (mul_left_cancel₀ hd₀L hv2)
    · intro h
      have hv : σ r = r := congrArg Subtype.val h
      have hcomm : σ (algebraMap ℚ L d₀q) = algebraMap ℚ L d₀q := σ.commutes d₀q
      apply Subtype.ext
      change φ (σ (φ.symm (φ (algebraMap ℚ L d₀q * r)))) = φ (algebraMap ℚ L d₀q * r)
      rw [AlgEquiv.symm_apply_apply, map_mul, hcomm, hv]
  have hfix : ∀ σ : E.cubicPoly.Gal, E'.fixedRootCount (eGal σ) = E.fixedRootCount σ := by
    intro σ
    unfold ShortEllipticCurve.fixedRootCount
    have heq : { r : E.cubicPoly.rootSet L // σ • r = r } ≃
        { y : E'.cubicPoly.rootSet E'.cubicPoly.SplittingField // eGal σ • y = y } :=
      { toFun := fun ⟨r, hr⟩ => ⟨eRoot r, (hinter σ r).mpr hr⟩
        invFun := fun ⟨y, hy⟩ => ⟨eRoot.symm y, (hinter σ (eRoot.symm y)).mp (by simpa using hy)⟩
        left_inv := fun ⟨r, _⟩ => by ext; simp
        right_inv := fun ⟨y, _⟩ => by ext; simp }
    exact (Nat.card_congr heq).symm
  unfold ShortEllipticCurve.galoisDensity
  have hcard_gal : Nat.card E'.cubicPoly.Gal = Nat.card E.cubicPoly.Gal :=
    (Nat.card_congr eGal).symm
  have hcard_sub :
      Nat.card { τ : E'.cubicPoly.Gal // E'.fixedRootCount τ + 1 = c } =
      Nat.card { σ : E.cubicPoly.Gal // E.fixedRootCount σ + 1 = c } := by
    let eSub : { σ : E.cubicPoly.Gal // E.fixedRootCount σ + 1 = c } ≃
        { τ : E'.cubicPoly.Gal // E'.fixedRootCount τ + 1 = c } :=
      { toFun := fun ⟨σ, hσ⟩ => ⟨eGal σ, by rw [hfix σ]; exact hσ⟩
        invFun := fun ⟨τ, hτ⟩ => ⟨eGal.symm τ, by
          have := hfix (eGal.symm τ); rw [Equiv.apply_symm_apply] at this; linarith⟩
        left_inv := fun ⟨σ, _⟩ => by ext; simp
        right_inv := fun ⟨τ, _⟩ => by ext; simp }
    exact (Nat.card_congr eSub).symm
  rw [hcard_gal, hcard_sub]

lemma twist_Psi_eq (E : ShortEllipticCurve) {d₀ : ℤ} (hd₀ : d₀ ≠ 0) (lam u : ℝ) :
    Psi (E.twistCurve d₀ hd₀) lam u = Psi E lam u := by
  unfold Psi
  rw [twist_galoisDensity_eq E hd₀ 1, twist_galoisDensity_eq E hd₀ 2, twist_galoisDensity_eq E hd₀ 4]

lemma twist_PsiDeriv_eq (E : ShortEllipticCurve) {d₀ : ℤ} (hd₀ : d₀ ≠ 0) (lam u : ℝ) :
    PsiDeriv (E.twistCurve d₀ hd₀) lam u = PsiDeriv E lam u := by
  unfold PsiDeriv
  rw [twist_galoisDensity_eq E hd₀ 1, twist_galoisDensity_eq E hd₀ 2, twist_galoisDensity_eq E hd₀ 4]

lemma twist_muLambda_eq (E : ShortEllipticCurve) {d₀ : ℤ} (hd₀ : d₀ ≠ 0) (lam : ℝ) :
    muLambda (E.twistCurve d₀ hd₀) lam = muLambda E lam := by
  unfold muLambda
  rw [twist_galoisDensity_eq E hd₀ 1, twist_galoisDensity_eq E hd₀ 2, twist_galoisDensity_eq E hd₀ 4]

lemma twist_sigmaLambda_eq (E : ShortEllipticCurve) {d₀ : ℤ} (hd₀ : d₀ ≠ 0) (lam : ℝ) :
    sigmaLambda (E.twistCurve d₀ hd₀) lam = sigmaLambda E lam := by
  unfold sigmaLambda sigmaSqLambda
  rw [twist_galoisDensity_eq E hd₀ 1, twist_galoisDensity_eq E hd₀ 2, twist_galoisDensity_eq E hd₀ 4]

/-! ## 5. Invariance of `(E.ap p)²` under quadratic twist at good primes `p ∉ B` -/

/-- For a short Weierstrass curve `y² = x³ + A x + B` over `ZMod p` (`p ≠ 2, 3` and
`4 A³ + 27 B² ≠ 0 mod p`), every solution of `y² = x³ + A x + B` is nonsingular. -/
lemma short_nonsingular_of_eq {p : ℕ} [Fact p.Prime] (hp2 : (2 : ZMod p) ≠ 0)
    {A B : ZMod p} (hD : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) {x y : ZMod p}
    (heq : y ^ 2 = x ^ 3 + A * x + B) :
    (WeierstrassCurve.mk (0 : ZMod p) 0 0 A B).toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  refine ⟨by simpa [sub_eq_zero] using heq, ?_⟩
  by_contra hboth
  push Not at hboth
  have hY : (2 : ZMod p) * y = 0 := by
    have h := hboth.2
    simp only [WeierstrassCurve.Affine.polynomialY, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, zero_mul, add_zero, zero_add] at h
    linear_combination h
  have hy0 : y = 0 := (mul_eq_zero.mp hY).resolve_left hp2
  have h3x : 3 * x ^ 2 + A = 0 := by
    have h := hboth.1
    simp only [WeierstrassCurve.Affine.polynomialX, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hy0, zero_mul, mul_zero,
      add_zero, zero_add, sub_zero] at h
    linear_combination -h
  have hcub : x ^ 3 + A * x + B = 0 := by rw [← heq, hy0]; norm_num
  have hbez : (-18 * A * x + 27 * B) * (x ^ 3 + A * x + B) +
      (6 * A * x ^ 2 - 9 * B * x + 4 * A ^ 2) * (3 * x ^ 2 + A) =
      4 * A ^ 3 + 27 * B ^ 2 := by ring
  rw [hcub, h3x, mul_zero, mul_zero, add_zero] at hbez
  exact hD hbez.symm

/-- For any odd prime `p ∉ B` (so `p ∤ 6 (4 A³ + 27 B²)` and `p ∤ d₀`),
`((E.twistCurve d₀ hd₀).ap p)² = (E.ap p)²` and `|(E.twistCurve d₀ hd₀).ap p| = |E.ap p|`. -/
theorem twist_ap_sq_eq (E : ShortEllipticCurve) {N : ℕ} {B : Finset ℕ}
    (hB_bad : ∀ p : ℕ, p.Prime → p ∣ 6 * N * (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs → p ∈ B)
    (hN : 0 < N) {d₀ : ℤ} (hd₀ : d₀ ≠ 0)
    {p : ℕ} (hp : p.Prime) (hpB : p ∉ B) (hndvd : ¬ p ∣ d₀.natAbs) :
    ((E.twistCurve d₀ hd₀).ap p) ^ 2 = (E.ap p) ^ 2 ∧
    |(E.twistCurve d₀ hd₀).ap p| = |E.ap p| := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2_nat : p ≠ 2 := fun h => hpB (h ▸ hB_bad 2 Nat.prime_two
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by norm_num) N) _))
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by norm_num) hd; have := hp.two_le; omega
  have hD : (4 * (E.A : ZMod p) ^ 3 + 27 * (E.B : ZMod p) ^ 2 : ZMod p) ≠ 0 := by
    intro h0
    have hcast : ((4 * E.A ^ 3 + 27 * E.B ^ 2 : ℤ) : ZMod p) = 0 := by push_cast; exact h0
    have hdvd_nat : p ∣ (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs :=
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast)
    exact hpB (hB_bad p hp (dvd_mul_of_dvd_right hdvd_nat _))
  have hd0_ne : (d₀ : ZMod p) ≠ 0 := by
    intro h0
    exact hndvd (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0))
  have hD' : (4 * ((d₀ ^ 2 * E.A : ℤ) : ZMod p) ^ 3 + 27 * ((d₀ ^ 3 * E.B : ℤ) : ZMod p) ^ 2 : ZMod p) ≠ 0 := by
    push_cast
    have hfac : 4 * ((d₀ : ZMod p) ^ 2 * (E.A : ZMod p)) ^ 3 + 27 * ((d₀ : ZMod p) ^ 3 * (E.B : ZMod p)) ^ 2 =
        (d₀ : ZMod p) ^ 6 * (4 * (E.A : ZMod p) ^ 3 + 27 * (E.B : ZMod p) ^ 2) := by ring
    rw [hfac]; exact mul_ne_zero (pow_ne_zero 6 hd0_ne) hD
  -- Relate #W(𝔽_p) = 1 + ∑_{x : ZMod p} #{y : y² = g(x)} for both E and E'
  let W := (E.toIntWeierstrass.map (Int.castRingHom (ZMod p))).toAffine
  let W' := ((E.twistCurve d₀ hd₀).toIntWeierstrass.map (Int.castRingHom (ZMod p))).toAffine
  have hW_eq : W = (WeierstrassCurve.mk (0 : ZMod p) 0 0 (E.A : ZMod p) (E.B : ZMod p)).toAffine := by
    simp [W, ShortEllipticCurve.toIntWeierstrass, WeierstrassCurve.map]
  have hW'_eq : W' = (WeierstrassCurve.mk (0 : ZMod p) 0 0 ((d₀ ^ 2 * E.A : ℤ) : ZMod p)
      ((d₀ ^ 3 * E.B : ℤ) : ZMod p)).toAffine := by
    simp [W', ShortEllipticCurve.twistCurve, ShortEllipticCurve.toIntWeierstrass, WeierstrassCurve.map]
  have hcard_W : ∀ (A B : ZMod p) (hD_ab : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0),
      Nat.card (WeierstrassCurve.mk (0 : ZMod p) 0 0 A B).toAffine.Point =
      1 + ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + A * x + B).card := by
    intro A B hD_ab
    let W0 := (WeierstrassCurve.mk (0 : ZMod p) 0 0 A B).toAffine
    let e : W0.Point ≃ Option (Σ x : ZMod p, { y : ZMod p // y ^ 2 = x ^ 3 + A * x + B }) :=
      { toFun := fun P => match P with
          | .zero => none
          | .some x y h => some ⟨x, ⟨y, by
              have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.left
              simpa [W0, sub_eq_zero] using heq⟩⟩
        invFun := fun o => match o with
          | none => .zero
          | some ⟨x, ⟨y, hy⟩⟩ => .some x y (short_nonsingular_of_eq hp2 hD_ab hy)
        left_inv := fun P => by cases P <;> rfl
        right_inv := fun o => by rcases o with _ | ⟨x, ⟨y, hy⟩⟩ <;> rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma, add_comm]
    congr 1; apply Finset.sum_congr rfl; intro x _
    rw [Fintype.card_subtype]
  have hc1 : Nat.card W.Point =
      1 + ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + (E.A : ZMod p) * x + (E.B : ZMod p)).card := by
    rw [hW_eq]; exact hcard_W _ _ hD
  have hc2 : Nat.card W'.Point =
      1 + ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p =>
        y ^ 2 = (d₀ : ZMod p) ^ 3 * (x ^ 3 + (E.A : ZMod p) * x + (E.B : ZMod p))).card := by
    rw [hW'_eq, hcard_W _ _ hD']
    congr 1
    -- Reindex x' = d₀ * x (bijection on ZMod p since d₀ ≠ 0)
    let f_bij : ZMod p ≃ ZMod p := Equiv.mulLeft₀ (d₀ : ZMod p) hd0_ne
    rw [← Equiv.sum_comp f_bij]
    apply Finset.sum_congr rfl; intro x _
    congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f_bij, Equiv.mulLeft₀_apply]
    push_cast
    have : ((d₀ : ZMod p) * x) ^ 3 + (d₀ : ZMod p) ^ 2 * (E.A : ZMod p) * ((d₀ : ZMod p) * x) +
        (d₀ : ZMod p) ^ 3 * (E.B : ZMod p) =
        (d₀ : ZMod p) ^ 3 * (x ^ 3 + (E.A : ZMod p) * x + (E.B : ZMod p)) := by ring
    rw [this]
  -- Now split on IsSquare (d₀ : ZMod p): either #W' = #W or #W + #W' = 2 p + 2!
  have hap_pm : (E.twistCurve d₀ hd₀).ap p = E.ap p ∨ (E.twistCurve d₀ hd₀).ap p = -E.ap p := by
    by_cases hsq : IsSquare (d₀ : ZMod p)
    · left
      obtain ⟨t, ht⟩ := hsq
      have ht_ne : t ≠ 0 := fun h0 => hd0_ne (by rw [ht, h0, mul_zero])
      have hcard_eq : Nat.card W'.Point = Nat.card W.Point := by
        rw [hc1, hc2]; congr 1
        apply Finset.sum_congr rfl; intro x _
        have hbi : { y : ZMod p // y ^ 2 = x ^ 3 + (E.A : ZMod p) * x + (E.B : ZMod p) } ≃
            { y : ZMod p // y ^ 2 = (d₀ : ZMod p) ^ 3 * (x ^ 3 + (E.A : ZMod p) * x + (E.B : ZMod p)) } :=
          { toFun := fun ⟨y, hy⟩ => ⟨t ^ 3 * y, by rw [mul_pow, hy, ht]; ring⟩
            invFun := fun ⟨y, hy⟩ => ⟨(t ^ 3)⁻¹ * y, by
              rw [mul_pow, hy, ht]
              have h6 : (t ^ 3)⁻¹ ^ 2 * (t * t) ^ 3 = 1 := by
                have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht_ne
                rw [inv_pow, show (t * t) ^ 3 = (t ^ 3) ^ 2 by ring, inv_mul_cancel₀ (pow_ne_zero 2 ht3)]
              rw [← mul_assoc, h6, one_mul]⟩
            left_inv := fun ⟨y, _⟩ => by ext; simp [inv_mul_cancel_left₀ (pow_ne_zero 3 ht_ne)]
            right_inv := fun ⟨y, _⟩ => by ext; simp [mul_inv_cancel_left₀ (pow_ne_zero 3 ht_ne)] }
        simpa only [Fintype.card_subtype] using (Fintype.card_congr hbi).symm
      unfold ShortEllipticCurve.ap; change ((p : ℝ) + 1 - (Nat.card W'.Point : ℝ)) / Real.sqrt (p : ℝ) =
        ((p : ℝ) + 1 - (Nat.card W.Point : ℝ)) / Real.sqrt (p : ℝ)
      rw [hcard_eq]
    · right
      -- When ¬ IsSquare d₀: for EVERY x : ZMod p, #{y² = g(x)} + #{y² = d₀³ g(x)} = 2!
      have hpair : ∀ x : ZMod p,
          (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + (E.A : ZMod p) * x + (E.B : ZMod p)).card +
          (Finset.univ.filter fun y : ZMod p => y ^ 2 = (d₀ : ZMod p) ^ 3 * (x ^ 3 + (E.A : ZMod p) * x + (E.B : ZMod p))).card = 2 := by
        intro x
        set g : ZMod p := x ^ 3 + (E.A : ZMod p) * x + (E.B : ZMod p)
        have hsq_card : ∀ a : ZMod p,
            (Finset.univ.filter fun y : ZMod p => y ^ 2 = a).card =
              if a = 0 then 1 else if IsSquare a then 2 else 0 := by
          intro a
          by_cases ha0 : a = 0
          · subst ha0; rw [if_pos rfl]
            have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = 0) = {0} := by
              ext y; simp [sq_eq_zero_iff]
            rw [hset, Finset.card_singleton]
          · rw [if_neg ha0]
            by_cases hsq_a : IsSquare a
            · rw [if_pos hsq_a]
              obtain ⟨r, hr⟩ := hsq_a
              have hr_ne : r ≠ 0 := fun h0 => ha0 (by rw [hr, h0, mul_zero])
              have hr_ne_neg : r ≠ -r := by
                intro heq; have h2r : (2 : ZMod p) * r = 0 := by linear_combination heq
                exact hr_ne ((mul_eq_zero.mp h2r).resolve_left hp2)
              have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = a) = {r, -r} := by
                ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton]
                rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
              rw [hset, Finset.card_pair hr_ne_neg]
            · rw [if_neg hsq_a]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro y _ hy; exact hsq_a ⟨y, by rw [← sq, hy]⟩
        rw [hsq_card g, hsq_card ((d₀ : ZMod p) ^ 3 * g)]
        by_cases hg0 : g = 0
        · simp [hg0]
        · have hd3g0 : (d₀ : ZMod p) ^ 3 * g ≠ 0 := mul_ne_zero (pow_ne_zero 3 hd0_ne) hg0
          rw [if_neg hg0, if_neg hd3g0]
          have hnsq_d3 : ¬ IsSquare ((d₀ : ZMod p) ^ 3) := by
            intro ⟨s, hs⟩
            apply hsq
            refine ⟨s * (d₀ : ZMod p)⁻¹, ?_⟩
            have h1 : (s * (d₀ : ZMod p)⁻¹) * (s * (d₀ : ZMod p)⁻¹) = (s * s) * ((d₀ : ZMod p)⁻¹) ^ 2 := by ring
            rw [h1, ← hs]
            field_simp [hd0_ne]
          -- Legendre symbol on ZMod p: IsSquare ((d₀)^3 * g) ↔ ¬ IsSquare g!
          have hiff : IsSquare ((d₀ : ZMod p) ^ 3 * g) ↔ ¬ IsSquare g := by
            have h1 : legendreSym p (d₀ : ℤ) = -1 :=
              (legendreSym.eq_neg_one_iff p).mpr (by simpa using hsq)
            have hleg_d3 : legendreSym p ((d₀ : ℤ) ^ 3) = -1 := by
              rw [show (d₀ : ℤ) ^ 3 = d₀ * (d₀ * d₀) by ring, legendreSym.mul, legendreSym.mul, h1]
              norm_num
            let gz : ℤ := (g.val : ℤ)
            have hgz : (gz : ZMod p) = g := by dsimp only [gz]; exact_mod_cast ZMod.natCast_zmod_val g
            have hgz_ne : (gz : ZMod p) ≠ 0 := by rwa [hgz]
            have hleg_prod : legendreSym p ((d₀ : ℤ) ^ 3 * gz) = -legendreSym p gz := by
              rw [legendreSym.mul, hleg_d3]; ring
            have hcast : (((d₀ : ℤ) ^ 3 * gz : ℤ) : ZMod p) = (d₀ : ZMod p) ^ 3 * g := by
              push_cast; rw [hgz]
            rw [← hcast, ← legendreSym.eq_one_iff p (by rwa [hcast]), hleg_prod]
            constructor
            · intro hneg hsq_g
              have hpos1 : legendreSym p gz = 1 := (legendreSym.eq_one_iff p hgz_ne).mpr (by rwa [hgz])
              rw [hpos1] at hneg; norm_num at hneg
            · intro hnsq_g
              have hneg1 : legendreSym p gz = -1 := (legendreSym.eq_neg_one_iff p).mpr (by rwa [hgz])
              rw [hneg1]; norm_num
          by_cases hsq_g : IsSquare g
          · rw [if_pos hsq_g, if_neg (fun h => (hiff.mp h) hsq_g)]
          · rw [if_neg hsq_g, if_pos (hiff.mpr hsq_g)]
      have hsum_card : Nat.card W.Point + Nat.card W'.Point = 2 * p + 2 := by
        rw [hc1, hc2]
        have hsum : (∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + (E.A : ZMod p) * x + (E.B : ZMod p)).card) +
            (∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = (d₀ : ZMod p) ^ 3 * (x ^ 3 + (E.A : ZMod p) * x + (E.B : ZMod p))).card) = 2 * p := by
          rw [← Finset.sum_add_distrib]
          calc _ = ∑ _x : ZMod p, 2 := Finset.sum_congr rfl fun x _ => hpair x
            _ = Fintype.card (ZMod p) * 2 := by simp
            _ = 2 * p := by rw [ZMod.card]; ring
        omega
      have hsum_R : (Nat.card W.Point : ℝ) + (Nat.card W'.Point : ℝ) = 2 * (p : ℝ) + 2 := by
        exact_mod_cast hsum_card
      unfold ShortEllipticCurve.ap
      change ((p : ℝ) + 1 - (Nat.card W'.Point : ℝ)) / Real.sqrt (p : ℝ) =
        -(((p : ℝ) + 1 - (Nat.card W.Point : ℝ)) / Real.sqrt (p : ℝ))
      rw [← neg_div]; congr 1; linarith
  rcases hap_pm with h | h
  · exact ⟨by rw [h], by rw [h]⟩
  · exact ⟨by rw [h, neg_sq], by rw [h, abs_neg]⟩

/-! ## 6. Transporting `PrimeSumCitedInput` to a fixed twist `E_{d₀}` -/

/-- For any `d₀ ∈ badDiscFactors loc.B` (`d₀ ≠ 0`), `E_{d₀}` inherits `PrimeSumCitedInput`
with the exact same `B` (since `|(E_{d₀}.ap p)| = |E.ap p|`, `(E_{d₀}.ap p)² = (E.ap p)²`,
`E_{d₀}.cp p = E.cp p`, and `E_{d₀}.galoisDensity c = E.galoisDensity c` outside `B`). -/
noncomputable def twist_primes_input (E : ShortEllipticCurve) {N : ℕ} (hN : 0 < N) {B : Finset ℕ}
    (hB_bad : ∀ p : ℕ, p.Prime → p ∣ 6 * N * (4 * E.A ^ 3 + 27 * E.B ^ 2).natAbs → p ∈ B)
    (primes : PrimeSumCitedInput E B)
    {d₀ : ℤ} (hd₀ : d₀ ≠ 0) (hd₀_pf : ∀ p ∈ d₀.natAbs.primeFactors, p ∈ B) :
    PrimeSumCitedInput (E.twistCurve d₀ hd₀) B where
  hasse_bound := by
    intro p hpr hpB
    have hndvd : ¬ p ∣ d₀.natAbs := fun h =>
      hpB (hd₀_pf p (Nat.mem_primeFactors.mpr ⟨hpr, h, Int.natAbs_ne_zero.mpr hd₀⟩))
    rw [(twist_ap_sq_eq E hB_bad hN hd₀ hpr hpB hndvd).2]
    exact primes.hasse_bound p hpr hpB
  chebyshev_pi := primes.chebyshev_pi
  mertens_first := primes.mertens_first
  mertens_second := primes.mertens_second
  sym2_euler_log := by
    obtain ⟨C_sym, hC, hsym⟩ := primes.sym2_euler_log
    refine ⟨C_sym, hC, fun y hy => ?_⟩
    obtain ⟨M₀, hM₀⟩ := hsym y hy
    refine ⟨M₀, fun M hM => ?_⟩
    have hcongr :
        ∑ p ∈ Nat.primesLE M \ B,
          (((E.twistCurve d₀ hd₀).ap p) ^ 2 - 1) / (p : ℝ) ^ (1 + 1 / Real.log y) =
        ∑ p ∈ Nat.primesLE M \ B,
          ((E.ap p) ^ 2 - 1) / (p : ℝ) ^ (1 + 1 / Real.log y) := by
      apply Finset.sum_congr rfl; intro p hp
      have hpr := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2
      have hpB := (Finset.mem_sdiff.mp hp).2
      have hndvd : ¬ p ∣ d₀.natAbs := fun h =>
        hpB (hd₀_pf p (Nat.mem_primeFactors.mpr ⟨hpr, h, Int.natAbs_ne_zero.mpr hd₀⟩))
      rw [(twist_ap_sq_eq E hB_bad hN hd₀ hpr hpB hndvd).1]
    rw [hcongr]; exact hM₀ M hM
  chebotarev_effective := by
    intro c hc
    obtain ⟨C_ch, hC, hch⟩ := primes.chebotarev_effective c hc
    refine ⟨C_ch, hC, fun t ht => ?_⟩
    rw [twist_galoisDensity_eq E hd₀ c]
    have hfilt : (Nat.primesLE ⌊t⌋₊ \ B).filter (fun p => (E.twistCurve d₀ hd₀).cp p = c) =
        (Nat.primesLE ⌊t⌋₊ \ B).filter (fun p => E.cp p = c) := by
      apply Finset.filter_congr; intro p hp
      have hpr := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2
      have hpB := (Finset.mem_sdiff.mp hp).2
      have hndvd : ¬ p ∣ d₀.natAbs := fun h =>
        hpB (hd₀_pf p (Nat.mem_primeFactors.mpr ⟨hpr, h, Int.natAbs_ne_zero.mpr hd₀⟩))
      rw [twist_cp_eq E hd₀ hpr hndvd]
    rw [hfilt]; exact hch t ht

end ShaTwistTails.Proofs
