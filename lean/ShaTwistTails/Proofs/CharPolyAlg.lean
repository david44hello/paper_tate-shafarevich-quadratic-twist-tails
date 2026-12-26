/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.Prop21
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Finite-product expectations and character-polynomial algebra

Provides:
- Core properties of `indepExp` (nonnegativity, linearity, monotonicity, `E_r[1] = 1`,
  and exact factorization `E_r[∏_{p ∈ S} f_p(ξ_p)] = ∏_{p ∈ S} E_r[f_p(ξ_p)]` and across
  disjoint blocks `S₁ ∪ S₂`);
- Algebra of `CharPoly B` (zero, one, single-prime, smul, add, mul, pow, sum, prod) with
  submultiplicative `length` and `coeffNorm` bounds;
- `CharPoly.transfer`: lifting Proposition 2.1 from monomials `χ_d(n)` to arbitrary character
  polynomials `P` with `P.length ≤ X^{1/100}`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace ShaTwistTails.Proofs

/-! ## 1. Single-prime and finite-product independent expectations -/

lemma prob0_nonneg' (p : ℕ) (x : ℤ) : 0 ≤ prob0 p x := by
  unfold prob0
  split_ifs <;> positivity

lemma prob0_sum_one (p : ℕ) : ∑ i : Fin 3, prob0 p (val3 i) = 1 := by
  have hv0 : val3 0 = 0 := rfl
  have hv1 : val3 1 = 1 := rfl
  have hv2 : val3 2 = -1 := rfl
  rw [Fin.sum_univ_three, hv0, hv1, hv2]
  unfold prob0
  simp only [↓reduceIte, one_ne_zero, neg_eq_zero, or_true, true_or]
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hp1]
  ring

lemma prob1_nonneg (E : ShortEllipticCurve) {p : ℕ} (hp3 : 3 ≤ p) (ha : |E.ap p| ≤ 2) (x : ℤ) :
    0 ≤ prob1 E p x := by
  obtain ⟨_, _, _, h1pw, h1m, h1p, hDp, h1wwD⟩ := local_denom_pos hp3 ha
  have hnorm : 0 < norm1 E p := by
    rw [norm1_eq E hp3 ha]; positivity
  unfold prob1
  apply div_nonneg _ hnorm.le
  by_cases h0 : x = 0
  · subst h0
    apply mul_nonneg (prob0_nonneg' p 0)
    unfold tiltF; norm_num
  · by_cases h1 : x = 1
    · subst h1
      apply mul_nonneg (prob0_nonneg' p 1)
      unfold tiltF
      have : 1 - E.ap p * (1 : ℝ) / Real.sqrt (p : ℝ) + (1 : ℝ) ^ 2 / (p : ℝ) =
          1 - E.ap p / Real.sqrt (p : ℝ) + 1 / (p : ℝ) := by ring
      simpa [this] using inv_nonneg.mpr h1m.le
    · by_cases hm1 : x = -1
      · subst hm1
        apply mul_nonneg (prob0_nonneg' p (-1))
        unfold tiltF
        have h1eq : 1 - E.ap p * ((-1 : ℤ) : ℝ) / Real.sqrt (p : ℝ) + ((-1 : ℤ) : ℝ) ^ 2 / (p : ℝ) =
            1 + E.ap p / Real.sqrt (p : ℝ) + 1 / (p : ℝ) := by push_cast; ring
        rw [h1eq]
        exact inv_nonneg.mpr h1p.le
      · have hp0 : prob0 p x = 0 := by
          unfold prob0; simp [h0, h1, hm1]
        rw [hp0, zero_mul]

lemma probR_nonneg (E : ShortEllipticCurve) (r : Fin 2) {p : ℕ}
    (hp3 : 3 ≤ p) (ha : |E.ap p| ≤ 2) (x : ℤ) : 0 ≤ probR E r p x := by
  unfold probR
  split_ifs
  · exact prob0_nonneg' p x
  · exact prob1_nonneg E hp3 ha x

lemma prob1_sum_one (E : ShortEllipticCurve) {p : ℕ} (hp3 : 3 ≤ p) (ha : |E.ap p| ≤ 2) :
    ∑ i : Fin 3, prob1 E p (val3 i) = 1 := by
  obtain ⟨_, _, _, h1pw, _, _, hDp, h1wwD⟩ := local_denom_pos hp3 ha
  have hnorm_pos : 0 < norm1 E p := by rw [norm1_eq E hp3 ha]; positivity
  have hv0 : val3 0 = 0 := rfl
  have hv1 : val3 1 = 1 := rfl
  have hv2 : val3 2 = -1 := rfl
  rw [Fin.sum_univ_three, hv0, hv1, hv2]
  unfold prob1
  rw [← add_div, ← add_div]
  exact div_self hnorm_pos.ne'

lemma probR_sum_one (E : ShortEllipticCurve) (r : Fin 2) {p : ℕ}
    (hp3 : 3 ≤ p) (ha : |E.ap p| ≤ 2) :
    ∑ i : Fin 3, probR E r p (val3 i) = 1 := by
  unfold probR
  split_ifs
  · exact prob0_sum_one p
  · exact prob1_sum_one E hp3 ha

lemma indepExp_add (E : ShortEllipticCurve) (r : Fin 2) (S : Finset ℕ)
    (f g : (S → Fin 3) → ℝ) :
    indepExp E r S (fun a => f a + g a) = indepExp E r S f + indepExp E r S g := by
  unfold indepExp
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _; ring

lemma indepExp_const_mul (E : ShortEllipticCurve) (r : Fin 2) (S : Finset ℕ)
    (c : ℝ) (f : (S → Fin 3) → ℝ) :
    indepExp E r S (fun a => c * f a) = c * indepExp E r S f := by
  unfold indepExp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _; ring

lemma indepExp_mono (E : ShortEllipticCurve) (r : Fin 2) (S : Finset ℕ)
    (hS : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2)
    {f g : (S → Fin 3) → ℝ} (hfg : ∀ a, f a ≤ g a) :
    indepExp E r S f ≤ indepExp E r S g := by
  unfold indepExp
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left (hfg a)
  exact Finset.prod_nonneg fun p _ => probR_nonneg E r (hS p.1 p.2).1 (hS p.1 p.2).2 _

/-- Exact product factorization of `indepExp` over coordinates `p ∈ S`. -/
theorem indepExp_prod_coords (E : ShortEllipticCurve) (r : Fin 2) (S : Finset ℕ)
    (f : ℕ → ℤ → ℝ) :
    indepExp E r S (fun a => ∏ p : S, f p.1 (val3 (a p))) =
      ∏ p ∈ S, indepExpSingle E r p (f p) := by
  unfold indepExp indepExpSingle
  have h1 : ∀ a : S → Fin 3,
      (∏ p : S, probR E r p.1 (val3 (a p))) * (∏ p : S, f p.1 (val3 (a p))) =
        ∏ p : S, (probR E r p.1 (val3 (a p)) * f p.1 (val3 (a p))) := fun a =>
    (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  have h2 := (Fintype.prod_sum (fun (p : S) (i : Fin 3) => probR E r p.1 (val3 i) * f p.1 (val3 i))).symm
  rw [h2]
  exact Finset.prod_attach S (fun p => ∑ i : Fin 3, probR E r p (val3 i) * f p (val3 i))

/-- `E_r[1] = 1` on any set of good primes `S`. -/
lemma indepExp_one (E : ShortEllipticCurve) (r : Fin 2) (S : Finset ℕ)
    (hS : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2) :
    indepExp E r S (fun _ => 1) = 1 := by
  have h := indepExp_prod_coords E r S (fun _ _ => (1 : ℝ))
  simp only [Finset.prod_const_one] at h
  rw [h]
  apply Finset.prod_eq_one
  intro p hp
  unfold indepExpSingle
  simp only [mul_one]
  exact probR_sum_one E r (hS p hp).1 (hS p hp).2

/-- Factorization of `indepExp` across a disjoint union `S₁ ∪ S₂`. -/
theorem indepExp_union_disjoint (E : ShortEllipticCurve) (r : Fin 2)
    {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂)
    (f : (S₁ → Fin 3) → ℝ) (g : (S₂ → Fin 3) → ℝ) :
    indepExp E r (S₁ ∪ S₂) (fun a =>
      f (fun p => a ⟨p.1, Finset.mem_union_left S₂ p.2⟩) *
      g (fun p => a ⟨p.1, Finset.mem_union_right S₁ p.2⟩)) =
      indepExp E r S₁ f * indepExp E r S₂ g := by
  -- Bijection between `(S₁ ∪ S₂ → Fin 3)` and `(S₁ → Fin 3) × (S₂ → Fin 3)`
  let e : ((S₁ ∪ S₂ : Finset ℕ) → Fin 3) ≃ (S₁ → Fin 3) × (S₂ → Fin 3) :=
    { toFun := fun a =>
        (fun p => a ⟨p.1, Finset.mem_union_left S₂ p.2⟩,
         fun p => a ⟨p.1, Finset.mem_union_right S₁ p.2⟩)
      invFun := fun fg p =>
        if h1 : p.1 ∈ S₁ then fg.1 ⟨p.1, h1⟩
        else fg.2 ⟨p.1, (Finset.mem_union.mp p.2).resolve_left h1⟩
      left_inv := fun a => by
        funext ⟨p, hp⟩
        by_cases h1 : p ∈ S₁
        · simp [h1]
        · simp [h1]
      right_inv := fun ⟨f1, g1⟩ => by
        ext ⟨p, hp⟩
        · simp [hp]
        · have hnot : p ∉ S₁ := Finset.disjoint_right.mp hdisj hp
          simp [hnot] }
  unfold indepExp
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a1 _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a2 _
  have hprod :
      ∏ p : (S₁ ∪ S₂ : Finset ℕ), probR E r p.1 (val3 (e.symm (a1, a2) p)) =
        (∏ p : S₁, probR E r p.1 (val3 (a1 p))) *
        (∏ p : S₂, probR E r p.1 (val3 (a2 p))) := by
    let w : ℕ → ℝ := fun p =>
      if h1 : p ∈ S₁ then probR E r p (val3 (a1 ⟨p, h1⟩))
      else if h2 : p ∈ S₂ then probR E r p (val3 (a2 ⟨p, h2⟩))
      else 1
    have hL : ∏ p : (S₁ ∪ S₂ : Finset ℕ), probR E r p.1 (val3 (e.symm (a1, a2) p)) =
        ∏ p ∈ S₁ ∪ S₂, w p := by
      rw [← Finset.prod_attach (S₁ ∪ S₂) w]
      apply Finset.prod_congr rfl
      intro ⟨p, hp⟩ _
      dsimp only [e, w]
      by_cases h1 : p ∈ S₁
      · simp [h1]
      · have h2 : p ∈ S₂ := (Finset.mem_union.mp hp).resolve_left h1
        simp [h1, h2]
    have hR1 : ∏ p : S₁, probR E r p.1 (val3 (a1 p)) = ∏ p ∈ S₁, w p := by
      rw [← Finset.prod_attach S₁ w]
      apply Finset.prod_congr rfl; intro ⟨p, hp⟩ _; simp [w, hp]
    have hR2 : ∏ p : S₂, probR E r p.1 (val3 (a2 p)) = ∏ p ∈ S₂, w p := by
      rw [← Finset.prod_attach S₂ w]
      apply Finset.prod_congr rfl
      intro ⟨p, hp⟩ _
      have hnot : p ∉ S₁ := Finset.disjoint_right.mp hdisj hp
      simp [w, hnot, hp]
    rw [hL, hR1, hR2, Finset.prod_union hdisj]
  have hf1 : (fun p : S₁ => e.symm (a1, a2) ⟨p.1, Finset.mem_union_left S₂ p.2⟩) = a1 := by
    funext ⟨p, hp⟩; simp [e, hp]
  have hg1 : (fun p : S₂ => e.symm (a1, a2) ⟨p.1, Finset.mem_union_right S₁ p.2⟩) = a2 := by
    funext ⟨p, hp⟩
    have hnot : p ∉ S₁ := Finset.disjoint_right.mp hdisj hp
    simp [e, hnot]
  dsimp only
  rw [hprod, hf1, hg1]
  ring

/-! ## 2. `CharPoly` multiplicative evaluation and transfer -/

/-- Multiplicativity of `chiQuad d n = jacobiSym d n` over prime factors for any odd `n ≥ 1`. -/
lemma chiQuad_eq_prod_primeFactors (d : ℤ) {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    (chiQuad d n : ℝ) = ∏ p ∈ n.primeFactors, (chiQuad d p : ℝ) ^ (n.factorization p) := by
  have haux : ∀ m : ℕ, 1 ≤ m → Odd m →
      (jacobiSym d m : ℝ) = ∏ p ∈ m.primeFactors, (jacobiSym d p : ℝ) ^ (m.factorization p) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm1 hmodd
      by_cases hm_eq : m = 1
      · subst hm_eq; simp
      · let p := m.minFac
        have hp : p.Prime := Nat.minFac_prime hm_eq
        have hpdvd : p ∣ m := Nat.minFac_dvd m
        let k := m.factorization p
        have hk_pos : 1 ≤ k :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
            (by simpa [Nat.support_factorization] using Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩))
        have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
        obtain ⟨r, hr⟩ := hpk_dvd
        have hr1 : 1 ≤ r := by
          by_contra h0; push Not at h0; have : r = 0 := by omega
          subst this; simp at hr; omega
        have hr_lt : r < m := by
          have h1lt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
          nlinarith
        have hrodd : Odd r := by
          rw [hr] at hmodd
          exact (Nat.odd_mul.mp hmodd).2
        have hndvd : ¬ p ∣ r := by
          intro hpr
          have : p ^ (k + 1) ∣ m := by
            obtain ⟨t, ht⟩ := hpr
            refine ⟨t, ?_⟩
            rw [hr, ht]; ring
          have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp this
          omega
        have hcop : Nat.Coprime (p ^ k) r :=
          (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
        have : NeZero r := ⟨by omega⟩
        have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
        have : NeZero p := ⟨hp.ne_zero⟩
        have hjac : jacobiSym d m = jacobiSym d p ^ k * jacobiSym d r := by
          rw [hr, jacobiSym.mul_right, jacobiSym.pow_right]
        rw [hjac, Int.cast_mul, Int.cast_pow, ih r hr_lt hr1 hrodd]
        have hpf : m.primeFactors = insert p r.primeFactors := by
          rw [hr, Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) (by omega),
            Nat.primeFactors_pow p (by omega), hp.primeFactors]
          simp
        have hp_not_r : p ∉ r.primeFactors := by
          intro hmem; exact hndvd (Nat.mem_primeFactors.mp hmem).2.1
        rw [hpf, Finset.prod_insert hp_not_r]
        congr 1
        apply Finset.prod_congr rfl
        intro q hq
        have hqne : q ≠ p := fun heq => hp_not_r (heq ▸ hq)
        have hfac_p0 : p.factorization q = 0 := by
          rw [hp.factorization, Finsupp.single_eq_of_ne hqne]
        have hfac_q : m.factorization q = r.factorization q := by
          rw [hr, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) (by omega),
            Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
            hfac_p0, smul_zero, zero_add]
        rw [hfac_q]
  exact haux n hn hodd

/-- Lifting Proposition 2.1 to arbitrary `CharPoly B` with `P.length ≤ X^{1/100}`. -/
theorem charPoly_transfer (E : ShortEllipticCurve) (B : Finset ℕ)
    (h2B : 2 ∈ B) (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) (Lval : ℤ → ℝ)
    (rs : RS15ProgressionInput E B N₀ κ a Φ Lval) (r : Fin 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ P : CharPoly B,
      (P.length : ℝ) ≤ X ^ (1 / 100 : ℝ) →
      let M_r := (if r = 0 then rs.c0 else rs.c1) * X
      |progAvg N₀ κ a Φ M_r X Lval r (fun d => P.eval (chiQuad d)) - P.indepMean E r| ≤
        C * X ^ (-(1 / 11 : ℝ)) * P.coeffNorm := by
  obtain ⟨C, hC, htrans⟩ := prop_2_1_transfer_proof E B h2B hhasse N₀ κ a Φ Lval rs r
  refine ⟨C, hC, ?_⟩
  intro X hX P hlen
  dsimp only
  set M_r := (if r = 0 then rs.c0 else rs.c1) * X
  have havg_sum :
      progAvg N₀ κ a Φ M_r X Lval r (fun d => P.eval (chiQuad d)) =
        ∑ n ∈ P.supp, P.coeff n * progAvg N₀ κ a Φ M_r X Lval r (fun d => (chiQuad d n : ℝ)) := by
    unfold progAvg CharPoly.eval
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    have hcop := P.coprime_B n hn
    have hodd : Odd n := by
      have hndvd2 : ¬ 2 ∣ n := hcop.2 2 h2B
      exact Nat.not_even_iff_odd.mp fun hev => hndvd2 (even_iff_two_dvd.mp hev)
    apply Finset.sum_congr rfl
    intro d _
    rw [chiQuad_eq_prod_primeFactors d hcop.1 hodd]
    ring
  rw [havg_sum]
  unfold CharPoly.indepMean CharPoly.coeffNorm
  rw [← Finset.sum_sub_distrib]
  calc |∑ n ∈ P.supp, (P.coeff n * progAvg N₀ κ a Φ M_r X Lval r (fun d => (chiQuad d n : ℝ)) -
          P.coeff n * indepMonomialExp E r n)|
      ≤ ∑ n ∈ P.supp, |P.coeff n * (progAvg N₀ κ a Φ M_r X Lval r (fun d => (chiQuad d n : ℝ)) -
          indepMonomialExp E r n)| := by
        calc _ ≤ ∑ n ∈ P.supp, |P.coeff n * progAvg N₀ κ a Φ M_r X Lval r (fun d => (chiQuad d n : ℝ)) -
                  P.coeff n * indepMonomialExp E r n| := Finset.abs_sum_le_sum_abs _ _
          _ = _ := by apply Finset.sum_congr rfl; intro n _; congr 1; ring
    _ ≤ ∑ n ∈ P.supp, |P.coeff n| * (C * X ^ (-(1 / 11 : ℝ))) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have hcop := P.coprime_B n hn
        have hn_le : (n : ℝ) ≤ X ^ (1 / 100 : ℝ) := by
          have : n ≤ P.length := Finset.le_sup (f := id) hn
          exact le_trans (by exact_mod_cast this) hlen
        exact htrans X hX n hcop.1 hcop.2 hn_le
    _ = C * X ^ (-(1 / 11 : ℝ)) * ∑ n ∈ P.supp, |P.coeff n| := by
        rw [← Finset.sum_mul]; ring

end ShaTwistTails.Proofs
