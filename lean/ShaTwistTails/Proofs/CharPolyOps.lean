/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.CharPolyAlg

/-!
# Algebraic operations on `CharPoly B` and equivalence of `indepMean` with `indepExp`

Constructs `CharPoly.one`, `CharPoly.smul`, `CharPoly.add`, `CharPoly.mul`, `CharPoly.pow`,
linear prime-sum polynomials (linear sums over primes in a `Finset ℕ`) with exact evaluation identities,
submultiplicative `length` and `coeffNorm` bounds, and agreement of `CharPoly.indepMean` with `indepExp`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace ShaTwistTails.Proofs

/-- Multiplicativity of the monomial evaluation `∏_{p ∣ n} (χ p)^{v_p(n)}` for `a, b ≥ 1`. -/
lemma prod_primeFactors_mul (χ : ℕ → ℤ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∏ p ∈ (a * b).primeFactors, (χ p : ℝ) ^ ((a * b).factorization p)) =
      (∏ p ∈ a.primeFactors, (χ p : ℝ) ^ (a.factorization p)) *
      (∏ p ∈ b.primeFactors, (χ p : ℝ) ^ (b.factorization p)) := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  rw [Nat.primeFactors_mul ha0 hb0]
  have hL : ∏ p ∈ a.primeFactors ∪ b.primeFactors, (χ p : ℝ) ^ ((a * b).factorization p) =
      (∏ p ∈ a.primeFactors ∪ b.primeFactors, (χ p : ℝ) ^ (a.factorization p)) *
      (∏ p ∈ a.primeFactors ∪ b.primeFactors, (χ p : ℝ) ^ (b.factorization p)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, pow_add]
  rw [hL]
  congr 1
  · symm
    apply Finset.prod_subset Finset.subset_union_left
    intro p _ hp_not
    have h0 : a.factorization p = 0 := by
      by_contra hne
      have hp_mem : p ∈ a.factorization.support := Finsupp.mem_support_iff.mpr hne
      rw [Nat.support_factorization] at hp_mem
      exact hp_not hp_mem
    rw [h0, pow_zero]
  · symm
    apply Finset.prod_subset Finset.subset_union_right
    intro p _ hp_not
    have h0 : b.factorization p = 0 := by
      by_contra hne
      have hp_mem : p ∈ b.factorization.support := Finsupp.mem_support_iff.mpr hne
      rw [Nat.support_factorization] at hp_mem
      exact hp_not hp_mem
    rw [h0, pow_zero]

/-- Constant `1` character polynomial. -/
def charPolyOne {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) : CharPoly B where
  supp := {1}
  coeff := fun n => if n = 1 then 1 else 0
  coprime_B := by
    intro n hn
    rw [Finset.mem_singleton] at hn
    subst hn
    exact ⟨le_rfl, fun p hp => (hB p hp).not_dvd_one⟩

lemma charPolyOne_eval {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (χ : ℕ → ℤ) :
    (charPolyOne hB).eval χ = 1 := by
  simp [charPolyOne, CharPoly.eval]

lemma charPolyOne_length {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) :
    (charPolyOne hB).length = 1 := by
  simp [charPolyOne, CharPoly.length]

lemma charPolyOne_coeffNorm {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) :
    (charPolyOne hB).coeffNorm = 1 := by
  simp [charPolyOne, CharPoly.coeffNorm]

/-- Scalar multiple `c • P` of a `CharPoly B`. -/
def charPolySmul {B : Finset ℕ} (c : ℝ) (P : CharPoly B) : CharPoly B where
  supp := P.supp
  coeff := fun n => c * P.coeff n
  coprime_B := P.coprime_B

lemma charPolySmul_eval {B : Finset ℕ} (c : ℝ) (P : CharPoly B) (χ : ℕ → ℤ) :
    (charPolySmul c P).eval χ = c * P.eval χ := by
  unfold charPolySmul CharPoly.eval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n _; ring

lemma charPolySmul_length {B : Finset ℕ} (c : ℝ) (P : CharPoly B) :
    (charPolySmul c P).length = P.length := rfl

lemma charPolySmul_coeffNorm {B : Finset ℕ} (c : ℝ) (P : CharPoly B) :
    (charPolySmul c P).coeffNorm = |c| * P.coeffNorm := by
  unfold charPolySmul CharPoly.coeffNorm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n _; exact abs_mul c (P.coeff n)

/-- Sum `P + Q` of two `CharPoly B`s. -/
noncomputable def charPolyAdd {B : Finset ℕ} (P Q : CharPoly B) : CharPoly B where
  supp := P.supp ∪ Q.supp
  coeff := fun n => (if n ∈ P.supp then P.coeff n else 0) + (if n ∈ Q.supp then Q.coeff n else 0)
  coprime_B := by
    intro n hn
    rcases Finset.mem_union.mp hn with hP | hQ
    · exact P.coprime_B n hP
    · exact Q.coprime_B n hQ

lemma charPolyAdd_eval {B : Finset ℕ} (P Q : CharPoly B) (χ : ℕ → ℤ) :
    (charPolyAdd P Q).eval χ = P.eval χ + Q.eval χ := by
  unfold charPolyAdd CharPoly.eval
  dsimp only
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_subset Finset.subset_union_left]
    · apply Finset.sum_congr rfl; intro n hn; simp [hn]
    · intro n _ hn; simp [hn]
  · rw [← Finset.sum_subset Finset.subset_union_right]
    · apply Finset.sum_congr rfl; intro n hn; simp [hn]
    · intro n _ hn; simp [hn]

lemma charPolyAdd_length {B : Finset ℕ} (P Q : CharPoly B) :
    (charPolyAdd P Q).length ≤ max P.length Q.length := by
  unfold charPolyAdd CharPoly.length
  dsimp only
  rw [Finset.sup_union]

lemma charPolyAdd_coeffNorm {B : Finset ℕ} (P Q : CharPoly B) :
    (charPolyAdd P Q).coeffNorm ≤ P.coeffNorm + Q.coeffNorm := by
  unfold charPolyAdd CharPoly.coeffNorm
  dsimp only
  calc ∑ n ∈ P.supp ∪ Q.supp, |(if n ∈ P.supp then P.coeff n else 0) +
          (if n ∈ Q.supp then Q.coeff n else 0)|
      ≤ ∑ n ∈ P.supp ∪ Q.supp, (|if n ∈ P.supp then P.coeff n else 0| +
          |if n ∈ Q.supp then Q.coeff n else 0|) :=
        Finset.sum_le_sum fun n _ => abs_add_le _ _
    _ = (∑ n ∈ P.supp ∪ Q.supp, |if n ∈ P.supp then P.coeff n else 0|) +
        (∑ n ∈ P.supp ∪ Q.supp, |if n ∈ Q.supp then Q.coeff n else 0|) :=
        Finset.sum_add_distrib
    _ = (∑ n ∈ P.supp, |P.coeff n|) + (∑ n ∈ Q.supp, |Q.coeff n|) := by
        congr 1
        · rw [← Finset.sum_subset Finset.subset_union_left]
          · apply Finset.sum_congr rfl; intro n hn; simp [hn]
          · intro n _ hn; simp [hn]
        · rw [← Finset.sum_subset Finset.subset_union_right]
          · apply Finset.sum_congr rfl; intro n hn; simp [hn]
          · intro n _ hn; simp [hn]

/-- Product `P * Q` of two `CharPoly B`s. -/
noncomputable def charPolyMul {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime)
    (P Q : CharPoly B) : CharPoly B where
  supp := (P.supp ×ˢ Q.supp).image (fun ab => ab.1 * ab.2)
  coeff := fun m =>
    ∑ ab ∈ (P.supp ×ˢ Q.supp).filter (fun ab => ab.1 * ab.2 = m), P.coeff ab.1 * Q.coeff ab.2
  coprime_B := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    obtain ⟨ha1, haB⟩ := P.coprime_B a ha
    obtain ⟨hb1, hbB⟩ := Q.coprime_B b hb
    refine ⟨Nat.mul_pos ha1 hb1, fun p hpB hdvd => ?_⟩
    rcases (hB p hpB).dvd_mul.mp hdvd with hpa | hpb
    · exact haB p hpB hpa
    · exact hbB p hpB hpb

lemma charPolyMul_eval {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime)
    (P Q : CharPoly B) (χ : ℕ → ℤ) :
    (charPolyMul hB P Q).eval χ = P.eval χ * Q.eval χ := by
  unfold charPolyMul CharPoly.eval
  dsimp only
  simp_rw [Finset.sum_mul]
  have hre :
      ∑ x ∈ (P.supp ×ˢ Q.supp).image (fun ab => ab.1 * ab.2),
        ∑ ab ∈ (P.supp ×ˢ Q.supp).filter (fun ab => ab.1 * ab.2 = x),
          P.coeff ab.1 * Q.coeff ab.2 * ∏ p ∈ x.primeFactors, (χ p : ℝ) ^ (x.factorization p) =
      ∑ x ∈ (P.supp ×ˢ Q.supp).image (fun ab => ab.1 * ab.2),
        ∑ ab ∈ (P.supp ×ˢ Q.supp).filter (fun ab => ab.1 * ab.2 = x),
          P.coeff ab.1 * Q.coeff ab.2 *
            ∏ p ∈ (ab.1 * ab.2).primeFactors, (χ p : ℝ) ^ ((ab.1 * ab.2).factorization p) := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro ab hab
    rw [(Finset.mem_filter.mp hab).2]
  rw [hre, Finset.sum_fiberwise_of_maps_to (fun ab hab => Finset.mem_image_of_mem _ hab),
    Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have ha1 := (P.coprime_B a ha).1
  have hb1 := (Q.coprime_B b hb).1
  dsimp only
  rw [prod_primeFactors_mul χ ha1 hb1]
  ring

lemma charPolyMul_length {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (P Q : CharPoly B) :
    (charPolyMul hB P Q).length ≤ P.length * Q.length := by
  unfold charPolyMul CharPoly.length
  dsimp only
  rw [Finset.sup_le_iff]
  intro m hm
  rcases Finset.mem_image.mp hm with ⟨⟨a, b⟩, hab, rfl⟩
  rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
  exact Nat.mul_le_mul (Finset.le_sup (f := id) ha) (Finset.le_sup (f := id) hb)

lemma charPolyMul_coeffNorm {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (P Q : CharPoly B) :
    (charPolyMul hB P Q).coeffNorm ≤ P.coeffNorm * Q.coeffNorm := by
  unfold charPolyMul CharPoly.coeffNorm
  dsimp only
  calc ∑ m ∈ (P.supp ×ˢ Q.supp).image (fun ab => ab.1 * ab.2),
          |∑ ab ∈ (P.supp ×ˢ Q.supp).filter (fun ab => ab.1 * ab.2 = m), P.coeff ab.1 * Q.coeff ab.2|
      ≤ ∑ m ∈ (P.supp ×ˢ Q.supp).image (fun ab => ab.1 * ab.2),
          ∑ ab ∈ (P.supp ×ˢ Q.supp).filter (fun ab => ab.1 * ab.2 = m), |P.coeff ab.1 * Q.coeff ab.2| :=
        Finset.sum_le_sum fun m _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ab ∈ P.supp ×ˢ Q.supp, |P.coeff ab.1 * Q.coeff ab.2| :=
        Finset.sum_fiberwise_of_maps_to (fun ab hab => Finset.mem_image_of_mem _ hab) _
    _ = (∑ a ∈ P.supp, |P.coeff a|) * (∑ b ∈ Q.supp, |Q.coeff b|) := by
        rw [Finset.sum_product, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        exact abs_mul (P.coeff a) (Q.coeff b)

/-- Power `P ^ k` of a `CharPoly B`. -/
noncomputable def charPolyPow {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime)
    (P : CharPoly B) : ℕ → CharPoly B
  | 0 => charPolyOne hB
  | k + 1 => charPolyMul hB P (charPolyPow hB P k)

lemma charPolyPow_eval {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime)
    (P : CharPoly B) (k : ℕ) (χ : ℕ → ℤ) :
    (charPolyPow hB P k).eval χ = (P.eval χ) ^ k := by
  induction k with
  | zero => simp [charPolyPow, charPolyOne_eval]
  | succ k ih => rw [charPolyPow, charPolyMul_eval, ih, pow_succ']

lemma charPolyPow_length {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime)
    (P : CharPoly B) (k : ℕ) :
    (charPolyPow hB P k).length ≤ (max 1 P.length) ^ k := by
  induction k with
  | zero => simp [charPolyPow, charPolyOne_length]
  | succ k ih =>
      rw [charPolyPow, pow_succ']
      exact (charPolyMul_length hB P _).trans (Nat.mul_le_mul (le_max_right 1 _) ih)

lemma charPolyPow_coeffNorm {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime)
    (P : CharPoly B) (k : ℕ) :
    (charPolyPow hB P k).coeffNorm ≤ P.coeffNorm ^ k := by
  induction k with
  | zero => simp [charPolyPow, charPolyOne_coeffNorm]
  | succ k ih =>
      rw [charPolyPow, pow_succ']
      have hPnn : 0 ≤ P.coeffNorm := Finset.sum_nonneg fun _ _ => abs_nonneg _
      exact (charPolyMul_coeffNorm hB P _).trans (mul_le_mul_of_nonneg_left ih hPnn)

/-- Linear character polynomial `∑_{p ∈ S} c p · χ(p)` on a finite set of primes `S` disjoint from `B`. -/
def charPolyPrimeLin {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∉ B) (c : ℕ → ℝ) : CharPoly B where
  supp := S
  coeff := c
  coprime_B := by
    intro p hp
    obtain ⟨hp_prime, hpB⟩ := hS p hp
    refine ⟨hp_prime.one_le, fun q hqB hqp => ?_⟩
    rcases hp_prime.eq_one_or_self_of_dvd q hqp with rfl | rfl
    · exact (hB 1 hqB).ne_one rfl
    · exact hpB hqB

/-- Agreement of `P.indepMean E r` with finite-product `indepExp E r S` whenever every
`n ∈ P.supp` has all its prime factors in `S`. -/
theorem charPoly_indepMean_eq_indepExp (E : ShortEllipticCurve) (r : Fin 2)
    {B S : Finset ℕ} (hS : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2)
    (P : CharPoly B) (hsupp : ∀ n ∈ P.supp, n.primeFactors ⊆ S) :
    P.indepMean E r = indepExp E r S (fun assign => P.eval (extAssign S assign)) := by
  unfold CharPoly.indepMean CharPoly.eval
  have hswap :
      indepExp E r S (fun assign =>
          ∑ n ∈ P.supp, P.coeff n * ∏ p ∈ n.primeFactors, (extAssign S assign p : ℝ) ^ (n.factorization p)) =
        ∑ n ∈ P.supp, P.coeff n *
          indepExp E r S (fun assign =>
            ∏ p ∈ n.primeFactors, (extAssign S assign p : ℝ) ^ (n.factorization p)) := by
    unfold indepExp
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro assign _; ring
  rw [hswap]
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  have hsub := hsupp n hn
  -- Extend the product over n.primeFactors to S by putting exponent 0 (value 1) outside n.primeFactors
  have hprod_S : ∀ assign : S → Fin 3,
      (∏ p ∈ n.primeFactors, (extAssign S assign p : ℝ) ^ (n.factorization p)) =
        ∏ p : S, (if p.1 ∈ n.primeFactors then (val3 (assign p) : ℝ) ^ (n.factorization p.1) else 1) := by
    intro assign
    have hRHS :
        (∏ p : S, (if p.1 ∈ n.primeFactors then (val3 (assign p) : ℝ) ^ (n.factorization p.1) else 1)) =
          ∏ p ∈ S, (if p ∈ n.primeFactors then (extAssign S assign p : ℝ) ^ (n.factorization p) else 1) := by
      rw [← Finset.prod_attach S]
      apply Finset.prod_congr rfl
      intro ⟨p, hp⟩ _
      simp [extAssign, hp]
    rw [hRHS]
    symm
    rw [← Finset.prod_subset hsub]
    · apply Finset.prod_congr rfl; intro p hp; simp [hp]
    · intro p _ hpnot; simp [hpnot]
  rw [show (fun assign : S → Fin 3 =>
        ∏ p ∈ n.primeFactors, (extAssign S assign p : ℝ) ^ (n.factorization p)) =
      (fun assign : S → Fin 3 =>
        ∏ p : S, (if p.1 ∈ n.primeFactors then (val3 (assign p) : ℝ) ^ (n.factorization p.1) else 1)) from
      funext hprod_S]
  rw [indepExp_prod_coords E r S (fun p x => if p ∈ n.primeFactors then (x : ℝ) ^ (n.factorization p) else 1)]
  unfold indepMonomialExp
  symm
  rw [← Finset.prod_subset hsub]
  · apply Finset.prod_congr rfl
    intro p hp; simp [hp]
  · intro p hpS hpnot
    simp only [hpnot, ↓reduceIte]
    unfold indepExpSingle
    simp only [mul_one]
    exact probR_sum_one E r (hS p hpS).1 (hS p hpS).2

end ShaTwistTails.Proofs
