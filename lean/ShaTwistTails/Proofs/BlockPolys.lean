/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.BlockWeights
public import ShaTwistTails.Proofs.CharPolyAlg
public import ShaTwistTails.Proofs.CharPolyOps
public import ShaTwistTails.Proofs.TaylorBlock

/-!
# Block character polynomials, size bounds, and independent means (Section 5.1)

Constructs `CharPoly B` representations for:
- `polyBlockP`, `polyBlockD`, `polyBlockS`;
- `polyBlockWNorm` (`W_i / Z_i`);
- `polyBlockB_re`, `polyBlockB_im` (real/imaginary parts of `B_i(τ) = T_{m_i}(i τ S_i)`);
- `polyBlockR` (`R_i`), `polyBlockU` (`U_i`), `polyBlockOneAddSq` (`1 + S_i²`), `polyBlockV` (`V_i`).

Proves:
- `charPolyMul_indepMean_of_disjoint` (multiplicativity of `indepMean` on disjoint prime sets);
- Uniform length and coefficient-norm bounds `≤ X^{C_3 m_i θ_i}` (`C_3 = 40`);
- Independent expectation bounds `\eqref{eq:ru}` and `\eqref{eq:badpoly}`:
  `E_r[W_i/Z_i * R_i] ≤ e^{-m_i}`, `E_r[W_i/Z_i * U_i] ≤ C_2` (`i > 1`),
  `E_r[W_i/Z_i * V_i * (1 + S_i²)] ≤ e^{-m_i}`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace ShaTwistTails.Proofs

/-! ## 1. Additional `CharPoly` combinators & prime-support tracking -/

/-- Zero character polynomial. -/
def charPolyZero {B : Finset ℕ} : CharPoly B where
  supp := ∅
  coeff := fun _ => 0
  coprime_B := by intro n hn; exact (Finset.notMem_empty n hn).elim

lemma charPolyZero_eval {B : Finset ℕ} (χ : ℕ → ℤ) : (charPolyZero (B := B)).eval χ = 0 := by
  simp [charPolyZero, CharPoly.eval]

lemma charPolyZero_length {B : Finset ℕ} : (charPolyZero (B := B)).length = 0 := by
  simp [charPolyZero, CharPoly.length]

lemma charPolyZero_coeffNorm {B : Finset ℕ} : (charPolyZero (B := B)).coeffNorm = 0 := by
  simp [charPolyZero, CharPoly.coeffNorm]

/-- Prime-support predicate: every `n ∈ P.supp` has all its prime factors in `S`. -/
def _root_.ShaTwistTails.CharPoly.supportedIn {B : Finset ℕ} (P : CharPoly B) (S : Finset ℕ) : Prop :=
  ∀ n ∈ P.supp, n.primeFactors ⊆ S

lemma charPolyZero_supportedIn {B : Finset ℕ} (S : Finset ℕ) :
    (charPolyZero (B := B)).supportedIn S := by
  intro n hn; exact (Finset.notMem_empty n hn).elim

lemma charPolyOne_supportedIn {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (S : Finset ℕ) :
    (charPolyOne hB).supportedIn S := by
  intro n hn; rw [charPolyOne] at hn; simp only [Finset.mem_singleton] at hn; subst hn; simp

lemma charPolySmul_supportedIn {B : Finset ℕ} {c : ℝ} {P : CharPoly B} {S : Finset ℕ}
    (hP : P.supportedIn S) : (charPolySmul c P).supportedIn S := hP

lemma charPolyAdd_supportedIn {B : Finset ℕ} {P Q : CharPoly B} {S : Finset ℕ}
    (hP : P.supportedIn S) (hQ : Q.supportedIn S) : (charPolyAdd P Q).supportedIn S := by
  intro n hn
  rcases Finset.mem_union.mp hn with h | h
  · exact hP n h
  · exact hQ n h

lemma charPolyMul_supportedIn {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime)
    {P Q : CharPoly B} {S₁ S₂ : Finset ℕ}
    (hP : P.supportedIn S₁) (hQ : Q.supportedIn S₂) :
    (charPolyMul hB P Q).supportedIn (S₁ ∪ S₂) := by
  intro m hm
  rcases Finset.mem_image.mp hm with ⟨⟨a, b⟩, hab, rfl⟩
  rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
  have ha0 : a ≠ 0 := Nat.ne_of_gt (P.coprime_B a ha).1
  have hb0 : b ≠ 0 := Nat.ne_of_gt (Q.coprime_B b hb).1
  rw [Nat.primeFactors_mul ha0 hb0]
  exact Finset.union_subset_union (hP a ha) (hQ b hb)

lemma charPolyMul_supportedIn_same {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime)
    {P Q : CharPoly B} {S : Finset ℕ} (hP : P.supportedIn S) (hQ : Q.supportedIn S) :
    (charPolyMul hB P Q).supportedIn S := by
  simpa using charPolyMul_supportedIn hB hP hQ

lemma charPolyPow_supportedIn {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime)
    {P : CharPoly B} {S : Finset ℕ} (hP : P.supportedIn S) (k : ℕ) :
    (charPolyPow hB P k).supportedIn S := by
  induction k with
  | zero => exact charPolyOne_supportedIn hB S
  | succ k ih => exact charPolyMul_supportedIn_same hB hP ih

lemma charPolyOne_supportedAbove {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (x : ℝ) :
    (charPolyOne hB).supportedAbove x := by
  intro n hn; rw [charPolyOne] at hn; simp only [Finset.mem_singleton] at hn; subst hn; simp

lemma charPolySmul_supportedAbove {B : Finset ℕ} {c : ℝ} {P : CharPoly B} {x : ℝ}
    (hP : P.supportedAbove x) : (charPolySmul c P).supportedAbove x := hP

lemma charPolyMul_supportedAbove {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime)
    {P Q : CharPoly B} {x : ℝ} (hP : P.supportedAbove x) (hQ : Q.supportedAbove x) :
    (charPolyMul hB P Q).supportedAbove x := by
  intro m hm p hp
  rcases Finset.mem_image.mp hm with ⟨⟨a, b⟩, hab, rfl⟩
  rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
  have ha0 : a ≠ 0 := Nat.ne_of_gt (P.coprime_B a ha).1
  have hb0 : b ≠ 0 := Nat.ne_of_gt (Q.coprime_B b hb).1
  rw [Nat.primeFactors_mul ha0 hb0, Finset.mem_union] at hp
  rcases hp with h | h
  · exact hP a ha p h
  · exact hQ b hb p h

lemma charPoly_supportedAbove_of_supportedIn {B : Finset ℕ} {P : CharPoly B} {S : Finset ℕ} {x : ℝ}
    (hP : P.supportedIn S) (hS : ∀ p ∈ S, x < (p : ℝ)) : P.supportedAbove x :=
  fun n hn p hp => hS p (hP n hn hp)

/-- `indepMean` of `charPolySmul`. -/
lemma charPolySmul_indepMean {B : Finset ℕ} (E : ShortEllipticCurve) (r : Fin 2)
    (c : ℝ) (P : CharPoly B) :
    (charPolySmul c P).indepMean E r = c * P.indepMean E r := by
  unfold charPolySmul CharPoly.indepMean
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring

/-- Multiplicativity of `indepMean` for two `CharPoly`s supported on disjoint sets of good primes! -/
theorem charPolyMul_indepMean_of_disjoint (E : ShortEllipticCurve) (r : Fin 2)
    {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    {P Q : CharPoly B} {S₁ S₂ : Finset ℕ}
    (hP : P.supportedIn S₁) (hQ : Q.supportedIn S₂)
    (hS₁ : ∀ p ∈ S₁, p.Prime ∧ p ∉ B) (hS₂ : ∀ p ∈ S₂, p.Prime ∧ p ∉ B)
    (hdisj : Disjoint S₁ S₂) :
    (charPolyMul hB P Q).indepMean E r = P.indepMean E r * Q.indepMean E r := by
  have hgood : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ∉ B) → ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2 := by
    intro S hS p hp; obtain ⟨hpr, hpB⟩ := hS p hp
    have hne2 : p ≠ 2 := fun h => hpB (h ▸ h2B)
    have := hpr.two_le; exact ⟨by omega, hhasse p hpr hpB⟩
  have hS12 : ∀ p ∈ S₁ ∪ S₂, p.Prime ∧ p ∉ B := fun p hp =>
    (Finset.mem_union.mp hp).elim (hS₁ p) (hS₂ p)
  rw [charPoly_indepMean_eq_indepExp E r (hgood (S₁ ∪ S₂) hS12) (charPolyMul hB P Q)
        (charPolyMul_supportedIn hB hP hQ),
      charPoly_indepMean_eq_indepExp E r (hgood S₁ hS₁) P hP,
      charPoly_indepMean_eq_indepExp E r (hgood S₂ hS₂) Q hQ]
  have heval_split : ∀ a : (S₁ ∪ S₂ : Finset ℕ) → Fin 3,
      (charPolyMul hB P Q).eval (extAssign (S₁ ∪ S₂) a) =
        P.eval (extAssign S₁ (fun p => a ⟨p.1, Finset.mem_union_left S₂ p.2⟩)) *
        Q.eval (extAssign S₂ (fun p => a ⟨p.1, Finset.mem_union_right S₁ p.2⟩)) := by
    intro a
    rw [charPolyMul_eval]
    congr 1
    · unfold CharPoly.eval; apply Finset.sum_congr rfl; intro n hn
      congr 1; apply Finset.prod_congr rfl; intro p hp
      have hp1 : p ∈ S₁ := hP n hn hp
      simp [extAssign, hp1, Finset.mem_union_left S₂ hp1]
    · unfold CharPoly.eval; apply Finset.sum_congr rfl; intro n hn
      congr 1; apply Finset.prod_congr rfl; intro p hp
      have hp2 : p ∈ S₂ := hQ n hn hp
      simp [extAssign, hp2, Finset.mem_union_right S₁ hp2]
  simp_rw [heval_split]
  exact indepExp_union_disjoint E r hdisj
    (fun a => P.eval (extAssign S₁ a)) (fun a => Q.eval (extAssign S₂ a))

/-- Multiplicativity of `indepMean` when `P` is supported on primes `≤ x` and `Q.supportedAbove x`! -/
theorem charPolyMul_indepMean_of_cut (E : ShortEllipticCurve) (r : Fin 2)
    {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    {P Q : CharPoly B} {S₁ : Finset ℕ} {x : ℝ}
    (hP : P.supportedIn S₁) (hS₁ : ∀ p ∈ S₁, p.Prime ∧ p ∉ B ∧ (p : ℝ) ≤ x)
    (hQ : Q.supportedAbove x) :
    (charPolyMul hB P Q).indepMean E r = P.indepMean E r * Q.indepMean E r := by
  let S₂ := Q.supp.biUnion Nat.primeFactors
  have hQ_in : Q.supportedIn S₂ := fun n hn p hp => Finset.mem_biUnion.mpr ⟨n, hn, hp⟩
  have hS₂ : ∀ p ∈ S₂, p.Prime ∧ p ∉ B := by
    intro p hp
    obtain ⟨n, hn, hpn⟩ := Finset.mem_biUnion.mp hp
    refine ⟨Nat.prime_of_mem_primeFactors hpn, fun hpB => ?_⟩
    exact (Q.coprime_B n hn).2 p hpB (Nat.dvd_of_mem_primeFactors hpn)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨n, hn, hpn⟩ := Finset.mem_biUnion.mp hp2
    have hle := (hS₁ p hp1).2.2
    have hgt := hQ n hn p hpn
    linarith
  exact charPolyMul_indepMean_of_disjoint E r hB h2B hhasse hP hQ_in
    (fun p hp => ⟨(hS₁ p hp).1, (hS₁ p hp).2.1⟩) hS₂ hdisj

/-- Finite range sum `∑_{k=0}^{n-1} f k` of `CharPoly B`s. -/
noncomputable def charPolyRangeSum {B : Finset ℕ} : (n : ℕ) → (ℕ → CharPoly B) → CharPoly B
  | 0, _ => charPolyZero
  | n + 1, f => charPolyAdd (charPolyRangeSum n f) (f n)

lemma charPolyRangeSum_eval {B : Finset ℕ} (n : ℕ) (f : ℕ → CharPoly B) (χ : ℕ → ℤ) :
    (charPolyRangeSum n f).eval χ = ∑ k ∈ Finset.range n, (f k).eval χ := by
  induction n with
  | zero => simp [charPolyRangeSum, charPolyZero_eval]
  | succ n ih => rw [charPolyRangeSum, charPolyAdd_eval, ih, Finset.sum_range_succ]

lemma charPolyRangeSum_length {B : Finset ℕ} (n : ℕ) (f : ℕ → CharPoly B) (L : ℕ)
    (hf : ∀ k < n, (f k).length ≤ L) :
    (charPolyRangeSum n f).length ≤ L := by
  induction n with
  | zero => simp [charPolyRangeSum, charPolyZero_length]
  | succ n ih =>
      rw [charPolyRangeSum]
      exact (charPolyAdd_length _ _).trans (max_le (ih fun k hk => hf k (by omega)) (hf n (Nat.lt_succ_self n)))

lemma charPolyRangeSum_coeffNorm {B : Finset ℕ} (n : ℕ) (f : ℕ → CharPoly B) :
    (charPolyRangeSum n f).coeffNorm ≤ ∑ k ∈ Finset.range n, (f k).coeffNorm := by
  induction n with
  | zero => simp [charPolyRangeSum, charPolyZero_coeffNorm]
  | succ n ih =>
      rw [charPolyRangeSum, Finset.sum_range_succ]
      exact (charPolyAdd_coeffNorm _ _).trans (add_le_add ih le_rfl)

lemma charPolyRangeSum_supportedIn {B : Finset ℕ} (n : ℕ) (f : ℕ → CharPoly B) (S : Finset ℕ)
    (hf : ∀ k < n, (f k).supportedIn S) :
    (charPolyRangeSum n f).supportedIn S := by
  induction n with
  | zero => exact charPolyZero_supportedIn S
  | succ n ih =>
      exact charPolyAdd_supportedIn (ih fun k hk => hf k (by omega)) (hf n (Nat.lt_succ_self n))

/-- Prime-square linear combination `∑_{p ∈ S} c p · χ(p)^2` on a finite set of primes `S` disjoint from `B`. -/
noncomputable def charPolyPrimeSq {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∉ B) (c : ℕ → ℝ) : CharPoly B where
  supp := S.image (fun p => p ^ 2)
  coeff := fun m => c (Nat.sqrt m)
  coprime_B := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
    obtain ⟨hpr, hpB⟩ := hS p hp
    refine ⟨Nat.one_le_pow 2 p hpr.pos, fun q hqB hq => ?_⟩
    have hqp : q ∣ p := (hB q hqB).dvd_of_dvd_pow hq
    rcases hpr.eq_one_or_self_of_dvd q hqp with rfl | rfl
    · exact (hB 1 hqB).ne_one rfl
    · exact hpB hqB

lemma charPolyPrimeSq_eval {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∉ B) (c : ℕ → ℝ) (χ : ℕ → ℤ) :
    (charPolyPrimeSq hB S hS c).eval χ = ∑ p ∈ S, c p * (χ p : ℝ) ^ 2 := by
  unfold charPolyPrimeSq CharPoly.eval
  dsimp only
  rw [Finset.sum_image (fun a _ b _ hab => by
    have := congrArg Nat.sqrt hab; simpa [sq, Nat.sqrt_eq] using this)]
  apply Finset.sum_congr rfl; intro p hp
  have hpr := (hS p hp).1
  rw [show (p ^ 2).sqrt = p by rw [sq, Nat.sqrt_eq], Nat.primeFactors_pow p (by norm_num : 2 ≠ 0), hpr.primeFactors,
    Finset.prod_singleton, Nat.factorization_pow, Finsupp.smul_apply, hpr.factorization_self,
    smul_eq_mul, mul_one]

lemma charPolyPrimeSq_supportedIn {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∉ B) (c : ℕ → ℝ) :
    (charPolyPrimeSq hB S hS c).supportedIn S := by
  intro m hm
  rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
  have hpr := (hS p hp).1
  rw [Nat.primeFactors_pow p (by norm_num : 2 ≠ 0), hpr.primeFactors]
  exact Finset.singleton_subset_iff.mpr hp

lemma charPolyPrimeSq_length {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∉ B) (c : ℕ → ℝ) {L : ℕ} (hL : ∀ p ∈ S, p ≤ L) :
    (charPolyPrimeSq hB S hS c).length ≤ L ^ 2 := by
  unfold charPolyPrimeSq CharPoly.length
  dsimp only
  rw [Finset.sup_le_iff]
  intro m hm
  rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
  exact Nat.pow_le_pow_left (hL p hp) 2

lemma charPolyPrimeSq_coeffNorm {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∉ B) (c : ℕ → ℝ) :
    (charPolyPrimeSq hB S hS c).coeffNorm = ∑ p ∈ S, |c p| := by
  unfold charPolyPrimeSq CharPoly.coeffNorm
  dsimp only
  rw [Finset.sum_image (fun a _ b _ hab => by
    have := congrArg Nat.sqrt hab; simpa [sq, Nat.sqrt_eq] using this)]
  apply Finset.sum_congr rfl; intro p _; rw [sq, Nat.sqrt_eq]

lemma charPolyPrimeLin_eval' {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∉ B) (c : ℕ → ℝ) (χ : ℕ → ℤ) :
    (charPolyPrimeLin hB S hS c).eval χ = ∑ p ∈ S, c p * (χ p : ℝ) := by
  unfold charPolyPrimeLin CharPoly.eval
  dsimp only
  apply Finset.sum_congr rfl; intro p hp
  have hpr := (hS p hp).1
  rw [hpr.primeFactors, Finset.prod_singleton, hpr.factorization_self, pow_one]

lemma charPolyPrimeLin_supportedIn {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∉ B) (c : ℕ → ℝ) :
    (charPolyPrimeLin hB S hS c).supportedIn S := by
  intro p hp
  rw [(hS p hp).1.primeFactors]
  exact Finset.singleton_subset_iff.mpr hp

lemma charPolyPrimeLin_length {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∉ B) (c : ℕ → ℝ) {L : ℕ} (hL : ∀ p ∈ S, p ≤ L) :
    (charPolyPrimeLin hB S hS c).length ≤ L := by
  unfold charPolyPrimeLin CharPoly.length
  dsimp only
  rw [Finset.sup_le_iff]; exact hL

lemma charPolyPrimeLin_coeffNorm {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∉ B) (c : ℕ → ℝ) :
    (charPolyPrimeLin hB S hS c).coeffNorm = ∑ p ∈ S, |c p| := rfl

/-! ## 2. Block polynomials `P_i`, `D_i`, `S_i`, `T_m(P)`, `W_i / Z_i`, `B_i(τ)`, `R_i`, `U_i`, `V_i` -/

/-- `CharPoly` for `blockP E B X j i`. -/
noncomputable def polyBlockP (E : ShortEllipticCurve) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) (X : ℝ) (j i : ℕ) : CharPoly B :=
  let S := primeBlock B X i
  let hS : ∀ p ∈ S, p.Prime ∧ p ∉ B := fun p hp => primeBlock_mem_props hp
  charPolyAdd
    (charPolyPrimeLin hB S hS fun p => E.ap p / Real.sqrt (p : ℝ) * wSmooth (blockX X j) p)
    (charPolyPrimeSq hB S hS fun p => ((E.ap p) ^ 2 - 2) / (2 * (p : ℝ)) * wSmooth (blockX X j) (p ^ 2))

lemma polyBlockP_eval (E : ShortEllipticCurve) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) (X : ℝ) (j i : ℕ) (χ : ℕ → ℤ) :
    (polyBlockP E B hB X j i).eval χ = blockP E B X j i χ := by
  unfold polyBlockP blockP
  rw [charPolyAdd_eval, charPolyPrimeLin_eval', charPolyPrimeSq_eval, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro p _; ring

lemma polyBlockP_supportedIn (E : ShortEllipticCurve) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) (X : ℝ) (j i : ℕ) :
    (polyBlockP E B hB X j i).supportedIn (primeBlock B X i) :=
  charPolyAdd_supportedIn (charPolyPrimeLin_supportedIn _ _ _ _) (charPolyPrimeSq_supportedIn _ _ _ _)

/-- `CharPoly` for `blockD E B X i = ∑_{p ∈ B_i} log c_p - ∑_{p ∈ B_i} (log c_p) χ(p)^2`. -/
noncomputable def polyBlockD (E : ShortEllipticCurve) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) (X : ℝ) (i : ℕ) : CharPoly B :=
  let S := primeBlock B X i
  let hS : ∀ p ∈ S, p.Prime ∧ p ∉ B := fun p hp => primeBlock_mem_props hp
  charPolyAdd
    (charPolySmul (∑ p ∈ S, Real.log (E.cp p : ℝ)) (charPolyOne hB))
    (charPolyPrimeSq hB S hS fun p => -Real.log (E.cp p : ℝ))

lemma polyBlockD_eval (E : ShortEllipticCurve) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) (X : ℝ) (i : ℕ) (χ : ℕ → ℤ) :
    (polyBlockD E B hB X i).eval χ = blockD E B X i χ := by
  unfold polyBlockD blockD
  rw [charPolyAdd_eval, charPolySmul_eval, charPolyOne_eval, mul_one, charPolyPrimeSq_eval,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro p _; ring

lemma polyBlockD_supportedIn (E : ShortEllipticCurve) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) (X : ℝ) (i : ℕ) :
    (polyBlockD E B hB X i).supportedIn (primeBlock B X i) :=
  charPolyAdd_supportedIn (charPolySmul_supportedIn (charPolyOne_supportedIn hB _))
    (charPolyPrimeSq_supportedIn _ _ _ _)

/-- `CharPoly` for `blockS E B X lam j i = P_i - lam * D_i`. -/
noncomputable def polyBlockS (E : ShortEllipticCurve) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) (X lam : ℝ) (j i : ℕ) : CharPoly B :=
  charPolyAdd (polyBlockP E B hB X j i) (charPolySmul (-lam) (polyBlockD E B hB X i))

lemma polyBlockS_eval (E : ShortEllipticCurve) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) (X lam : ℝ) (j i : ℕ) (χ : ℕ → ℤ) :
    (polyBlockS E B hB X lam j i).eval χ = blockS E B X lam j i χ := by
  unfold polyBlockS blockS
  rw [charPolyAdd_eval, polyBlockP_eval, charPolySmul_eval, polyBlockD_eval]; ring

lemma polyBlockS_supportedIn (E : ShortEllipticCurve) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) (X lam : ℝ) (j i : ℕ) :
    (polyBlockS E B hB X lam j i).supportedIn (primeBlock B X i) :=
  charPolyAdd_supportedIn (polyBlockP_supportedIn _ _ _ _ _ _)
    (charPolySmul_supportedIn (polyBlockD_supportedIn _ _ _ _ _))

/-- Size bounds for `polyBlockP`, `polyBlockD`, `polyBlockS` on `primeBlock B X i` (`x_i ≥ 3`). -/
lemma polyBlockPDS_sizes (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    {X lam : ℝ} (hX : 16 ≤ X) (hH : 240 ≤ logLog X) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {j i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    let xi := blockX X i
    ((polyBlockP E B hB X j i).length : ℝ) ≤ xi ^ 2 ∧
    (polyBlockP E B hB X j i).coeffNorm ≤ 4 * xi ∧
    ((polyBlockD E B hB X i).length : ℝ) ≤ xi ^ 2 ∧
    (polyBlockD E B hB X i).coeffNorm ≤ 4 * xi ∧
    ((polyBlockS E B hB X lam j i).length : ℝ) ≤ xi ^ 2 ∧
    (polyBlockS E B hB X lam j i).coeffNorm ≤ 8 * xi := by
  intro xi
  have hxi3 : 3 ≤ xi := blockX_ge_three hX hH hi
  have hxj3 : 3 ≤ blockX X j := blockX_ge_three hX hH (le_trans hi hij)
  let S := primeBlock B X i
  have hS_le : ∀ p ∈ S, p ≤ ⌊xi⌋₊ := fun p hp => by
    dsimp only [S] at hp
    unfold primeBlock at hp
    have hlt := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1).1
    dsimp only [xi]; omega
  have hS_card : (S.card : ℝ) ≤ xi := by
    have hsub : S ⊆ Finset.Icc 1 ⌊xi⌋₊ := fun p hp =>
      Finset.mem_Icc.mpr ⟨(primeBlock_mem_props hp).1.one_le, hS_le p hp⟩
    have hc : S.card ≤ ⌊xi⌋₊ := by
      have := Finset.card_le_card hsub; simpa [Nat.card_Icc] using this
    exact le_trans (by exact_mod_cast hc) (Nat.floor_le (by linarith))
  have hfl_sq : ((⌊xi⌋₊ ^ 2 : ℕ) : ℝ) ≤ xi ^ 2 := by
    push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) 2
  have hfl_le_sq : ⌊xi⌋₊ ≤ ⌊xi⌋₊ ^ 2 := by nlinarith
  have h1_le_sq : 1 ≤ ⌊xi⌋₊ ^ 2 := by
    have : 1 ≤ ⌊xi⌋₊ := Nat.le_floor (by norm_num; linarith)
    nlinarith
  -- Length bounds
  have hPlen : (polyBlockP E B hB X j i).length ≤ ⌊xi⌋₊ ^ 2 :=
    (charPolyAdd_length _ _).trans (max_le
      ((charPolyPrimeLin_length _ _ _ _ hS_le).trans hfl_le_sq)
      (charPolyPrimeSq_length _ _ _ _ hS_le))
  have hDlen : (polyBlockD E B hB X i).length ≤ ⌊xi⌋₊ ^ 2 :=
    (charPolyAdd_length _ _).trans (max_le
      (by rw [charPolySmul_length, charPolyOne_length]; exact h1_le_sq)
      (charPolyPrimeSq_length _ _ _ _ hS_le))
  have hSlen : (polyBlockS E B hB X lam j i).length ≤ ⌊xi⌋₊ ^ 2 :=
    (charPolyAdd_length _ _).trans (max_le hPlen (by rw [charPolySmul_length]; exact hDlen))
  -- CoeffNorm bounds
  have hPcn : (polyBlockP E B hB X j i).coeffNorm ≤ 4 * xi := by
    refine (charPolyAdd_coeffNorm _ _).trans ?_
    rw [charPolyPrimeLin_coeffNorm, charPolyPrimeSq_coeffNorm]
    have h1 : ∑ p ∈ S, |E.ap p / Real.sqrt (p : ℝ) * wSmooth (blockX X j) p| ≤ 2 * (S.card : ℝ) := by
      calc _ ≤ ∑ _p ∈ S, (2 : ℝ) := by
            apply Finset.sum_le_sum; intro p hp
            obtain ⟨hpr, _⟩ := primeBlock_mem_props hp
            obtain ⟨hp3, hap⟩ := primeBlock_good h2B hhasse hp
            have hwnn := wSmooth_nonneg (blockX X j) p
            have hwle := wSmooth_le_one (x := blockX X j) (by linarith) hpr.one_le
            have hsq1 : 1 ≤ Real.sqrt (p : ℝ) := by
              simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.one_le)
            rw [abs_mul, abs_div, abs_of_pos (by linarith : 0 < Real.sqrt (p : ℝ)), abs_of_nonneg hwnn]
            calc |E.ap p| / Real.sqrt (p : ℝ) * wSmooth (blockX X j) p
                ≤ (2 / 1) * 1 := mul_le_mul (div_le_div₀ (by norm_num) hap (by norm_num) hsq1) hwle hwnn (by positivity)
              _ = 2 := by norm_num
        _ = 2 * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : ∑ p ∈ S, |((E.ap p) ^ 2 - 2) / (2 * (p : ℝ)) * wSmooth (blockX X j) (p ^ 2)| ≤ 1 * (S.card : ℝ) := by
      calc _ ≤ ∑ _p ∈ S, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro p hp
            obtain ⟨hpr, _⟩ := primeBlock_mem_props hp
            obtain ⟨hp3, hap⟩ := primeBlock_good h2B hhasse hp
            have hwnn := wSmooth_nonneg (blockX X j) (p ^ 2)
            have hwle := wSmooth_le_one (x := blockX X j) (by linarith) (Nat.one_le_pow 2 p hpr.pos)
            have hap2 : |(E.ap p) ^ 2 - 2| ≤ 2 := by
              have hsq : (E.ap p) ^ 2 ≤ 4 := by
                have := sq_le_sq.mpr (show |E.ap p| ≤ |(2 : ℝ)| by simpa using hap); linarith
              rw [abs_le]; constructor <;> linarith [sq_nonneg (E.ap p)]
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
            rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (p : ℝ)), abs_of_nonneg hwnn]
            calc _ ≤ (2 / 2) * 1 := mul_le_mul (div_le_div₀ (by norm_num) hap2 (by norm_num) (by linarith))
                  hwle hwnn (by positivity)
              _ = 1 := by norm_num
        _ = 1 * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have hDcn : (polyBlockD E B hB X i).coeffNorm ≤ 4 * xi := by
    refine (charPolyAdd_coeffNorm _ _).trans ?_
    rw [charPolySmul_coeffNorm, charPolyOne_coeffNorm, mul_one, charPolyPrimeSq_coeffNorm]
    have hlog_bd : ∀ p ∈ S, 0 ≤ Real.log (E.cp p : ℝ) ∧ Real.log (E.cp p : ℝ) ≤ 2 := by
      intro p hp; obtain ⟨hpr, hpB⟩ := primeBlock_mem_props hp
      have hcpp := hcp p hpr hpB
      refine ⟨Real.log_nonneg (by rcases hcpp with h | h | h <;> rw [h] <;> norm_num), ?_⟩
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
      have hcp_pos : (0 : ℝ) < (E.cp p : ℝ) := by rcases hcpp with h | h | h <;> rw [h] <;> norm_num
      have hle4 : (E.cp p : ℝ) ≤ 4 := by rcases hcpp with h | h | h <;> rw [h] <;> norm_num
      simpa using Real.log_le_log hcp_pos (le_trans hle4 h4)
    have hsum_le : ∑ p ∈ S, Real.log (E.cp p : ℝ) ≤ 2 * (S.card : ℝ) := by
      calc _ ≤ ∑ _p ∈ S, (2 : ℝ) := Finset.sum_le_sum fun p hp => (hlog_bd p hp).2
        _ = 2 * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hsum_nn : 0 ≤ ∑ p ∈ S, Real.log (E.cp p : ℝ) := Finset.sum_nonneg fun p hp => (hlog_bd p hp).1
    have h2 : ∑ p ∈ S, |-Real.log (E.cp p : ℝ)| = ∑ p ∈ S, Real.log (E.cp p : ℝ) := by
      apply Finset.sum_congr rfl; intro p hp; rw [abs_neg, abs_of_nonneg (hlog_bd p hp).1]
    rw [abs_of_nonneg hsum_nn, h2]; linarith
  have hScn : (polyBlockS E B hB X lam j i).coeffNorm ≤ 8 * xi := by
    refine (charPolyAdd_coeffNorm _ _).trans ?_
    rw [charPolySmul_coeffNorm, abs_neg, abs_of_nonneg hlam0]
    have hDnn : 0 ≤ (polyBlockD E B hB X i).coeffNorm := Finset.sum_nonneg fun _ _ => abs_nonneg _
    nlinarith
  exact ⟨le_trans (by exact_mod_cast hPlen) hfl_sq, hPcn,
    le_trans (by exact_mod_cast hDlen) hfl_sq, hDcn,
    le_trans (by exact_mod_cast hSlen) hfl_sq, hScn⟩

/-- Taylor polynomial `T_m(P) = ∑_{h=0}^m (1/h!) P^h` as a `CharPoly B`. -/
noncomputable def polyTaylor {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime)
    (m : ℕ) (P : CharPoly B) : CharPoly B :=
  charPolyRangeSum (m + 1) fun h =>
    charPolySmul ((Nat.factorial h : ℝ)⁻¹) (charPolyPow hB P h)

lemma polyTaylor_eval {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (m : ℕ) (P : CharPoly B) (χ : ℕ → ℤ) :
    (polyTaylor hB m P).eval χ = taylorPoly m (P.eval χ) := by
  unfold polyTaylor taylorPoly
  rw [charPolyRangeSum_eval]
  apply Finset.sum_congr rfl; intro h _
  rw [charPolySmul_eval, charPolyPow_eval, inv_mul_eq_div]

lemma polyTaylor_supportedIn {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) {m : ℕ} {P : CharPoly B} {S : Finset ℕ}
    (hP : P.supportedIn S) : (polyTaylor hB m P).supportedIn S :=
  charPolyRangeSum_supportedIn _ _ S fun h _ => charPolySmul_supportedIn (charPolyPow_supportedIn hB hP h)

lemma polyTaylor_length {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (m : ℕ) (P : CharPoly B) :
    (polyTaylor hB m P).length ≤ (max 1 P.length) ^ m :=
  charPolyRangeSum_length _ _ _ fun h hh => by
    rw [charPolySmul_length]
    exact (charPolyPow_length hB P h).trans (Nat.pow_le_pow_right (le_max_left 1 _) (by omega))

lemma polyTaylor_coeffNorm {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (m : ℕ) (P : CharPoly B) :
    (polyTaylor hB m P).coeffNorm ≤ 3 * (max 1 P.coeffNorm) ^ m := by
  refine (charPolyRangeSum_coeffNorm _ _).trans ?_
  have hsum_inv : ∑ h ∈ Finset.range (m + 1), (Nat.factorial h : ℝ)⁻¹ ≤ 3 := by
    have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) (m + 1)
    have h2 : ∑ h ∈ Finset.range (m + 1), (Nat.factorial h : ℝ)⁻¹ =
        ∑ h ∈ Finset.range (m + 1), (1 : ℝ) ^ h / (Nat.factorial h : ℝ) := by
      apply Finset.sum_congr rfl; intro h _; simp [one_div]
    rw [h2]; linarith [Real.exp_one_lt_d9]
  calc ∑ h ∈ Finset.range (m + 1), (charPolySmul ((Nat.factorial h : ℝ)⁻¹) (charPolyPow hB P h)).coeffNorm
      ≤ ∑ h ∈ Finset.range (m + 1), (Nat.factorial h : ℝ)⁻¹ * (max 1 P.coeffNorm) ^ m := by
        apply Finset.sum_le_sum; intro h hh
        rw [charPolySmul_coeffNorm, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
        have hPnn : 0 ≤ P.coeffNorm := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hle : h ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
        calc (charPolyPow hB P h).coeffNorm ≤ P.coeffNorm ^ h := charPolyPow_coeffNorm hB P h
          _ ≤ (max 1 P.coeffNorm) ^ h := pow_le_pow_left₀ hPnn (le_max_right 1 _) h
          _ ≤ (max 1 P.coeffNorm) ^ m := pow_le_pow_right₀ (le_max_left 1 _) hle
    _ = (∑ h ∈ Finset.range (m + 1), (Nat.factorial h : ℝ)⁻¹) * (max 1 P.coeffNorm) ^ m :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 3 * (max 1 P.coeffNorm) ^ m := mul_le_mul_of_nonneg_right hsum_inv (by positivity)

/-- `CharPoly` for `blockWNorm E B X u lam r j i = W_i / Z_i`. -/
noncomputable def polyBlockWNorm (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X u lam : ℝ) (r : Fin 2) (j i : ℕ) : CharPoly B :=
  let m := blockM (logLog X) i
  charPolySmul ((blockZ E B X u lam r j i)⁻¹)
    (charPolyMul hB
      (polyTaylor hB m (charPolySmul (u - (r.1 : ℝ)) (polyBlockP E B hB X j i)))
      (polyTaylor hB m (charPolySmul (-u * lam) (polyBlockD E B hB X i))))

lemma polyBlockWNorm_eval (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X u lam : ℝ) (r : Fin 2) (j i : ℕ) (χ : ℕ → ℤ) :
    (polyBlockWNorm E B hB X u lam r j i).eval χ = blockWNorm E B X u lam r j i χ := by
  unfold polyBlockWNorm blockWNorm blockW
  rw [charPolySmul_eval, charPolyMul_eval, polyTaylor_eval, polyTaylor_eval,
    charPolySmul_eval, charPolySmul_eval, polyBlockP_eval, polyBlockD_eval, inv_mul_eq_div]

lemma polyBlockWNorm_supportedIn (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X u lam : ℝ) (r : Fin 2) (j i : ℕ) :
    (polyBlockWNorm E B hB X u lam r j i).supportedIn (primeBlock B X i) :=
  charPolySmul_supportedIn (charPolyMul_supportedIn_same hB
    (polyTaylor_supportedIn hB (charPolySmul_supportedIn (polyBlockP_supportedIn _ _ _ _ _ _)))
    (polyTaylor_supportedIn hB (charPolySmul_supportedIn (polyBlockD_supportedIn _ _ _ _ _))))

lemma polyBlockWNorm_nonneg (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (X u lam : ℝ) (r : Fin 2) (j i : ℕ) :
    (polyBlockWNorm E B hB X u lam r j i).nonnegOnAssign := by
  intro χ _
  rw [polyBlockWNorm_eval]; unfold blockWNorm
  exact div_nonneg (blockW_pos E B X u lam r j i χ).le (blockZ_pos E B h2B hhasse X u lam r j i).le

lemma polyBlockWNorm_indepMean (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (X u lam : ℝ) (r : Fin 2) (j i : ℕ) :
    (polyBlockWNorm E B hB X u lam r j i).indepMean E r = 1 := by
  rw [charPoly_indepMean_eq_indepExp E r (fun p hp => primeBlock_good h2B hhasse hp)
    (polyBlockWNorm E B hB X u lam r j i) (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)]
  simp_rw [polyBlockWNorm_eval]
  unfold blockWNorm
  simp_rw [div_eq_inv_mul]
  rw [indepExp_const_mul]
  exact inv_mul_cancel₀ (blockZ_pos E B h2B hhasse X u lam r j i).ne'

/-- Real and imaginary parts of `B_i(τ) = taylorPolyC m_i (I * τ * S_i)` as `CharPoly B`s. -/
noncomputable def polyBlockB_re (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X lam : ℝ) (j i : ℕ) (τ : ℝ) : CharPoly B :=
  let m := blockM (logLog X) i
  let S_poly := polyBlockS E B hB X lam j i
  charPolyRangeSum (m + 1) fun h =>
    if Even h then
      charPolySmul (((-1 : ℝ) ^ (h / 2) * τ ^ h) / (Nat.factorial h : ℝ)) (charPolyPow hB S_poly h)
    else charPolyZero

noncomputable def polyBlockB_im (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X lam : ℝ) (j i : ℕ) (τ : ℝ) : CharPoly B :=
  let m := blockM (logLog X) i
  let S_poly := polyBlockS E B hB X lam j i
  charPolyRangeSum (m + 1) fun h =>
    if Odd h then
      charPolySmul (((-1 : ℝ) ^ (h / 2) * τ ^ h) / (Nat.factorial h : ℝ)) (charPolyPow hB S_poly h)
    else charPolyZero

lemma polyBlockB_eval (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X lam : ℝ) (j i : ℕ) (τ : ℝ) (χ : ℕ → ℤ) :
    ((polyBlockB_re E B hB X lam j i τ).eval χ : ℂ) +
      ((polyBlockB_im E B hB X lam j i τ).eval χ : ℂ) * Complex.I =
      taylorPolyC (blockM (logLog X) i) (Complex.I * (τ : ℂ) * (blockS E B X lam j i χ : ℂ)) := by
  unfold polyBlockB_re polyBlockB_im taylorPolyC
  rw [charPolyRangeSum_eval, charPolyRangeSum_eval, Complex.ofReal_sum, Complex.ofReal_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro h _
  have hIpow : ∀ n : ℕ, (Complex.I : ℂ) ^ n =
      if Even n then (((-1 : ℝ) ^ (n / 2) : ℝ) : ℂ) else (((-1 : ℝ) ^ (n / 2) : ℝ) : ℂ) * Complex.I := by
    intro n
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [if_pos ⟨k, rfl⟩, show k + k = 2 * k by omega, Nat.mul_div_cancel_left k (by norm_num : 0 < 2),
        pow_mul, Complex.I_sq]; push_cast; rfl
    · rw [if_neg (by intro ⟨m, hm⟩; omega),
        show (2 * k + 1) / 2 = k by omega, pow_succ, pow_mul, Complex.I_sq]; push_cast; ring
  have hpow_split : (Complex.I * (τ : ℂ) * (blockS E B X lam j i χ : ℂ)) ^ h =
      Complex.I ^ h * ((τ ^ h * (blockS E B X lam j i χ) ^ h : ℝ) : ℂ) := by
    rw [mul_pow, mul_pow]; push_cast; ring
  rw [hpow_split, hIpow h]
  rcases Nat.even_or_odd h with hev | hodd
  · have hnot : ¬ Odd h := Nat.not_odd_iff_even.mpr hev
    rw [if_pos hev, if_neg hnot, if_pos hev, charPolyZero_eval, Complex.ofReal_zero, zero_mul, add_zero,
      charPolySmul_eval, charPolyPow_eval, polyBlockS_eval]
    push_cast; ring
  · have hnot : ¬ Even h := Nat.not_even_iff_odd.mpr hodd
    rw [if_neg hnot, if_pos hodd, if_neg hnot, charPolyZero_eval, Complex.ofReal_zero, zero_add,
      charPolySmul_eval, charPolyPow_eval, polyBlockS_eval]
    push_cast; ring

lemma polyBlockB_re_supportedIn (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X lam : ℝ) (j i : ℕ) (τ : ℝ) :
    (polyBlockB_re E B hB X lam j i τ).supportedIn (primeBlock B X i) :=
  charPolyRangeSum_supportedIn _ _ _ fun h _ => by
    split_ifs
    · exact charPolySmul_supportedIn (charPolyPow_supportedIn hB (polyBlockS_supportedIn _ _ _ _ _ _ _) h)
    · exact charPolyZero_supportedIn _

lemma polyBlockB_im_supportedIn (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X lam : ℝ) (j i : ℕ) (τ : ℝ) :
    (polyBlockB_im E B hB X lam j i τ).supportedIn (primeBlock B X i) :=
  charPolyRangeSum_supportedIn _ _ _ fun h _ => by
    split_ifs
    · exact charPolySmul_supportedIn (charPolyPow_supportedIn hB (polyBlockS_supportedIn _ _ _ _ _ _ _) h)
    · exact charPolyZero_supportedIn _

/-- `CharPoly` for `R_i = C_R^{m_i} (1 + S_i^{m_i + 2}) / (m_i - 2)!`. -/
noncomputable def polyBlockR (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X lam : ℝ) (j i : ℕ) (C_R : ℝ) : CharPoly B :=
  let m := blockM (logLog X) i
  charPolySmul (C_R ^ m / (Nat.factorial (m - 2) : ℝ))
    (charPolyAdd (charPolyOne hB) (charPolyPow hB (polyBlockS E B hB X lam j i) (m + 2)))

lemma polyBlockR_eval (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X lam : ℝ) (j i : ℕ) (C_R : ℝ) (χ : ℕ → ℤ) :
    (polyBlockR E B hB X lam j i C_R).eval χ =
      C_R ^ (blockM (logLog X) i) / (Nat.factorial (blockM (logLog X) i - 2) : ℝ) *
        (1 + (blockS E B X lam j i χ) ^ (blockM (logLog X) i + 2)) := by
  unfold polyBlockR
  rw [charPolySmul_eval, charPolyAdd_eval, charPolyOne_eval, charPolyPow_eval, polyBlockS_eval]

lemma polyBlockR_supportedIn (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X lam : ℝ) (j i : ℕ) (C_R : ℝ) :
    (polyBlockR E B hB X lam j i C_R).supportedIn (primeBlock B X i) :=
  charPolySmul_supportedIn (charPolyAdd_supportedIn (charPolyOne_supportedIn hB _)
    (charPolyPow_supportedIn hB (polyBlockS_supportedIn _ _ _ _ _ _ _) _))

lemma polyBlockR_nonneg (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X lam : ℝ) (j i : ℕ) {C_R : ℝ} (hCR : 0 ≤ C_R) :
    (polyBlockR E B hB X lam j i C_R).nonnegOnAssign := by
  intro χ _
  rw [polyBlockR_eval]
  obtain ⟨k, hk⟩ := blockM_even (logLog X) i
  have hpow_nn : 0 ≤ (blockS E B X lam j i χ) ^ (blockM (logLog X) i + 2) := by
    rw [hk, show k + k + 2 = 2 * (k + 1) by omega, pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  exact mul_nonneg (div_nonneg (pow_nonneg hCR _) (Nat.cast_nonneg _)) (by linarith)

/-- `CharPoly` for `1 + S_i²`. -/
noncomputable def polyBlockOneAddSq (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X lam : ℝ) (j i : ℕ) : CharPoly B :=
  charPolyAdd (charPolyOne hB) (charPolyPow hB (polyBlockS E B hB X lam j i) 2)

lemma polyBlockOneAddSq_eval (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X lam : ℝ) (j i : ℕ) (χ : ℕ → ℤ) :
    (polyBlockOneAddSq E B hB X lam j i).eval χ = 1 + (blockS E B X lam j i χ) ^ 2 := by
  unfold polyBlockOneAddSq
  rw [charPolyAdd_eval, charPolyOne_eval, charPolyPow_eval, polyBlockS_eval]

lemma polyBlockOneAddSq_supportedIn (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X lam : ℝ) (j i : ℕ) :
    (polyBlockOneAddSq E B hB X lam j i).supportedIn (primeBlock B X i) :=
  charPolyAdd_supportedIn (charPolyOne_supportedIn hB _)
    (charPolyPow_supportedIn hB (polyBlockS_supportedIn _ _ _ _ _ _ _) 2)

lemma polyBlockOneAddSq_nonneg (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X lam : ℝ) (j i : ℕ) :
    (polyBlockOneAddSq E B hB X lam j i).nonnegOnAssign := by
  intro χ _; rw [polyBlockOneAddSq_eval]; positivity

/-- `CharPoly` for `U_i = C_U * (1 + S_i²) + R_i`. -/
noncomputable def polyBlockU (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X lam : ℝ) (j i : ℕ) (C_U C_R : ℝ) : CharPoly B :=
  charPolyAdd (charPolySmul C_U (polyBlockOneAddSq E B hB X lam j i))
    (polyBlockR E B hB X lam j i C_R)

lemma polyBlockU_eval (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X lam : ℝ) (j i : ℕ) (C_U C_R : ℝ) (χ : ℕ → ℤ) :
    (polyBlockU E B hB X lam j i C_U C_R).eval χ =
      C_U * (1 + (blockS E B X lam j i χ) ^ 2) + (polyBlockR E B hB X lam j i C_R).eval χ := by
  unfold polyBlockU; rw [charPolyAdd_eval, charPolySmul_eval, polyBlockOneAddSq_eval]

lemma polyBlockU_supportedIn (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X lam : ℝ) (j i : ℕ) (C_U C_R : ℝ) :
    (polyBlockU E B hB X lam j i C_U C_R).supportedIn (primeBlock B X i) :=
  charPolyAdd_supportedIn (charPolySmul_supportedIn (polyBlockOneAddSq_supportedIn _ _ _ _ _ _ _))
    (polyBlockR_supportedIn _ _ _ _ _ _ _ _)

lemma polyBlockU_nonneg (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X lam : ℝ) (j i : ℕ) {C_U C_R : ℝ} (hCU : 0 ≤ C_U) (hCR : 0 ≤ C_R) :
    (polyBlockU E B hB X lam j i C_U C_R).nonnegOnAssign := by
  intro χ hχ
  rw [polyBlockU_eval]
  exact add_nonneg (mul_nonneg hCU (by positivity)) (polyBlockR_nonneg E B hB X lam j i hCR χ hχ)

/-- `CharPoly` for `V_i = (C₀ P_i / m_i)^{m_i} + (C₀ D_i / m_i)^{m_i}`. -/
noncomputable def polyBlockV (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X : ℝ) (j i : ℕ) (C₀ : ℝ) : CharPoly B :=
  let m := blockM (logLog X) i
  charPolyAdd
    (charPolyPow hB (charPolySmul (C₀ / (m : ℝ)) (polyBlockP E B hB X j i)) m)
    (charPolyPow hB (charPolySmul (C₀ / (m : ℝ)) (polyBlockD E B hB X i)) m)

lemma polyBlockV_eval (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X : ℝ) (j i : ℕ) (C₀ : ℝ) (χ : ℕ → ℤ) :
    (polyBlockV E B hB X j i C₀).eval χ =
      (C₀ / (blockM (logLog X) i : ℝ) * blockP E B X j i χ) ^ (blockM (logLog X) i) +
      (C₀ / (blockM (logLog X) i : ℝ) * blockD E B X i χ) ^ (blockM (logLog X) i) := by
  unfold polyBlockV
  rw [charPolyAdd_eval, charPolyPow_eval, charPolyPow_eval, charPolySmul_eval, charPolySmul_eval,
    polyBlockP_eval, polyBlockD_eval]

lemma polyBlockV_supportedIn (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X : ℝ) (j i : ℕ) (C₀ : ℝ) :
    (polyBlockV E B hB X j i C₀).supportedIn (primeBlock B X i) :=
  charPolyAdd_supportedIn
    (charPolyPow_supportedIn hB (charPolySmul_supportedIn (polyBlockP_supportedIn _ _ _ _ _ _)) _)
    (charPolyPow_supportedIn hB (charPolySmul_supportedIn (polyBlockD_supportedIn _ _ _ _ _)) _)

lemma polyBlockV_nonneg (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (X : ℝ) (j i : ℕ) (C₀ : ℝ) :
    (polyBlockV E B hB X j i C₀).nonnegOnAssign := by
  intro χ _
  rw [polyBlockV_eval]
  obtain ⟨k, hk⟩ := blockM_even (logLog X) i
  rw [hk, show k + k = 2 * k by omega, pow_mul, pow_mul]
  exact add_nonneg (pow_nonneg (sq_nonneg _) k) (pow_nonneg (sq_nonneg _) k)

lemma polyBlockV_ge_one_of_bad (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    {X : ℝ} (hH : 0 < logLog X) (j i : ℕ) {C₀ : ℝ} (hC0 : 0 < C₀) (χ : ℕ → ℤ)
    (hbad : (blockM (logLog X) i : ℝ) / C₀ < |blockP E B X j i χ| ∨
            (blockM (logLog X) i : ℝ) / C₀ < blockD E B X i χ) :
    1 ≤ (polyBlockV E B hB X j i C₀).eval χ := by
  rw [polyBlockV_eval]
  obtain ⟨k, hk⟩ := blockM_even (logLog X) i
  have hm_pos : (0 : ℝ) < (blockM (logLog X) i : ℝ) := by
    have := blockM_ge_two hH i; positivity
  have hnn1 : 0 ≤ (C₀ / (blockM (logLog X) i : ℝ) * blockP E B X j i χ) ^ (blockM (logLog X) i) := by
    rw [hk, show k + k = 2 * k by omega, pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hnn2 : 0 ≤ (C₀ / (blockM (logLog X) i : ℝ) * blockD E B X i χ) ^ (blockM (logLog X) i) := by
    rw [hk, show k + k = 2 * k by omega, pow_mul]; exact pow_nonneg (sq_nonneg _) k
  rcases hbad with hP | hD
  · have h1 : 1 ≤ |C₀ / (blockM (logLog X) i : ℝ) * blockP E B X j i χ| := by
      rw [abs_mul, abs_of_pos (div_pos hC0 hm_pos)]
      have hmul := mul_le_mul_of_nonneg_left hP.le (div_pos hC0 hm_pos).le
      have hsimp : C₀ / (blockM (logLog X) i : ℝ) * ((blockM (logLog X) i : ℝ) / C₀) = 1 := by
        field_simp [hC0.ne', hm_pos.ne']
      linarith
    have h1sq : 1 ≤ |C₀ / (blockM (logLog X) i : ℝ) * blockP E B X j i χ| ^ 2 := by nlinarith
    have hpow : 1 ≤ (C₀ / (blockM (logLog X) i : ℝ) * blockP E B X j i χ) ^ (blockM (logLog X) i) := by
      rw [hk, show k + k = 2 * k by omega, pow_mul, ← sq_abs]
      exact one_le_pow₀ (by simpa [hk, two_mul] using h1sq)
    linarith
  · have h1 : 1 ≤ C₀ / (blockM (logLog X) i : ℝ) * blockD E B X i χ := by
      have hmul := mul_le_mul_of_nonneg_left hD.le (div_pos hC0 hm_pos).le
      have hsimp : C₀ / (blockM (logLog X) i : ℝ) * ((blockM (logLog X) i : ℝ) / C₀) = 1 := by
        field_simp [hC0.ne', hm_pos.ne']
      linarith
    have hpow : 1 ≤ (C₀ / (blockM (logLog X) i : ℝ) * blockD E B X i χ) ^ (blockM (logLog X) i) :=
      one_le_pow₀ h1
    linarith

/-! ## 3. Independent mean bounds `\eqref{eq:ru}` and `\eqref{eq:badpoly}` -/

/-- Elementary factorial/exponential domination: for `A > 0` and `x ≥ 0`,
`x^n ≤ n! / A^n * exp(A x)`. -/
lemma pow_le_factorial_div_mul_exp {A x : ℝ} (hA : 0 < A) (hx : 0 ≤ x) (n : ℕ) :
    x ^ n ≤ (Nat.factorial n : ℝ) / A ^ n * Real.exp (A * x) := by
  have h1 := Real.pow_div_factorial_le_exp (A * x) (mul_nonneg hA.le hx) n
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))] at h1
  have hdiv := div_le_div_of_nonneg_right h1 (pow_pos hA n).le
  rw [mul_div_cancel_left₀ _ (pow_pos hA n).ne'] at hdiv
  calc x ^ n ≤ Real.exp (A * x) * (Nat.factorial n : ℝ) / A ^ n := hdiv
    _ = (Nat.factorial n : ℝ) / A ^ n * Real.exp (A * x) := by ring

set_option maxHeartbeats 800000 in
/-- Independent mean bounds for `R_i`, `U_i`, `(1 + S_i²)`, and `V_i (1 + S_i²)` under `W_i / Z_i`
for any fixed `C_R ≥ 1`, `C_U ≥ 1`, `C₀ ≥ 1`, with `δ`-uniform constants `C_2, C_5 ≥ 1`! -/
theorem polyBlock_mean_bounds (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    (primes : PrimeSumCitedInput E B) {K C_R C_U C₀ : ℝ}
    (hK : 1 ≤ K) (hCR : 1 ≤ C_R) (hCU : 1 ≤ C_U) (hC0 : 1 ≤ C₀) :
    ∃ (δ₀ C₂ C₅ : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧ 1 ≤ C₂ ∧ 1 ≤ C₅ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
          ∀ u lam : ℝ, 0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
          ∀ r : Fin 2,
          let J := blockJ (logLog X) δ
          ∀ j i : ℕ, 1 ≤ i → i ≤ j → j ≤ J →
            let Wp := polyBlockWNorm E B hB X u lam r j i
            let Rp := polyBlockR E B hB X lam j i C_R
            let Up := polyBlockU E B hB X lam j i C_U C_R
            let Sq := polyBlockOneAddSq E B hB X lam j i
            let Vp := polyBlockV E B hB X j i C₀
            (charPolyMul hB Wp Rp).indepMean E r ≤ Real.exp (-(blockM (logLog X) i : ℝ)) ∧
            (charPolyMul hB (charPolyMul hB Wp Vp) Sq).indepMean E r ≤
              Real.exp (-(blockM (logLog X) i : ℝ)) ∧
            (1 < i →
              (charPolyMul hB Wp Up).indepMean E r ≤ C₂ ∧
              (charPolyMul hB Wp Sq).indepMean E r ≤ C₅) := by
  obtain ⟨δ₁, _, _, hδ1_pos, hδ1_le14, _, _, _, hpart2⟩ :=
    lem_4_1_parts_1_2 E B h2B hhasse hcp primes hK
  -- Choose A large enough that:
  -- 1. C_R / A ≤ e^{-3} (for R_i)
  -- 2. C₀ * e / A ≤ e^{-3} (for V_i)
  let A : ℝ := max (C_R * Real.exp 4) (C₀ * Real.exp 5) + 4
  have hA_pos : 0 < A := by positivity
  obtain ⟨C_A, hCA_pos, hmomA⟩ := hpart2 A hA_pos
  obtain ⟨C_1, hC1_pos, hmom1⟩ := hpart2 2 (by norm_num)
  -- Choose δ₀ ≤ δ₁ small enough that for all m ≥ δ₀^(-3/4):
  --   C_A * 100 * m^4 * exp(-3 m) ≤ exp(-m)  (i.e. 100 * C_A ≤ exp(m) since m^4 ≤ 24 * exp(m)!)
  let M_min : ℝ := max (max 20 (2 * C_R * Real.exp 5)) (Real.log (1 + 2400 * C_A) + 4)
  let δ₀ : ℝ := min δ₁ (M_min ^ (-(4 / 3 : ℝ)))
  have hδ0_pos : 0 < δ₀ := lt_min hδ1_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hδ0_le14 : δ₀ ≤ 1 / 4 := le_trans (min_le_left _ _) hδ1_le14
  let C₅ : ℝ := 1 + 2 * C_1
  let C₂ : ℝ := C_U * C₅ + 1
  refine ⟨δ₀, C₂, C₅, hδ0_pos, hδ0_le14, by dsimp only [C₂, C₅]; nlinarith, by dsimp only [C₅]; linarith, ?_⟩
  intro δ hδ_pos hδ_le
  obtain ⟨X₁, hX1_16, hmomA_X⟩ := hmomA δ hδ_pos (le_trans hδ_le (min_le_left _ _))
  obtain ⟨X₂, hX2_16, hmom1_X⟩ := hmom1 δ hδ_pos (le_trans hδ_le (min_le_left _ _))
  let H_req : ℝ := max 240 (C_A + Real.log (1 + 2400) + 20)
  let X₀ : ℝ := max (max X₁ X₂) (Real.exp (Real.exp H_req))
  refine ⟨X₀, le_trans hX1_16 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro X hX u lam hu0 huK hlam0 hlam1 r J j i hi hij hjJ Wp Rp Up Sq Vp
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX16 : 16 ≤ X := le_trans hX1_16 hX1
  have hH_ge : H_req ≤ logLog X := by
    have h1 : Real.exp (Real.exp H_req) ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp H_req ≤ Real.log X := by have := Real.log_le_log (Real.exp_pos _) h1; simpa using this
    have := Real.log_le_log (Real.exp_pos _) h2; simpa [logLog] using this
  have hH240 : 240 ≤ logLog X := le_trans (le_max_left _ _) hH_ge
  let S := primeBlock B X i
  have hS_gd : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp => primeBlock_good h2B hhasse hp
  let m := blockM (logLog X) i
  have hm_ge_Mmin : M_min ≤ (m : ℝ) := by
    have hth : blockTheta (logLog X) i ≤ δ₀ :=
      le_trans (le_trans (blockTheta_mono (by linarith) (le_trans hij hjJ))
        (blockTheta_blockJ_le (by linarith) hδ_pos (by omega))) hδ_le
    have h1 : δ₀ ^ (-(3 / 4 : ℝ)) ≤ (m : ℝ) :=
      le_trans (Real.rpow_le_rpow_of_nonpos (blockTheta_pos (by linarith) i) hth (by norm_num))
        (blockM_ge_theta_rpow (by linarith) i)
    have h2 : M_min ≤ δ₀ ^ (-(3 / 4 : ℝ)) := by
      have h3 := Real.rpow_le_rpow_of_nonpos hδ0_pos (min_le_right δ₁ _) (by norm_num : (-(3 / 4 : ℝ)) ≤ 0)
      rw [← Real.rpow_mul (by positivity)] at h3
      have : (-(4 / 3 : ℝ)) * (-(3 / 4 : ℝ)) = 1 := by norm_num
      rw [this, Real.rpow_one] at h3; exact h3
    linarith
  have hm20 : (20 : ℝ) ≤ (m : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm_ge_Mmin
  have hm_CR : 2 * C_R * Real.exp 5 ≤ (m : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm_ge_Mmin
  have hm2 : 2 ≤ m := blockM_ge_two (by linarith) i
  -- Key helper: (m + 2)! / (m - 2)! ≤ (m + 2)^4 ≤ 2 * m^4 ≤ 48 * exp(m)
  have hfac_ratio : (Nat.factorial (m + 2) : ℝ) / (Nat.factorial (m - 2) : ℝ) ≤ 48 * Real.exp (m : ℝ) := by
    have hm_sub : m - 2 + 4 = m + 2 := by omega
    have hfac_eq : Nat.factorial (m + 2) = (m + 2) * (m + 1) * m * (m - 1) * Nat.factorial (m - 2) := by
      have hm_eq : m = (m - 2) + 2 := by omega
      have h1 : Nat.factorial ((m - 2) + 4) =
          ((m - 2) + 4) * ((m - 2) + 3) * ((m - 2) + 2) * ((m - 2) + 1) * Nat.factorial (m - 2) := by
        simp only [Nat.factorial_succ]; ring
      have heq1 : m + 2 = (m - 2) + 4 := by omega
      have heq2 : m + 1 = (m - 2) + 3 := by omega
      have heq3 : m - 1 = (m - 2) + 1 := by omega
      rw [heq1, h1, ← heq1, ← heq2, ← hm_eq, ← heq3]
    have hpos_f : (0 : ℝ) < (Nat.factorial (m - 2) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [hfac_eq]; push_cast
    rw [mul_div_cancel_right₀ _ hpos_f.ne']
    have hsub1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have h4 : ((m : ℝ) + 2) * ((m : ℝ) + 1) * (m : ℝ) * ((m - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ 4 := by
      have h1 : (m : ℝ) + 2 ≤ (11 / 10 : ℝ) * (m : ℝ) := by linarith
      have h2 : (m : ℝ) + 1 ≤ (11 / 10 : ℝ) * (m : ℝ) := by linarith
      have h12 : ((m : ℝ) + 2) * ((m : ℝ) + 1) ≤ ((11 / 10 : ℝ) * (m : ℝ)) * ((11 / 10 : ℝ) * (m : ℝ)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have h34 : (m : ℝ) * ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hsub1 (Nat.cast_nonneg m)
      have hall := mul_le_mul h12 h34 (by positivity) (by positivity)
      have hm4_nn : (0 : ℝ) ≤ (m : ℝ) ^ 4 := by positivity
      linarith [show ((11 / 10 : ℝ) * (m : ℝ)) * ((11 / 10 : ℝ) * (m : ℝ)) * ((m : ℝ) * (m : ℝ)) =
        (121 / 100 : ℝ) * (m : ℝ) ^ 4 by ring,
        show ((m : ℝ) + 2) * ((m : ℝ) + 1) * ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) =
        ((m : ℝ) + 2) * ((m : ℝ) + 1) * (m : ℝ) * ((m - 1 : ℕ) : ℝ) by ring]
    have hm4_exp : (m : ℝ) ^ 4 ≤ 24 * Real.exp (m : ℝ) := by
      have h := Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) 4
      have h4f : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [h4f, div_le_iff₀ (by norm_num)] at h; linarith
    linarith
  have hmomA_i := hmomA_X X hX1 u lam hu0 huK hlam0 hlam1 r j i hi hij hjJ
  have hmom1_i := hmom1_X X hX2 u lam hu0 huK hlam0 hlam1 r j i hi hij hjJ
  -- Helper: bound E_r[W_i/Z_i * exp(A (|P_i| + D_i))] * 2400 * exp(-3 m) ≤ exp(-m)
  have habsorb :
      2400 * Real.exp (-(3 * (m : ℝ))) *
        indepExp E r S (fun assign =>
          let χ := extAssign S assign
          blockWNorm E B X u lam r j i χ *
            Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ))) ≤
      Real.exp (-(m : ℝ)) := by
    by_cases hi1 : i = 1
    · rw [if_pos hi1] at hmomA_i
      have hm1_ge : (logLog X) ^ 3 ≤ (m : ℝ) := by subst hi1; exact blockM_one_ge (by linarith)
      have hH_big : C_A + Real.log (1 + 2400) + 20 ≤ logLog X := le_trans (le_max_right _ _) hH_ge
      have h2400 : (2400 : ℝ) ≤ Real.exp (logLog X) := by
        have h1 : Real.log (1 + 2400) ≤ logLog X := by linarith
        calc (2400 : ℝ) ≤ 1 + 2400 := by norm_num
          _ = Real.exp (Real.log (1 + 2400)) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp (logLog X) := Real.exp_le_exp.mpr h1
      calc _ ≤ Real.exp (logLog X) * Real.exp (-(3 * (m : ℝ))) * Real.exp (C_A * logLog X) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2400 (Real.exp_pos _).le) hmomA_i.2
              (indepExp_nonneg E r S hS_gd fun a => mul_nonneg (div_nonneg (blockW_pos E B X u lam r j i _).le
                (blockZ_pos E B h2B hhasse X u lam r j i).le) (Real.exp_pos _).le) (by positivity)
        _ = Real.exp (logLog X + -(3 * (m : ℝ)) + C_A * logLog X) := by rw [← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp (-(m : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hlog2400_nn : 0 ≤ Real.log (1 + 2400) := Real.log_nonneg (by norm_num)
            have h1 : (C_A + 1) * logLog X ≤ (logLog X) ^ 2 := by nlinarith only [hH_big, hH240, hCA_pos, hlog2400_nn]
            have h2 : (logLog X) ^ 2 ≤ (logLog X) ^ 3 := by nlinarith only [hH240]
            nlinarith only [h1, h2, hm1_ge, hH240, hCA_pos]
    · rw [if_neg hi1] at hmomA_i
      have h2400 : 2400 * C_A ≤ Real.exp (2 * (m : ℝ)) := by
        have h1 : Real.log (1 + 2400 * C_A) ≤ 2 * (m : ℝ) := by
          have := le_trans (le_max_right _ _) hm_ge_Mmin; linarith
        calc 2400 * C_A ≤ 1 + 2400 * C_A := by linarith
          _ = Real.exp (Real.log (1 + 2400 * C_A)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (2 * (m : ℝ)) := Real.exp_le_exp.mpr h1
      calc _ ≤ 2400 * Real.exp (-(3 * (m : ℝ))) * C_A := mul_le_mul_of_nonneg_left hmomA_i.2 (by positivity)
        _ = (2400 * C_A) * Real.exp (-(3 * (m : ℝ))) := by ring
        _ ≤ Real.exp (2 * (m : ℝ)) * Real.exp (-(3 * (m : ℝ))) := mul_le_mul_of_nonneg_right h2400 (Real.exp_pos _).le
        _ = Real.exp (-(m : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  -- 1. Bound E_r[W_i/Z_i * R_i] ≤ exp(-m_i)
  have hR_bd : (charPolyMul hB Wp Rp).indepMean E r ≤ Real.exp (-(m : ℝ)) := by
    rw [charPoly_indepMean_eq_indepExp E r hS_gd (charPolyMul hB Wp Rp)
      (charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
        (polyBlockR_supportedIn _ _ _ _ _ _ _ _))]
    refine le_trans (indepExp_mono E r S hS_gd (g := fun assign =>
      2400 * Real.exp (-(3 * (m : ℝ))) *
        (blockWNorm E B X u lam r j i (extAssign S assign) *
          Real.exp (A * (|blockP E B X j i (extAssign S assign)| + blockD E B X i (extAssign S assign))))) ?_) ?_
    · intro assign
      rw [charPolyMul_eval, polyBlockWNorm_eval, polyBlockR_eval]
      set χ := extAssign S assign
      have hW_nn : 0 ≤ blockWNorm E B X u lam r j i χ :=
        div_nonneg (blockW_pos E B X u lam r j i χ).le (blockZ_pos E B h2B hhasse X u lam r j i).le
      have hχ : ∀ p : ℕ, χ p = 0 ∨ χ p = 1 ∨ χ p = -1 := extAssign_values S assign
      have hDnn := blockD_nonneg E B hcp X i χ hχ
      have hS_le : |blockS E B X lam j i χ| ≤ |blockP E B X j i χ| + blockD E B X i χ := by
        unfold blockS
        have := abs_sub (blockP E B X j i χ) (lam * blockD E B X i χ)
        rw [abs_mul, abs_of_nonneg hlam0, abs_of_nonneg hDnn] at this; nlinarith only [this, hlam0, hlam1, hDnn]
      have hSpow : (blockS E B X lam j i χ) ^ (m + 2) ≤
          (Nat.factorial (m + 2) : ℝ) / A ^ (m + 2) * Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)) := by
        have h1 : (blockS E B X lam j i χ) ^ (m + 2) ≤ (|blockP E B X j i χ| + blockD E B X i χ) ^ (m + 2) := by
          obtain ⟨k, hk⟩ := blockM_even (logLog X) i
          have heq : (blockS E B X lam j i χ) ^ (m + 2) = |blockS E B X lam j i χ| ^ (m + 2) := by
            dsimp only [m]; rw [hk, show k + k + 2 = 2 * (k + 1) by omega, pow_mul, pow_mul, sq_abs]
          rw [heq]; exact pow_le_pow_left₀ (abs_nonneg _) hS_le _
        exact le_trans h1 (pow_le_factorial_div_mul_exp hA_pos (by positivity) (m + 2))
      have hCR_A : C_R / A ≤ Real.exp (-4) := by
        rw [Real.exp_neg, ← one_div, div_le_div_iff₀ hA_pos (Real.exp_pos 4), one_mul]
        have : C_R * Real.exp 4 ≤ A := by dsimp only [A]; linarith [le_max_left (C_R * Real.exp 4) (C₀ * Real.exp 5)]
        exact this
      have hA_ge1 : 1 ≤ A := by
        dsimp only [A]
        have h1 : 0 ≤ max (C_R * Real.exp 4) (C₀ * Real.exp 5) :=
          le_trans (by positivity) (le_max_left _ _)
        linarith
      have hpt_R : C_R ^ m / (Nat.factorial (m - 2) : ℝ) * (1 + (blockS E B X lam j i χ) ^ (m + 2)) ≤
          2400 * Real.exp (-(3 * (m : ℝ))) * Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)) := by
        have h1_term : C_R ^ m / (Nat.factorial (m - 2) : ℝ) ≤ 48 * Real.exp (-(3 * (m : ℝ))) := by
          have hstirl := div_exp_pow_le_factorial (m - 2)
          have hm2_ge : C_R * Real.exp 5 ≤ ((m - 2 : ℕ) : ℝ) := by
            have hsub : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub hm2]; norm_num
            rw [hsub]; linarith [Real.exp_pos 5]
          have hbase : C_R * Real.exp 4 ≤ ((m - 2 : ℕ) : ℝ) / Real.exp 1 := by
            rw [le_div_iff₀ (Real.exp_pos 1)]
            have he5 : Real.exp 4 * Real.exp 1 = Real.exp 5 := by rw [← Real.exp_add]; norm_num
            rw [mul_assoc, he5]; exact hm2_ge
          have hpow_fac : (C_R * Real.exp 4) ^ (m - 2) ≤ (Nat.factorial (m - 2) : ℝ) :=
            le_trans (pow_le_pow_left₀ (by positivity) hbase (m - 2)) hstirl
          have hCR_pow : C_R ^ m = C_R ^ 2 * C_R ^ (m - 2) := by
            rw [← pow_add, show 2 + (m - 2) = m by omega]
          have hfac_pos : (0 : ℝ) < (Nat.factorial (m - 2) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
          have hdiv1 : C_R ^ m / (Nat.factorial (m - 2) : ℝ) ≤ C_R ^ 2 * Real.exp (-(4 * ((m - 2 : ℕ) : ℝ))) := by
            rw [hCR_pow]
            calc C_R ^ 2 * C_R ^ (m - 2) / (Nat.factorial (m - 2) : ℝ)
                ≤ C_R ^ 2 * C_R ^ (m - 2) / (C_R * Real.exp 4) ^ (m - 2) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_fac
              _ = C_R ^ 2 * (Real.exp 4 ^ (m - 2))⁻¹ := by
                  rw [mul_pow, div_eq_mul_inv, mul_inv]
                  have hne : C_R ^ (m - 2) ≠ 0 := by positivity
                  field_simp [hne]
              _ = C_R ^ 2 * Real.exp (-(4 * ((m - 2 : ℕ) : ℝ))) := by
                  rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 2; ring
          have hsub : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub hm2]; norm_num
          rw [hsub] at hdiv1
          have hCR2_e8 : C_R ^ 2 * Real.exp 8 ≤ 2 * Real.exp (m : ℝ) := by
            have h1 : C_R * Real.exp 4 ≤ (m : ℝ) := by
              have : Real.exp 4 ≤ Real.exp 5 := Real.exp_le_exp.mpr (by norm_num)
              nlinarith only [hm_CR, hCR, this, Real.exp_pos 4]
            have h2 : (C_R * Real.exp 4) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
            have h3 : (C_R * Real.exp 4) ^ 2 = C_R ^ 2 * Real.exp 8 := by
              rw [mul_pow, ← Real.exp_nat_mul]; norm_num
            have h4 : (m : ℝ) ^ 2 ≤ 2 * Real.exp (m : ℝ) := by
              have h := Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) 2
              have h2f : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
              rw [h2f, div_le_iff₀ (by norm_num)] at h; linarith
            linarith
          calc C_R ^ m / (Nat.factorial (m - 2) : ℝ)
              ≤ C_R ^ 2 * Real.exp (-(4 * ((m : ℝ) - 2))) := hdiv1
            _ = (C_R ^ 2 * Real.exp 8) * Real.exp (-(4 * (m : ℝ))) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ (2 * Real.exp (m : ℝ)) * Real.exp (-(4 * (m : ℝ))) :=
                mul_le_mul_of_nonneg_right hCR2_e8 (Real.exp_pos _).le
            _ = 2 * Real.exp (-(3 * (m : ℝ))) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ 48 * Real.exp (-(3 * (m : ℝ))) := by linarith [Real.exp_pos (-(3 * (m : ℝ)))]
        have h2_term : C_R ^ m / (Nat.factorial (m - 2) : ℝ) * (blockS E B X lam j i χ) ^ (m + 2) ≤
            48 * Real.exp (-(3 * (m : ℝ))) * Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)) := by
          calc _ ≤ C_R ^ m / (Nat.factorial (m - 2) : ℝ) *
                ((Nat.factorial (m + 2) : ℝ) / A ^ (m + 2) * Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ))) :=
                mul_le_mul_of_nonneg_left hSpow (by positivity)
            _ = (C_R / A) ^ m * (1 / A ^ 2) * ((Nat.factorial (m + 2) : ℝ) / (Nat.factorial (m - 2) : ℝ)) *
                  Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)) := by
                rw [div_pow, pow_add]; ring
            _ ≤ (Real.exp (-4)) ^ m * 1 * (48 * Real.exp (m : ℝ)) *
                  Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)) := by
                apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                apply mul_le_mul _ hfac_ratio (by positivity) (by positivity)
                apply mul_le_mul (pow_le_pow_left₀ (by positivity) hCR_A m) _ (by positivity) (by positivity)
                rw [div_le_one (pow_pos hA_pos 2)]; exact one_le_pow₀ hA_ge1
            _ = 48 * Real.exp (-(3 * (m : ℝ))) * Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)) := by
                rw [mul_one, ← Real.exp_nat_mul]
                have heq : Real.exp ((m : ℝ) * -4) * (48 * Real.exp (m : ℝ)) = 48 * Real.exp (-(3 * (m : ℝ))) := by
                  rw [← mul_assoc, mul_comm _ 48, mul_assoc, ← Real.exp_add]; congr 2; ring
                rw [heq]
        have hexp_ge1 : 1 ≤ Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)) :=
          Real.one_le_exp (by positivity)
        have h1_mul : C_R ^ m / (Nat.factorial (m - 2) : ℝ) ≤
            48 * Real.exp (-(3 * (m : ℝ))) * Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)) :=
          le_trans h1_term (le_mul_of_one_le_right (by positivity) hexp_ge1)
        rw [mul_add, mul_one]
        linarith [mul_pos (Real.exp_pos (-(3 * (m : ℝ)))) (Real.exp_pos (A * (|blockP E B X j i χ| + blockD E B X i χ)))]
      calc _ ≤ blockWNorm E B X u lam r j i χ *
            (2400 * Real.exp (-(3 * (m : ℝ))) * Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ))) :=
          mul_le_mul_of_nonneg_left hpt_R hW_nn
        _ = _ := by ring
    · rw [indepExp_const_mul]; exact habsorb
  -- 2. Bound E_r[W_i/Z_i * V_i * (1 + S_i²)] ≤ exp(-m_i)
  have hV_bd : (charPolyMul hB (charPolyMul hB Wp Vp) Sq).indepMean E r ≤ Real.exp (-(m : ℝ)) := by
    rw [charPoly_indepMean_eq_indepExp E r hS_gd (charPolyMul hB (charPolyMul hB Wp Vp) Sq)
      (charPolyMul_supportedIn_same hB
        (charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
          (polyBlockV_supportedIn _ _ _ _ _ _ _))
        (polyBlockOneAddSq_supportedIn _ _ _ _ _ _ _))]
    refine le_trans (indepExp_mono E r S hS_gd (g := fun assign =>
      2400 * Real.exp (-(3 * (m : ℝ))) *
        (blockWNorm E B X u lam r j i (extAssign S assign) *
          Real.exp (A * (|blockP E B X j i (extAssign S assign)| + blockD E B X i (extAssign S assign))))) ?_) ?_
    · intro assign
      rw [charPolyMul_eval, charPolyMul_eval, polyBlockWNorm_eval, polyBlockV_eval, polyBlockOneAddSq_eval]
      set χ := extAssign S assign
      have hW_nn : 0 ≤ blockWNorm E B X u lam r j i χ :=
        div_nonneg (blockW_pos E B X u lam r j i χ).le (blockZ_pos E B h2B hhasse X u lam r j i).le
      have hχ : ∀ p : ℕ, χ p = 0 ∨ χ p = 1 ∨ χ p = -1 := extAssign_values S assign
      have hDnn := blockD_nonneg E B hcp X i χ hχ
      have hS_le : |blockS E B X lam j i χ| ≤ |blockP E B X j i χ| + blockD E B X i χ := by
        unfold blockS
        have := abs_sub (blockP E B X j i χ) (lam * blockD E B X i χ)
        rw [abs_mul, abs_of_nonneg hlam0, abs_of_nonneg hDnn] at this; nlinarith only [this, hlam0, hlam1, hDnn]
      have hA2_pos : 0 < A / 2 := by positivity
      have hC0_A : 2 * C₀ / A ≤ Real.exp (-3) := by
        rw [Real.exp_neg, ← one_div, div_le_div_iff₀ hA_pos (Real.exp_pos 3), one_mul]
        have h1 : C₀ * Real.exp 5 ≤ A := by dsimp only [A]; linarith [le_max_right (C_R * Real.exp 4) (C₀ * Real.exp 5)]
        have h2 : 2 * Real.exp 3 ≤ Real.exp 5 := by
          have he2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          have he5 : Real.exp 2 * Real.exp 3 = Real.exp 5 := by rw [← Real.exp_add]; norm_num
          nlinarith only [he2, he5, Real.exp_pos 3]
        nlinarith only [h1, h2, hC0]
      -- For any x ≥ 0: (C₀ / m * x)^m ≤ exp(-3 m) * exp((A / 2) x)
      have hterm_pow : ∀ x : ℝ, 0 ≤ x →
          (C₀ / (m : ℝ) * x) ^ m ≤ Real.exp (-(3 * (m : ℝ))) * Real.exp ((A / 2) * x) := by
        intro x hx
        have hfac_le : (Nat.factorial m : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
        have hxm := pow_le_factorial_div_mul_exp hA2_pos hx m
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        rw [mul_pow]
        calc (C₀ / (m : ℝ)) ^ m * x ^ m
            ≤ (C₀ / (m : ℝ)) ^ m * ((Nat.factorial m : ℝ) / (A / 2) ^ m * Real.exp ((A / 2) * x)) :=
              mul_le_mul_of_nonneg_left hxm (by positivity)
          _ ≤ (C₀ / (m : ℝ)) ^ m * ((m : ℝ) ^ m / (A / 2) ^ m * Real.exp ((A / 2) * x)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hfac_le (by positivity)) (Real.exp_pos _).le) (by positivity)
          _ = (2 * C₀ / A) ^ m * Real.exp ((A / 2) * x) := by
              rw [div_pow, div_pow, div_pow]
              field_simp [hm_pos.ne', hA_pos.ne']; ring
          _ ≤ (Real.exp (-3)) ^ m * Real.exp ((A / 2) * x) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hC0_A m) (Real.exp_pos _).le
          _ = Real.exp (-(3 * (m : ℝ))) * Real.exp ((A / 2) * x) := by
              rw [← Real.exp_nat_mul]; congr 2; ring
      have hV_le : (C₀ / (m : ℝ) * blockP E B X j i χ) ^ m + (C₀ / (m : ℝ) * blockD E B X i χ) ^ m ≤
          2 * Real.exp (-(3 * (m : ℝ))) * Real.exp ((A / 2) * (|blockP E B X j i χ| + blockD E B X i χ)) := by
        obtain ⟨k, hk⟩ := blockM_even (logLog X) i
        have hP_abs : (C₀ / (m : ℝ) * blockP E B X j i χ) ^ m = (C₀ / (m : ℝ) * |blockP E B X j i χ|) ^ m := by
          dsimp only [m]; rw [hk, show k + k = 2 * k by omega]
          simp only [pow_mul, mul_pow, sq_abs]
        rw [hP_abs]
        have h1 := hterm_pow |blockP E B X j i χ| (abs_nonneg _)
        have h2 := hterm_pow (blockD E B X i χ) hDnn
        have he1 : Real.exp ((A / 2) * |blockP E B X j i χ|) ≤
            Real.exp ((A / 2) * (|blockP E B X j i χ| + blockD E B X i χ)) :=
          Real.exp_le_exp.mpr (by nlinarith only [hA2_pos, hDnn])
        have he2 : Real.exp ((A / 2) * blockD E B X i χ) ≤
            Real.exp ((A / 2) * (|blockP E B X j i χ| + blockD E B X i χ)) :=
          Real.exp_le_exp.mpr (by nlinarith only [hA2_pos, abs_nonneg (blockP E B X j i χ)])
        have m1 := le_trans h1 (mul_le_mul_of_nonneg_left he1 (Real.exp_pos _).le)
        have m2 := le_trans h2 (mul_le_mul_of_nonneg_left he2 (Real.exp_pos _).le)
        linarith
      have hSq_le : 1 + (blockS E B X lam j i χ) ^ 2 ≤
          3 * Real.exp ((A / 2) * (|blockP E B X j i χ| + blockD E B X i χ)) := by
        have hA2_ge2 : 2 ≤ A / 2 := by
          dsimp only [A]
          have h1 : 0 ≤ max (C_R * Real.exp 4) (C₀ * Real.exp 5) :=
            le_trans (by positivity) (le_max_left _ _)
          linarith
        have hx := Real.pow_div_factorial_le_exp (|blockP E B X j i χ| + blockD E B X i χ) (by positivity) 2
        have h2f : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
        rw [h2f, div_le_iff₀ (by norm_num)] at hx
        have hS2 : (blockS E B X lam j i χ) ^ 2 ≤ (|blockP E B X j i χ| + blockD E B X i χ) ^ 2 := by
          rw [← sq_abs (blockS E B X lam j i χ)]; exact pow_le_pow_left₀ (abs_nonneg _) hS_le 2
        have he1 : Real.exp (|blockP E B X j i χ| + blockD E B X i χ) ≤
            Real.exp ((A / 2) * (|blockP E B X j i χ| + blockD E B X i χ)) :=
          Real.exp_le_exp.mpr (by nlinarith only [hA2_ge2, hDnn, abs_nonneg (blockP E B X j i χ)])
        have h1_le : 1 ≤ Real.exp ((A / 2) * (|blockP E B X j i χ| + blockD E B X i χ)) :=
          Real.one_le_exp (by positivity)
        linarith
      have hVS_le :
          ((C₀ / (m : ℝ) * blockP E B X j i χ) ^ m + (C₀ / (m : ℝ) * blockD E B X i χ) ^ m) *
            (1 + (blockS E B X lam j i χ) ^ 2) ≤
          2400 * Real.exp (-(3 * (m : ℝ))) * Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)) := by
        have hV_nn : 0 ≤ (C₀ / (m : ℝ) * blockP E B X j i χ) ^ m + (C₀ / (m : ℝ) * blockD E B X i χ) ^ m := by
          obtain ⟨k, hk⟩ := blockM_even (logLog X) i
          dsimp only [m]; rw [hk, show k + k = 2 * k by omega, pow_mul, pow_mul]
          exact add_nonneg (pow_nonneg (sq_nonneg _) k) (pow_nonneg (sq_nonneg _) k)
        calc _ ≤ (2 * Real.exp (-(3 * (m : ℝ))) * Real.exp ((A / 2) * (|blockP E B X j i χ| + blockD E B X i χ))) *
              (3 * Real.exp ((A / 2) * (|blockP E B X j i χ| + blockD E B X i χ))) :=
              mul_le_mul hV_le hSq_le (by positivity) (by positivity)
          _ = 6 * Real.exp (-(3 * (m : ℝ))) * Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)) := by
              have hexp : Real.exp ((A / 2) * (|blockP E B X j i χ| + blockD E B X i χ)) *
                  Real.exp ((A / 2) * (|blockP E B X j i χ| + blockD E B X i χ)) =
                  Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)) := by
                rw [← Real.exp_add]; congr 1; ring
              calc _ = 6 * Real.exp (-(3 * (m : ℝ))) *
                    (Real.exp ((A / 2) * (|blockP E B X j i χ| + blockD E B X i χ)) *
                     Real.exp ((A / 2) * (|blockP E B X j i χ| + blockD E B X i χ))) := by ring
                _ = _ := by rw [hexp]
          _ ≤ 2400 * Real.exp (-(3 * (m : ℝ))) * Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)) := by
              linarith [mul_pos (Real.exp_pos (-(3 * (m : ℝ)))) (Real.exp_pos (A * (|blockP E B X j i χ| + blockD E B X i χ)))]
      calc blockWNorm E B X u lam r j i χ *
            ((C₀ / (m : ℝ) * blockP E B X j i χ) ^ m + (C₀ / (m : ℝ) * blockD E B X i χ) ^ m) *
            (1 + (blockS E B X lam j i χ) ^ 2)
          = blockWNorm E B X u lam r j i χ *
            (((C₀ / (m : ℝ) * blockP E B X j i χ) ^ m + (C₀ / (m : ℝ) * blockD E B X i χ) ^ m) *
              (1 + (blockS E B X lam j i χ) ^ 2)) := by ring
        _ ≤ blockWNorm E B X u lam r j i χ *
            (2400 * Real.exp (-(3 * (m : ℝ))) * Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ))) :=
            mul_le_mul_of_nonneg_left hVS_le hW_nn
        _ = _ := by ring
    · rw [indepExp_const_mul]; exact habsorb
  -- 3. For i > 1: bound E_r[W_i/Z_i * (1 + S_i²)] ≤ C₅ and E_r[W_i/Z_i * U_i] ≤ C₂
  refine ⟨hR_bd, hV_bd, fun hi_gt1 => ?_⟩
  have hi_ne1 : i ≠ 1 := by omega
  rw [if_neg hi_ne1] at hmom1_i
  have hSq_bd : (charPolyMul hB Wp Sq).indepMean E r ≤ C₅ := by
    rw [charPoly_indepMean_eq_indepExp E r hS_gd (charPolyMul hB Wp Sq)
      (charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
        (polyBlockOneAddSq_supportedIn _ _ _ _ _ _ _))]
    have hpt : ∀ assign : S → Fin 3,
        (charPolyMul hB Wp Sq).eval (extAssign S assign) ≤
          blockWNorm E B X u lam r j i (extAssign S assign) +
          2 * (blockWNorm E B X u lam r j i (extAssign S assign) *
            Real.exp (2 * (|blockP E B X j i (extAssign S assign)| + blockD E B X i (extAssign S assign)))) := by
      intro assign
      rw [charPolyMul_eval, polyBlockWNorm_eval, polyBlockOneAddSq_eval]
      set χ := extAssign S assign
      have hW_nn : 0 ≤ blockWNorm E B X u lam r j i χ :=
        div_nonneg (blockW_pos E B X u lam r j i χ).le (blockZ_pos E B h2B hhasse X u lam r j i).le
      have hχ : ∀ p : ℕ, χ p = 0 ∨ χ p = 1 ∨ χ p = -1 := extAssign_values S assign
      have hDnn := blockD_nonneg E B hcp X i χ hχ
      have hS_le : |blockS E B X lam j i χ| ≤ |blockP E B X j i χ| + blockD E B X i χ := by
        unfold blockS
        have := abs_sub (blockP E B X j i χ) (lam * blockD E B X i χ)
        rw [abs_mul, abs_of_nonneg hlam0, abs_of_nonneg hDnn] at this; nlinarith only [this, hlam0, hlam1, hDnn]
      have hS2 : (blockS E B X lam j i χ) ^ 2 ≤ 2 * Real.exp (2 * (|blockP E B X j i χ| + blockD E B X i χ)) := by
        have hx := Real.pow_div_factorial_le_exp (|blockP E B X j i χ| + blockD E B X i χ) (by positivity) 2
        have h2f : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
        rw [h2f, div_le_iff₀ (by norm_num)] at hx
        have h1 : (blockS E B X lam j i χ) ^ 2 ≤ (|blockP E B X j i χ| + blockD E B X i χ) ^ 2 := by
          rw [← sq_abs (blockS E B X lam j i χ)]; exact pow_le_pow_left₀ (abs_nonneg _) hS_le 2
        have he : Real.exp (|blockP E B X j i χ| + blockD E B X i χ) ≤
            Real.exp (2 * (|blockP E B X j i χ| + blockD E B X i χ)) :=
          Real.exp_le_exp.mpr (by linarith [abs_nonneg (blockP E B X j i χ)])
        linarith
      calc blockWNorm E B X u lam r j i χ * (1 + (blockS E B X lam j i χ) ^ 2)
          ≤ blockWNorm E B X u lam r j i χ * (1 + 2 * Real.exp (2 * (|blockP E B X j i χ| + blockD E B X i χ))) :=
            mul_le_mul_of_nonneg_left (by linarith) hW_nn
        _ = _ := by ring
    have hmono := indepExp_mono E r S hS_gd hpt
    rw [indepExp_add, indepExp_const_mul] at hmono
    have hW1 : indepExp E r S (fun assign => blockWNorm E B X u lam r j i (extAssign S assign)) = 1 := by
      have h := polyBlockWNorm_indepMean E B hB h2B hhasse X u lam r j i
      rw [charPoly_indepMean_eq_indepExp E r hS_gd _ (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)] at h
      simpa [polyBlockWNorm_eval] using h
    rw [hW1] at hmono
    dsimp only [C₅]; linarith [hmom1_i.2]
  have hU_bd : (charPolyMul hB Wp Up).indepMean E r ≤ C₂ := by
    rw [charPoly_indepMean_eq_indepExp E r hS_gd (charPolyMul hB Wp Up)
      (charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
        (polyBlockU_supportedIn _ _ _ _ _ _ _ _ _))]
    have hsplit : indepExp E r S (fun assign => (charPolyMul hB Wp Up).eval (extAssign S assign)) =
        C_U * (charPolyMul hB Wp Sq).indepMean E r + (charPolyMul hB Wp Rp).indepMean E r := by
      rw [charPoly_indepMean_eq_indepExp E r hS_gd (charPolyMul hB Wp Sq)
            (charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
              (polyBlockOneAddSq_supportedIn _ _ _ _ _ _ _)),
          charPoly_indepMean_eq_indepExp E r hS_gd (charPolyMul hB Wp Rp)
            (charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
              (polyBlockR_supportedIn _ _ _ _ _ _ _ _)),
          ← indepExp_const_mul, ← indepExp_add]
      congr 1; funext assign
      rw [charPolyMul_eval, charPolyMul_eval, charPolyMul_eval, polyBlockU_eval, polyBlockOneAddSq_eval]; ring
    rw [hsplit]
    have hem1 : Real.exp (-(m : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
    dsimp only [C₂]; nlinarith only [hSq_bd, hR_bd, hem1, hCU]
  exact ⟨hU_bd, hSq_bd⟩

/-! ## 4. Uniform `X^{C_3 m_i θ_i}` length and coefficient-norm bounds -/

set_option maxHeartbeats 400000 in
/-- All block polynomials (`W_i/Z_i`, `(W_i/Z_i) B_{i,re/im}`, `e^{m_i} (W_i/Z_i) R_i`,
`(W_i/Z_i) U_i`, `(W_i/Z_i) (1 + S_i²)`, `e^{m_i} (W_i/Z_i) V_i (1 + S_i²)`) have both
length and coefficient norm at most `X^{C_3 m_i θ_i}` for `C_3 = 40` and sufficiently large `X`. -/
theorem polyBlock_size_bounds (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    (primes : PrimeSumCitedInput E B) {K C_R C_U C₀ : ℝ}
    (hK : 1 ≤ K) (hCR : 1 ≤ C_R) (hCU : 1 ≤ C_U) (hC0 : 1 ≤ C₀) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
          ∀ u lam : ℝ, 0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
          ∀ r : Fin 2,
          let H := logLog X
          let J := blockJ H δ
          ∀ j i : ℕ, 1 ≤ i → i ≤ j → j ≤ J →
            let lim : ℝ := X ^ (40 * (blockM H i : ℝ) * blockTheta H i)
            let Wp := polyBlockWNorm E B hB X u lam r j i
            let Rp := polyBlockR E B hB X lam j i C_R
            let Up := polyBlockU E B hB X lam j i C_U C_R
            let Sq := polyBlockOneAddSq E B hB X lam j i
            let Vp := polyBlockV E B hB X j i C₀
            let em : ℝ := Real.exp (blockM H i : ℝ)
            -- 1. W_i / Z_i
            ((Wp.length : ℝ) ≤ lim ∧ Wp.coeffNorm ≤ lim) ∧
            -- 2. (W_i / Z_i) * B_{i,re/im}(τ) for |τ| ≤ 1
            (∀ τ : ℝ, |τ| ≤ 1 →
              ((charPolyMul hB Wp (polyBlockB_re E B hB X lam j i τ)).length : ℝ) ≤ lim ∧
              (charPolyMul hB Wp (polyBlockB_re E B hB X lam j i τ)).coeffNorm ≤ lim ∧
              ((charPolyMul hB Wp (polyBlockB_im E B hB X lam j i τ)).length : ℝ) ≤ lim ∧
              (charPolyMul hB Wp (polyBlockB_im E B hB X lam j i τ)).coeffNorm ≤ lim) ∧
            -- 3. e^{m_i} (W_i / Z_i) R_i
            (((charPolySmul em (charPolyMul hB Wp Rp)).length : ℝ) ≤ lim ∧
              (charPolySmul em (charPolyMul hB Wp Rp)).coeffNorm ≤ lim) ∧
            -- 4. (W_i / Z_i) U_i
            (((charPolyMul hB Wp Up).length : ℝ) ≤ lim ∧
              (charPolyMul hB Wp Up).coeffNorm ≤ lim) ∧
            -- 5. (W_i / Z_i) (1 + S_i²)
            (((charPolyMul hB Wp Sq).length : ℝ) ≤ lim ∧
              (charPolyMul hB Wp Sq).coeffNorm ≤ lim) ∧
            -- 6. e^{m_i} (W_i / Z_i) V_i (1 + S_i²)
            (((charPolySmul em (charPolyMul hB (charPolyMul hB Wp Vp) Sq)).length : ℝ) ≤ lim ∧
              (charPolySmul em (charPolyMul hB (charPolyMul hB Wp Vp) Sq)).coeffNorm ≤ lim) := by
  obtain ⟨C_norm, hCn_pos, hasymp⟩ := prefix_expNorm_asymptotic E B h2B hhasse hcp primes hK
  obtain ⟨δ₀, cZ, CZ, hδ0_pos, hδ0_le14, hcZ_pos, hcZ_le, hpart1_L1, _⟩ :=
    lem_4_1_parts_1_2 E B h2B hhasse hcp primes hK
  have hCZ_pos : 0 < CZ := lt_of_lt_of_le hcZ_pos hcZ_le
  refine ⟨δ₀, hδ0_pos, hδ0_le14, ?_⟩
  intro δ hδ_pos hδ_le
  obtain ⟨X₁, hX1_16, h1L1⟩ := hpart1_L1 δ hδ_pos hδ_le
  let B_const : ℝ := max (16 * (K + 1)) (max (16 * C_R) (max (16 * C_U) (max (16 * C₀) 100)))
  have hB_ge100 : 100 ≤ B_const := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  let C_Zlog : ℝ := |Real.log cZ| + |Real.log CZ| + 2
  let H_req : ℝ := max 240 (max (2000 * (C_Zlog + K ^ 2 + Real.log B_const + 20)) 300)
  let X₀ : ℝ := max X₁ (Real.exp (Real.exp H_req))
  refine ⟨X₀, le_trans hX1_16 (le_max_left _ _), ?_⟩
  intro X hX u lam hu0 huK hlam0 hlam1 r H J j i hi hij hjJ lim Wp Rp Up Sq Vp em
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX16 : 16 ≤ X := le_trans hX1_16 hX1
  have hX_pos : 0 < X := by linarith
  have hH_ge : H_req ≤ H := by
    have h1 : Real.exp (Real.exp H_req) ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp H_req ≤ Real.log X := by have := Real.log_le_log (Real.exp_pos _) h1; simpa using this
    have := Real.log_le_log (Real.exp_pos _) h2; simpa [H, logLog] using this
  have hH240 : 240 ≤ H := le_trans (le_max_left _ _) hH_ge
  let xi := blockX X i
  let m := blockM H i
  have hm2 : 2 ≤ m := blockM_ge_two (by linarith) i
  have hxi3 : 3 ≤ xi := blockX_ge_three hX16 hH240 hi
  have hxi_pos : 0 < xi := by linarith
  -- Show B_const ≤ xi AND C_norm + (K² + 1) H + 2 ≤ Real.log xi!
  have hlog_xi_big : C_Zlog + K ^ 2 * H + H + Real.log B_const + 20 ≤ Real.log xi := by
    have h1 : Real.log (blockX X 1) ≤ Real.log xi :=
      Real.log_le_log (by linarith [blockX_ge_three hX16 hH240 le_rfl]) (blockX_mono hX16 hi)
    have hlogx1 : Real.log (blockX X 1) = Real.log X / H ^ 4 := by
      unfold blockX blockTheta
      rw [if_neg (by norm_num : (1 : ℕ) ≠ 0), Real.log_rpow hX_pos]
      simp only [Nat.sub_self, pow_zero, one_mul, zpow_neg]
      rw [inv_mul_eq_div]; rfl
    have hlogX_eq : Real.log X = Real.exp H := by
      dsimp only [H]; unfold logLog; exact (Real.exp_log (Real.log_pos (by linarith))).symm
    have hH_big : 2000 * (C_Zlog + K ^ 2 + Real.log B_const + 20) ≤ H :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hH_ge)
    have h6 := Real.pow_div_factorial_le_exp H (by linarith) 6
    have h6f : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [h6f] at h6
    have hdiv6 : H ^ 2 / 720 ≤ Real.log X / H ^ 4 := by
      rw [hlogX_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
      have : H ^ 6 = H ^ 2 * H ^ 4 := by ring
      nlinarith only [h6, this, hH240]
    have hlogB_nn : 0 ≤ Real.log B_const := Real.log_nonneg (by linarith)
    have hCZlog_nn : 0 ≤ C_Zlog := by dsimp only [C_Zlog]; positivity
    have hstep : C_Zlog + K ^ 2 * H + H + Real.log B_const + 20 ≤ H ^ 2 / 720 := by
      have hA : (C_Zlog + K ^ 2 + Real.log B_const + 20) * H ≤ H ^ 2 / 2000 := by
        have := mul_le_mul_of_nonneg_right hH_big (by linarith : 0 ≤ H); nlinarith only [this]
      have hB : C_Zlog + Real.log B_const + 20 ≤ (C_Zlog + Real.log B_const + 20) * H := by
        nlinarith only [hCZlog_nn, hlogB_nn, hH240]
      have hC : H ≤ 20 * H := by linarith
      nlinarith only [hA, hB, hC, sq_nonneg H, hCZlog_nn, hlogB_nn, hH240]
    linarith
  have hB_le_xi : B_const ≤ xi := by
    have h1 : Real.log B_const ≤ Real.log xi := by
      have : 0 ≤ C_Zlog + K ^ 2 * H + H + 20 := by dsimp only [C_Zlog]; positivity
      linarith
    calc B_const = Real.exp (Real.log B_const) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Real.log xi) := Real.exp_le_exp.mpr h1
      _ = xi := Real.exp_log hxi_pos
  have hZinv_le_xi : (blockZ E B X u lam r j i)⁻¹ ≤ xi := by
    have hthj1 : blockTheta H j ≤ 1 :=
      le_trans (blockTheta_mono (by linarith) hjJ)
        (le_trans (blockTheta_blockJ_le (by linarith) hδ_pos (by omega))
          (le_trans hδ_le (le_trans hδ0_le14 (by norm_num))))
    obtain ⟨hZ_pref, _⟩ := h1L1 X hX1 u lam hu0 huK hlam0 hlam1 r
    have hPsi := abs_Psi_le E hK hu0 huK hlam0 hlam1
    have hZ_ge : Real.exp (-(C_Zlog + (K ^ 2 + 1) * H)) ≤ blockZ E B X u lam r j i := by
      by_cases hi1 : i = 1
      · subst hi1
        have hp1 := (hZ_pref j 1 le_rfl hij hjJ).1
        have hIcc1 : Finset.Icc 1 1 = {1} := by decide
        rw [hIcc1, Finset.prod_singleton] at hp1
        have hH1_nn : 0 ≤ blockH X 1 := by
          unfold blockH; exact Real.log_nonneg (by
            have h3 := blockX_ge_three hX16 hH240 le_rfl
            have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
            simpa using Real.log_le_log (Real.exp_pos 1) (le_trans he h3))
        have hH1_le : blockH X 1 ≤ H :=
          blockH_le_logLog hX16 hH240 le_rfl (le_trans (blockTheta_mono (by linarith) hij) hthj1)
        have hcZ_ge : Real.exp (-C_Zlog) ≤ cZ := by
          rw [← Real.exp_log hcZ_pos]
          apply Real.exp_le_exp.mpr
          dsimp only [C_Zlog]; linarith [abs_nonneg (Real.log CZ), neg_abs_le (Real.log cZ)]
        have hPsi_lo : -((K ^ 2 + 1) * H) ≤ blockH X 1 * Psi E lam u := by
          have := (abs_le.mp hPsi).1
          nlinarith only [this, hH1_nn, hH1_le, hK, hH240]
        calc Real.exp (-(C_Zlog + (K ^ 2 + 1) * H))
            = Real.exp (-C_Zlog) * Real.exp (-((K ^ 2 + 1) * H)) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ cZ * Real.exp (blockH X 1 * Psi E lam u) :=
              mul_le_mul hcZ_ge (Real.exp_le_exp.mpr hPsi_lo) (Real.exp_pos _).le hcZ_pos.le
          _ ≤ blockZ E B X u lam r j 1 := hp1
      · have hp1 : 1 ≤ i - 1 := by omega
        have hpi := (hZ_pref j i hi hij hjJ).1
        have hpp := (hZ_pref j (i - 1) hp1 (by omega) hjJ).2
        have hsplit : ∏ k ∈ Finset.Icc 1 i, blockZ E B X u lam r j k =
            (∏ k ∈ Finset.Icc 1 (i - 1), blockZ E B X u lam r j k) * blockZ E B X u lam r j i := by
          have hIcc : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.prod_insert (by simp; omega), mul_comm]
        rw [hsplit] at hpi
        have hHdiff : blockH X i - blockH X (i - 1) = Real.log 2 := by
          have := blockH_succ hX16 hH240 hp1
          have heq : i - 1 + 1 = i := by omega
          rw [heq] at this; linarith
        have hdiv_ge : (cZ / CZ) * Real.exp (Real.log 2 * Psi E lam u) ≤ blockZ E B X u lam r j i := by
          have hZ_pos := blockZ_pos E B h2B hhasse X u lam r j i
          have hprod_pos : 0 < ∏ k ∈ Finset.Icc 1 (i - 1), blockZ E B X u lam r j k :=
            Finset.prod_pos fun k _ => blockZ_pos E B h2B hhasse X u lam r j k
          have hmul : cZ * Real.exp (blockH X i * Psi E lam u) ≤
              (CZ * Real.exp (blockH X (i - 1) * Psi E lam u)) * blockZ E B X u lam r j i :=
            le_trans hpi (mul_le_mul_of_nonneg_right hpp hZ_pos.le)
          have hden_pos : 0 < CZ * Real.exp (blockH X (i - 1) * Psi E lam u) := by positivity
          rw [← div_le_iff₀' hden_pos] at hmul
          have hrew : (cZ * Real.exp (blockH X i * Psi E lam u)) /
              (CZ * Real.exp (blockH X (i - 1) * Psi E lam u)) =
              (cZ / CZ) * Real.exp (Real.log 2 * Psi E lam u) := by
            rw [mul_div_mul_comm, ← Real.exp_sub]
            congr 2; linear_combination hHdiff * Psi E lam u
          rwa [hrew] at hmul
        have hratio_ge : Real.exp (-C_Zlog) ≤ cZ / CZ := by
          rw [← Real.exp_log (div_pos hcZ_pos hCZ_pos), Real.log_div hcZ_pos.ne' hCZ_pos.ne']
          apply Real.exp_le_exp.mpr
          dsimp only [C_Zlog]
          linarith [neg_abs_le (Real.log cZ), le_abs_self (Real.log CZ)]
        have hPsi_lo : -((K ^ 2 + 1) * H) ≤ Real.log 2 * Psi E lam u := by
          have := (abs_le.mp hPsi).1
          have hlog2_le : Real.log 2 ≤ H := by
            have : Real.log 2 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
          have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          nlinarith only [this, hlog2_le, hlog2_nn, hK, hH240]
        calc Real.exp (-(C_Zlog + (K ^ 2 + 1) * H))
            = Real.exp (-C_Zlog) * Real.exp (-((K ^ 2 + 1) * H)) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ (cZ / CZ) * Real.exp (Real.log 2 * Psi E lam u) :=
              mul_le_mul hratio_ge (Real.exp_le_exp.mpr hPsi_lo) (Real.exp_pos _).le (div_pos hcZ_pos hCZ_pos).le
          _ ≤ blockZ E B X u lam r j i := hdiv_ge
    rw [inv_le_comm₀ (blockZ_pos E B h2B hhasse X u lam r j i) hxi_pos]
    have hlogB_nn : 0 ≤ Real.log B_const := Real.log_nonneg (by linarith)
    calc xi⁻¹ = Real.exp (-Real.log xi) := by rw [Real.exp_neg, Real.exp_log hxi_pos]
      _ ≤ Real.exp (-(C_Zlog + (K ^ 2 + 1) * H)) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ blockZ E B X u lam r j i := hZ_ge
  -- Now express xi^k = X^(k * θ_i), so xi^(k * m) ≤ X^(40 * m * θ_i) for any k ≤ 40!
  have hxi_pow_le : ∀ k : ℕ, k ≤ 40 * m → xi ^ k ≤ lim := by
    intro k hk
    dsimp only [lim, xi, blockX]
    rw [if_neg (by omega : i ≠ 0), ← Real.rpow_natCast (X ^ blockTheta H i) k, ← Real.rpow_mul hX_pos.le]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have hth_pos := blockTheta_pos (by linarith : 0 < H) i
    have hkR : (k : ℝ) ≤ 40 * (m : ℝ) := by exact_mod_cast hk
    have hmul := mul_le_mul_of_nonneg_right hkR hth_pos.le
    linarith
  have hem_le : em ≤ xi ^ m := by
    dsimp only [em]
    have he_le : Real.exp 1 ≤ xi := by linarith [Real.exp_one_lt_d9]
    calc Real.exp (m : ℝ) = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ xi ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le he_le m
  -- Extract base sizes of P_i, D_i, S_i
  obtain ⟨hPlen, hPcn, hDlen, hDcn, hSlen, hScn⟩ :=
    polyBlockPDS_sizes E B hB h2B hhasse hcp hX16 hH240 hlam0 hlam1 hi hij
  -- Note: B_const ≤ xi gives 16(K+1) ≤ xi, 16 C_R ≤ xi, 16 C_U ≤ xi, 16 C₀ ≤ xi, 100 ≤ xi!
  have h16K : 16 * (K + 1) ≤ xi := le_trans (le_max_left _ _) hB_le_xi
  have h16CR : 16 * C_R ≤ xi := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB_le_xi
  have h16CU : 16 * C_U ≤ xi := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hB_le_xi
  have h16C0 : 16 * C₀ ≤ xi := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hB_le_xi
  have h100 : 100 ≤ xi := le_trans hB_ge100 hB_le_xi
  have hxi2_ge1 : 1 ≤ xi ^ 2 := by nlinarith only [hxi3]
  have hScn2_le : (polyBlockS E B hB X lam j i).coeffNorm ≤ xi ^ 2 := by nlinarith only [hScn, h100]
  -- Helper: max 1 (L : ℝ) ≤ xi^2 when L ≤ xi^2
  have hmax_len : ∀ L : ℕ, (L : ℝ) ≤ xi ^ 2 → ((max 1 L : ℕ) : ℝ) ≤ xi ^ 2 := fun L hL => by
    push_cast; exact max_le hxi2_ge1 hL
  -- 1. Wp = Z_i⁻¹ * T_m((u-r)P_i) * T_m(-u λ D_i): length ≤ xi^(4m), coeffNorm ≤ xi^(4m + 2)
  have hWp_len : (Wp.length : ℝ) ≤ xi ^ (4 * m) := by
    dsimp only [Wp]; unfold polyBlockWNorm
    rw [charPolySmul_length]
    have h1 := charPolyMul_length hB
      (polyTaylor hB m (charPolySmul (u - (r.1 : ℝ)) (polyBlockP E B hB X j i)))
      (polyTaylor hB m (charPolySmul (-u * lam) (polyBlockD E B hB X i)))
    have h2 : ((polyTaylor hB m (charPolySmul (u - (r.1 : ℝ)) (polyBlockP E B hB X j i))).length : ℝ) ≤ xi ^ (2 * m) := by
      have ht := polyTaylor_length hB m (charPolySmul (u - (r.1 : ℝ)) (polyBlockP E B hB X j i))
      rw [charPolySmul_length] at ht
      calc _ ≤ (((max 1 (polyBlockP E B hB X j i).length : ℕ) : ℝ)) ^ m := by exact_mod_cast ht
        _ ≤ (xi ^ 2) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) (hmax_len _ hPlen) m
        _ = xi ^ (2 * m) := by rw [← pow_mul]
    have h3 : ((polyTaylor hB m (charPolySmul (-u * lam) (polyBlockD E B hB X i))).length : ℝ) ≤ xi ^ (2 * m) := by
      have ht := polyTaylor_length hB m (charPolySmul (-u * lam) (polyBlockD E B hB X i))
      rw [charPolySmul_length] at ht
      calc _ ≤ (((max 1 (polyBlockD E B hB X i).length : ℕ) : ℝ)) ^ m := by exact_mod_cast ht
        _ ≤ (xi ^ 2) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) (hmax_len _ hDlen) m
        _ = xi ^ (2 * m) := by rw [← pow_mul]
    calc _ ≤ ((polyTaylor hB m (charPolySmul (u - (r.1 : ℝ)) (polyBlockP E B hB X j i))).length : ℝ) *
          ((polyTaylor hB m (charPolySmul (-u * lam) (polyBlockD E B hB X i))).length : ℝ) := by exact_mod_cast h1
      _ ≤ xi ^ (2 * m) * xi ^ (2 * m) := mul_le_mul h2 h3 (Nat.cast_nonneg _) (by positivity)
      _ = xi ^ (4 * m) := by rw [← pow_add]; congr 1; omega
  have hWp_cn : Wp.coeffNorm ≤ xi ^ (4 * m + 2) := by
    dsimp only [Wp]; unfold polyBlockWNorm
    rw [charPolySmul_coeffNorm, abs_of_pos (inv_pos.mpr (blockZ_pos E B h2B hhasse X u lam r j i))]
    have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := by fin_cases r <;> norm_num
    have hr1 : (r.1 : ℝ) ≤ 1 := by fin_cases r <;> norm_num
    have hur : |u - (r.1 : ℝ)| ≤ K + 1 := by rw [abs_le]; constructor <;> linarith
    have hul : |-u * lam| ≤ K + 1 := by rw [abs_mul, abs_neg, abs_of_nonneg hu0, abs_of_nonneg hlam0]; nlinarith only [hu0, huK, hlam0, hlam1]
    have hc1 : (polyTaylor hB m (charPolySmul (u - (r.1 : ℝ)) (polyBlockP E B hB X j i))).coeffNorm ≤ 3 * xi ^ (2 * m) := by
      refine (polyTaylor_coeffNorm hB m _).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [charPolySmul_coeffNorm]
      have hle : max 1 (|u - (r.1 : ℝ)| * (polyBlockP E B hB X j i).coeffNorm) ≤ xi ^ 2 := by
        apply max_le hxi2_ge1
        calc |u - (r.1 : ℝ)| * (polyBlockP E B hB X j i).coeffNorm
            ≤ (K + 1) * (4 * xi) := mul_le_mul hur hPcn (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith)
          _ ≤ xi * xi := by nlinarith only [h16K, hK, hxi3]
          _ = xi ^ 2 := (sq xi).symm
      calc _ ≤ (xi ^ 2) ^ m := pow_le_pow_left₀ (by positivity) hle m
        _ = xi ^ (2 * m) := by rw [← pow_mul]
    have hc2 : (polyTaylor hB m (charPolySmul (-u * lam) (polyBlockD E B hB X i))).coeffNorm ≤ 3 * xi ^ (2 * m) := by
      refine (polyTaylor_coeffNorm hB m _).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [charPolySmul_coeffNorm]
      have hle : max 1 (|-u * lam| * (polyBlockD E B hB X i).coeffNorm) ≤ xi ^ 2 := by
        apply max_le hxi2_ge1
        calc |-u * lam| * (polyBlockD E B hB X i).coeffNorm
            ≤ (K + 1) * (4 * xi) := mul_le_mul hul hDcn (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith)
          _ ≤ xi * xi := by nlinarith only [h16K, hK, hxi3]
          _ = xi ^ 2 := (sq xi).symm
      calc _ ≤ (xi ^ 2) ^ m := pow_le_pow_left₀ (by positivity) hle m
        _ = xi ^ (2 * m) := by rw [← pow_mul]
    have hmul := (charPolyMul_coeffNorm hB
      (polyTaylor hB m (charPolySmul (u - (r.1 : ℝ)) (polyBlockP E B hB X j i)))
      (polyTaylor hB m (charPolySmul (-u * lam) (polyBlockD E B hB X i)))).trans
      (mul_le_mul hc1 hc2 (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
    calc _ ≤ xi * (3 * xi ^ (2 * m) * (3 * xi ^ (2 * m))) :=
          mul_le_mul hZinv_le_xi hmul (Finset.sum_nonneg fun _ _ => abs_nonneg _) hxi_pos.le
      _ = 9 * xi * xi ^ (4 * m) := by rw [show (4 * m : ℕ) = 2 * m + 2 * m by omega, pow_add]; ring
      _ ≤ xi ^ 2 * xi ^ (4 * m) := mul_le_mul_of_nonneg_right (by nlinarith only [h100]) (by positivity)
      _ = xi ^ (4 * m + 2) := by rw [← pow_add, add_comm]
  -- Helper for B_re / B_im sizes (|τ| ≤ 1): length ≤ xi^(2 m), coeffNorm ≤ 3 * xi^(2 m)
  have hB_sizes : ∀ τ : ℝ, |τ| ≤ 1 →
      ((polyBlockB_re E B hB X lam j i τ).length : ℝ) ≤ xi ^ (2 * m) ∧
      (polyBlockB_re E B hB X lam j i τ).coeffNorm ≤ xi ^ (2 * m + 1) ∧
      ((polyBlockB_im E B hB X lam j i τ).length : ℝ) ≤ xi ^ (2 * m) ∧
      (polyBlockB_im E B hB X lam j i τ).coeffNorm ≤ xi ^ (2 * m + 1) := by
    intro τ hτ
    have hsum_inv : ∑ h ∈ Finset.range (m + 1), (Nat.factorial h : ℝ)⁻¹ ≤ 3 := by
      have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) (m + 1)
      have h2 : ∑ h ∈ Finset.range (m + 1), (Nat.factorial h : ℝ)⁻¹ =
          ∑ h ∈ Finset.range (m + 1), (1 : ℝ) ^ h / (Nat.factorial h : ℝ) := by
        apply Finset.sum_congr rfl; intro h _; simp [one_div]
      rw [h2]; linarith [Real.exp_one_lt_d9]
    have hS_pow_len : ∀ h ≤ m, ((charPolyPow hB (polyBlockS E B hB X lam j i) h).length : ℝ) ≤ xi ^ (2 * m) := by
      intro h hh
      calc _ ≤ (((max 1 (polyBlockS E B hB X lam j i).length : ℕ) : ℝ)) ^ h := by
            exact_mod_cast charPolyPow_length hB _ h
        _ ≤ (xi ^ 2) ^ h := pow_le_pow_left₀ (Nat.cast_nonneg _) (hmax_len _ hSlen) h
        _ ≤ (xi ^ 2) ^ m := pow_le_pow_right₀ hxi2_ge1 hh
        _ = xi ^ (2 * m) := by rw [← pow_mul]
    have hS_pow_cn : ∀ h ≤ m, (charPolyPow hB (polyBlockS E B hB X lam j i) h).coeffNorm ≤ xi ^ (2 * m) := by
      intro h hh
      have hScn2 : (polyBlockS E B hB X lam j i).coeffNorm ≤ xi ^ 2 := hScn2_le
      calc _ ≤ (polyBlockS E B hB X lam j i).coeffNorm ^ h := charPolyPow_coeffNorm hB _ h
        _ ≤ (xi ^ 2) ^ h := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hScn2 h
        _ ≤ (xi ^ 2) ^ m := pow_le_pow_right₀ hxi2_ge1 hh
        _ = xi ^ (2 * m) := by rw [← pow_mul]
    have hterm_cn : ∀ h ≤ m,
        (charPolySmul (((-1 : ℝ) ^ (h / 2) * τ ^ h) / (Nat.factorial h : ℝ))
          (charPolyPow hB (polyBlockS E B hB X lam j i) h)).coeffNorm ≤
        (Nat.factorial h : ℝ)⁻¹ * xi ^ (2 * m) := by
      intro h hh
      have hfac_abs : |(Nat.factorial h : ℝ)| = (Nat.factorial h : ℝ) :=
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos h))
      rw [charPolySmul_coeffNorm, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, hfac_abs, div_eq_inv_mul]
      have hτh : |τ| ^ h ≤ 1 := pow_le_one₀ (abs_nonneg τ) hτ
      calc _ ≤ (Nat.factorial h : ℝ)⁻¹ * 1 * xi ^ (2 * m) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hτh (by positivity)) (hS_pow_cn h hh)
              (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hre_len : ((polyBlockB_re E B hB X lam j i τ).length : ℝ) ≤ xi ^ (2 * m) := by
      unfold polyBlockB_re
      dsimp only
      have h1 := charPolyRangeSum_length (m + 1)
        (fun h => if Even h then charPolySmul (((-1 : ℝ) ^ (h / 2) * τ ^ h) / (Nat.factorial h : ℝ))
          (charPolyPow hB (polyBlockS E B hB X lam j i) h) else charPolyZero)
        ((max 1 (polyBlockS E B hB X lam j i).length) ^ m) fun h hh => by
          split_ifs
          · rw [charPolySmul_length]
            exact (charPolyPow_length hB _ h).trans (Nat.pow_le_pow_right (le_max_left 1 _) (by omega))
          · rw [charPolyZero_length]; exact Nat.zero_le _
      calc _ ≤ (((max 1 (polyBlockS E B hB X lam j i).length : ℕ) : ℝ)) ^ m := by exact_mod_cast h1
        _ ≤ (xi ^ 2) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) (hmax_len _ hSlen) m
        _ = xi ^ (2 * m) := by rw [← pow_mul]
    have him_len : ((polyBlockB_im E B hB X lam j i τ).length : ℝ) ≤ xi ^ (2 * m) := by
      unfold polyBlockB_im
      dsimp only
      have h1 := charPolyRangeSum_length (m + 1)
        (fun h => if Odd h then charPolySmul (((-1 : ℝ) ^ (h / 2) * τ ^ h) / (Nat.factorial h : ℝ))
          (charPolyPow hB (polyBlockS E B hB X lam j i) h) else charPolyZero)
        ((max 1 (polyBlockS E B hB X lam j i).length) ^ m) fun h hh => by
          split_ifs
          · rw [charPolySmul_length]
            exact (charPolyPow_length hB _ h).trans (Nat.pow_le_pow_right (le_max_left 1 _) (by omega))
          · rw [charPolyZero_length]; exact Nat.zero_le _
      calc _ ≤ (((max 1 (polyBlockS E B hB X lam j i).length : ℕ) : ℝ)) ^ m := by exact_mod_cast h1
        _ ≤ (xi ^ 2) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) (hmax_len _ hSlen) m
        _ = xi ^ (2 * m) := by rw [← pow_mul]
    have hre_cn : (polyBlockB_re E B hB X lam j i τ).coeffNorm ≤ xi ^ (2 * m + 1) := by
      unfold polyBlockB_re
      refine (charPolyRangeSum_coeffNorm _ _).trans ?_
      calc ∑ h ∈ Finset.range (m + 1), _ ≤ ∑ h ∈ Finset.range (m + 1), (Nat.factorial h : ℝ)⁻¹ * xi ^ (2 * m) := by
            apply Finset.sum_le_sum; intro h hh
            split_ifs
            · exact hterm_cn h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh))
            · rw [charPolyZero_coeffNorm]; positivity
        _ = (∑ h ∈ Finset.range (m + 1), (Nat.factorial h : ℝ)⁻¹) * xi ^ (2 * m) := (Finset.sum_mul _ _ _).symm
        _ ≤ 3 * xi ^ (2 * m) := mul_le_mul_of_nonneg_right hsum_inv (by positivity)
        _ ≤ xi * xi ^ (2 * m) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = xi ^ (2 * m + 1) := by rw [pow_succ']
    have him_cn : (polyBlockB_im E B hB X lam j i τ).coeffNorm ≤ xi ^ (2 * m + 1) := by
      unfold polyBlockB_im
      refine (charPolyRangeSum_coeffNorm _ _).trans ?_
      calc ∑ h ∈ Finset.range (m + 1), _ ≤ ∑ h ∈ Finset.range (m + 1), (Nat.factorial h : ℝ)⁻¹ * xi ^ (2 * m) := by
            apply Finset.sum_le_sum; intro h hh
            split_ifs
            · exact hterm_cn h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh))
            · rw [charPolyZero_coeffNorm]; positivity
        _ = (∑ h ∈ Finset.range (m + 1), (Nat.factorial h : ℝ)⁻¹) * xi ^ (2 * m) := (Finset.sum_mul _ _ _).symm
        _ ≤ 3 * xi ^ (2 * m) := mul_le_mul_of_nonneg_right hsum_inv (by positivity)
        _ ≤ xi * xi ^ (2 * m) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = xi ^ (2 * m + 1) := by rw [pow_succ']
    exact ⟨hre_len, hre_cn, him_len, him_cn⟩
  -- Sizes of Rp, Sq, Up, Vp
  have hRp_len : (Rp.length : ℝ) ≤ xi ^ (2 * m + 4) := by
    dsimp only [Rp]; unfold polyBlockR
    rw [charPolySmul_length]
    have h1 := (charPolyAdd_length (charPolyOne hB) (charPolyPow hB (polyBlockS E B hB X lam j i) (m + 2))).trans (max_le
      (by rw [charPolyOne_length hB]; exact Nat.one_le_pow _ _ (le_max_left 1 _))
      (charPolyPow_length hB (polyBlockS E B hB X lam j i) (m + 2)))
    calc _ ≤ (((max 1 (polyBlockS E B hB X lam j i).length : ℕ) : ℝ)) ^ (m + 2) := by exact_mod_cast h1
      _ ≤ (xi ^ 2) ^ (m + 2) := pow_le_pow_left₀ (Nat.cast_nonneg _) (hmax_len _ hSlen) _
      _ = xi ^ (2 * m + 4) := by rw [← pow_mul, show 2 * (m + 2) = 2 * m + 4 by omega]
  have hRp_cn : Rp.coeffNorm ≤ xi ^ (3 * m + 5) := by
    dsimp only [Rp]; unfold polyBlockR
    rw [charPolySmul_coeffNorm, abs_of_pos (by positivity : 0 < C_R ^ m / (Nat.factorial (m - 2) : ℝ))]
    have hfac1 : (1 : ℝ) ≤ (Nat.factorial (m - 2) : ℝ) := by exact_mod_cast Nat.factorial_pos (m - 2)
    have hCR_le : C_R ^ m / (Nat.factorial (m - 2) : ℝ) ≤ xi ^ m :=
      le_trans (div_le_self (by positivity) hfac1) (pow_le_pow_left₀ (by linarith) (by linarith) m)
    have hadd : (charPolyAdd (charPolyOne hB) (charPolyPow hB (polyBlockS E B hB X lam j i) (m + 2))).coeffNorm ≤
        xi ^ (2 * m + 5) := by
      refine (charPolyAdd_coeffNorm _ _).trans ?_
      rw [charPolyOne_coeffNorm]
      have hScn2 : (polyBlockS E B hB X lam j i).coeffNorm ≤ xi ^ 2 := hScn2_le
      have hpow : (charPolyPow hB (polyBlockS E B hB X lam j i) (m + 2)).coeffNorm ≤ xi ^ (2 * m + 4) :=
        (charPolyPow_coeffNorm hB _ _).trans
          (le_trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hScn2 _)
            (by rw [← pow_mul, show 2 * (m + 2) = 2 * m + 4 by omega]))
      have h1_le : (1 : ℝ) ≤ xi ^ (2 * m + 4) := one_le_pow₀ (by linarith)
      have h2_le : 2 * xi ^ (2 * m + 4) ≤ xi ^ (2 * m + 5) := by
        rw [show xi ^ (2 * m + 5) = xi * xi ^ (2 * m + 4) from pow_succ' xi (2 * m + 4)]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    calc _ ≤ xi ^ m * xi ^ (2 * m + 5) :=
          mul_le_mul hCR_le hadd (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = xi ^ (3 * m + 5) := by rw [← pow_add]; congr 1; omega
  have hSq_len : (Sq.length : ℝ) ≤ xi ^ 4 := by
    dsimp only [Sq]; unfold polyBlockOneAddSq
    have h1 := (charPolyAdd_length (charPolyOne hB) (charPolyPow hB (polyBlockS E B hB X lam j i) 2)).trans (max_le
      (by rw [charPolyOne_length hB]; exact Nat.one_le_pow _ _ (le_max_left 1 _))
      (charPolyPow_length hB (polyBlockS E B hB X lam j i) 2))
    calc _ ≤ (((max 1 (polyBlockS E B hB X lam j i).length : ℕ) : ℝ)) ^ 2 := by exact_mod_cast h1
      _ ≤ (xi ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hmax_len _ hSlen) 2
      _ = xi ^ 4 := by ring
  have hSq_cn : Sq.coeffNorm ≤ xi ^ 5 := by
    dsimp only [Sq]; unfold polyBlockOneAddSq
    refine (charPolyAdd_coeffNorm _ _).trans ?_
    rw [charPolyOne_coeffNorm]
    have hScn2 : (polyBlockS E B hB X lam j i).coeffNorm ≤ xi ^ 2 := hScn2_le
    have hpow : (charPolyPow hB (polyBlockS E B hB X lam j i) 2).coeffNorm ≤ xi ^ 4 :=
      (charPolyPow_coeffNorm hB _ 2).trans
        (le_trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hScn2 2) (by ring_nf; rfl))
    have h1_le : (1 : ℝ) ≤ xi ^ 4 := one_le_pow₀ (by linarith)
    have h2 : 2 * xi ^ 4 ≤ xi ^ 5 := by
      rw [show xi ^ 5 = xi * xi ^ 4 from pow_succ' xi 4]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hUp_len : (Up.length : ℝ) ≤ xi ^ (2 * m + 4) := by
    dsimp only [Up]; unfold polyBlockU
    have h1 : ((charPolyAdd (charPolySmul C_U Sq) Rp).length : ℝ) ≤ max (Sq.length : ℝ) (Rp.length : ℝ) := by
      have := charPolyAdd_length (charPolySmul C_U Sq) Rp
      rw [charPolySmul_length] at this; exact_mod_cast this
    exact h1.trans (max_le (hSq_len.trans (pow_le_pow_right₀ (by linarith) (by omega))) hRp_len)
  have hUp_cn : Up.coeffNorm ≤ xi ^ (3 * m + 6) := by
    dsimp only [Up]; unfold polyBlockU
    refine (charPolyAdd_coeffNorm _ _).trans ?_
    rw [charPolySmul_coeffNorm, abs_of_pos (by linarith)]
    have h1 : C_U * Sq.coeffNorm ≤ xi ^ 6 := by
      calc C_U * Sq.coeffNorm ≤ xi * xi ^ 5 := mul_le_mul (by linarith) hSq_cn (Finset.sum_nonneg fun _ _ => abs_nonneg _) hxi_pos.le
        _ = xi ^ 6 := by ring
    have h6_le : xi ^ 6 ≤ xi ^ (3 * m + 5) := pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : 2 * xi ^ (3 * m + 5) ≤ xi ^ (3 * m + 6) := by
      rw [show xi ^ (3 * m + 6) = xi * xi ^ (3 * m + 5) from pow_succ' xi (3 * m + 5)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hVp_len : (Vp.length : ℝ) ≤ xi ^ (2 * m) := by
    dsimp only [Vp]; unfold polyBlockV
    have h1 := charPolyAdd_length
      (charPolyPow hB (charPolySmul (C₀ / (m : ℝ)) (polyBlockP E B hB X j i)) m)
      (charPolyPow hB (charPolySmul (C₀ / (m : ℝ)) (polyBlockD E B hB X i)) m)
    have hP : ((charPolyPow hB (charPolySmul (C₀ / (m : ℝ)) (polyBlockP E B hB X j i)) m).length : ℝ) ≤ xi ^ (2 * m) := by
      have ht := charPolyPow_length hB (charPolySmul (C₀ / (m : ℝ)) (polyBlockP E B hB X j i)) m
      rw [charPolySmul_length] at ht
      calc _ ≤ (((max 1 (polyBlockP E B hB X j i).length : ℕ) : ℝ)) ^ m := by exact_mod_cast ht
        _ ≤ (xi ^ 2) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) (hmax_len _ hPlen) m
        _ = xi ^ (2 * m) := by rw [← pow_mul]
    have hD : ((charPolyPow hB (charPolySmul (C₀ / (m : ℝ)) (polyBlockD E B hB X i)) m).length : ℝ) ≤ xi ^ (2 * m) := by
      have ht := charPolyPow_length hB (charPolySmul (C₀ / (m : ℝ)) (polyBlockD E B hB X i)) m
      rw [charPolySmul_length] at ht
      calc _ ≤ (((max 1 (polyBlockD E B hB X i).length : ℕ) : ℝ)) ^ m := by exact_mod_cast ht
        _ ≤ (xi ^ 2) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) (hmax_len _ hDlen) m
        _ = xi ^ (2 * m) := by rw [← pow_mul]
    have h1' : (Vp.length : ℝ) ≤
        max ((charPolyPow hB (charPolySmul (C₀ / (m : ℝ)) (polyBlockP E B hB X j i)) m).length : ℝ)
          ((charPolyPow hB (charPolySmul (C₀ / (m : ℝ)) (polyBlockD E B hB X i)) m).length : ℝ) := by
      exact_mod_cast h1
    exact h1'.trans (max_le hP hD)
  have hVp_cn : Vp.coeffNorm ≤ xi ^ (2 * m + 1) := by
    dsimp only [Vp]; unfold polyBlockV
    refine (charPolyAdd_coeffNorm _ _).trans ?_
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hC0m : |C₀ / (m : ℝ)| ≤ C₀ := by
      rw [abs_of_pos (by positivity)]; exact div_le_self (by linarith) hm1
    have hP : (charPolyPow hB (charPolySmul (C₀ / (m : ℝ)) (polyBlockP E B hB X j i)) m).coeffNorm ≤ xi ^ (2 * m) := by
      refine (charPolyPow_coeffNorm hB _ m).trans ?_
      rw [charPolySmul_coeffNorm]
      have h1 : |C₀ / (m : ℝ)| * (polyBlockP E B hB X j i).coeffNorm ≤ xi ^ 2 := by
        calc _ ≤ C₀ * (4 * xi) := mul_le_mul hC0m hPcn (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith)
          _ ≤ xi * xi := by nlinarith only [h16C0, hC0, hxi3]
          _ = xi ^ 2 := (sq xi).symm
      calc _ ≤ (xi ^ 2) ^ m := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) h1 m
        _ = xi ^ (2 * m) := by rw [← pow_mul]
    have hD : (charPolyPow hB (charPolySmul (C₀ / (m : ℝ)) (polyBlockD E B hB X i)) m).coeffNorm ≤ xi ^ (2 * m) := by
      refine (charPolyPow_coeffNorm hB _ m).trans ?_
      rw [charPolySmul_coeffNorm]
      have h1 : |C₀ / (m : ℝ)| * (polyBlockD E B hB X i).coeffNorm ≤ xi ^ 2 := by
        calc _ ≤ C₀ * (4 * xi) := mul_le_mul hC0m hDcn (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith)
          _ ≤ xi * xi := by nlinarith only [h16C0, hC0, hxi3]
          _ = xi ^ 2 := (sq xi).symm
      calc _ ≤ (xi ^ 2) ^ m := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) h1 m
        _ = xi ^ (2 * m) := by rw [← pow_mul]
    have h2 : 2 * xi ^ (2 * m) ≤ xi ^ (2 * m + 1) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  -- Assemble all 6 bounds (every exponent is ≤ 15 m ≤ 40 m)!
  refine ⟨⟨hWp_len.trans (hxi_pow_le _ (by omega)), hWp_cn.trans (hxi_pow_le _ (by omega))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨hrl, hrc, hil, hic⟩ := hB_sizes τ hτ
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc _ ≤ (Wp.length : ℝ) * ((polyBlockB_re E B hB X lam j i τ).length : ℝ) := by exact_mod_cast charPolyMul_length hB _ _
        _ ≤ xi ^ (4 * m) * xi ^ (2 * m) := mul_le_mul hWp_len hrl (Nat.cast_nonneg _) (by positivity)
        _ = xi ^ (6 * m) := by rw [← pow_add]; congr 1; omega
        _ ≤ lim := hxi_pow_le _ (by omega)
    · calc _ ≤ Wp.coeffNorm * (polyBlockB_re E B hB X lam j i τ).coeffNorm := charPolyMul_coeffNorm hB _ _
        _ ≤ xi ^ (4 * m + 2) * xi ^ (2 * m + 1) := mul_le_mul hWp_cn hrc (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = xi ^ (6 * m + 3) := by rw [← pow_add]; congr 1; omega
        _ ≤ lim := hxi_pow_le _ (by omega)
    · calc _ ≤ (Wp.length : ℝ) * ((polyBlockB_im E B hB X lam j i τ).length : ℝ) := by exact_mod_cast charPolyMul_length hB _ _
        _ ≤ xi ^ (4 * m) * xi ^ (2 * m) := mul_le_mul hWp_len hil (Nat.cast_nonneg _) (by positivity)
        _ = xi ^ (6 * m) := by rw [← pow_add]; congr 1; omega
        _ ≤ lim := hxi_pow_le _ (by omega)
    · calc _ ≤ Wp.coeffNorm * (polyBlockB_im E B hB X lam j i τ).coeffNorm := charPolyMul_coeffNorm hB _ _
        _ ≤ xi ^ (4 * m + 2) * xi ^ (2 * m + 1) := mul_le_mul hWp_cn hic (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = xi ^ (6 * m + 3) := by rw [← pow_add]; congr 1; omega
        _ ≤ lim := hxi_pow_le _ (by omega)
  · constructor
    · rw [charPolySmul_length]
      calc _ ≤ (Wp.length : ℝ) * (Rp.length : ℝ) := by exact_mod_cast charPolyMul_length hB _ _
        _ ≤ xi ^ (4 * m) * xi ^ (2 * m + 4) := mul_le_mul hWp_len hRp_len (Nat.cast_nonneg _) (by positivity)
        _ = xi ^ (6 * m + 4) := by rw [← pow_add]; congr 1; omega
        _ ≤ lim := hxi_pow_le _ (by omega)
    · rw [charPolySmul_coeffNorm, abs_of_pos (Real.exp_pos _)]
      calc _ ≤ xi ^ m * (Wp.coeffNorm * Rp.coeffNorm) :=
            mul_le_mul hem_le (charPolyMul_coeffNorm hB _ _) (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ ≤ xi ^ m * (xi ^ (4 * m + 2) * xi ^ (3 * m + 5)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hWp_cn hRp_cn (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) (by positivity)
        _ = xi ^ (8 * m + 7) := by rw [← pow_add, ← pow_add]; congr 1; omega
        _ ≤ lim := hxi_pow_le _ (by omega)
  · constructor
    · calc _ ≤ (Wp.length : ℝ) * (Up.length : ℝ) := by exact_mod_cast charPolyMul_length hB _ _
        _ ≤ xi ^ (4 * m) * xi ^ (2 * m + 4) := mul_le_mul hWp_len hUp_len (Nat.cast_nonneg _) (by positivity)
        _ = xi ^ (6 * m + 4) := by rw [← pow_add]; congr 1; omega
        _ ≤ lim := hxi_pow_le _ (by omega)
    · calc _ ≤ Wp.coeffNorm * Up.coeffNorm := charPolyMul_coeffNorm hB _ _
        _ ≤ xi ^ (4 * m + 2) * xi ^ (3 * m + 6) := mul_le_mul hWp_cn hUp_cn (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = xi ^ (7 * m + 8) := by rw [← pow_add]; congr 1; omega
        _ ≤ lim := hxi_pow_le _ (by omega)
  · constructor
    · calc _ ≤ (Wp.length : ℝ) * (Sq.length : ℝ) := by exact_mod_cast charPolyMul_length hB _ _
        _ ≤ xi ^ (4 * m) * xi ^ 4 := mul_le_mul hWp_len hSq_len (Nat.cast_nonneg _) (by positivity)
        _ = xi ^ (4 * m + 4) := by rw [← pow_add]
        _ ≤ lim := hxi_pow_le _ (by omega)
    · calc _ ≤ Wp.coeffNorm * Sq.coeffNorm := charPolyMul_coeffNorm hB _ _
        _ ≤ xi ^ (4 * m + 2) * xi ^ 5 := mul_le_mul hWp_cn hSq_cn (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = xi ^ (4 * m + 7) := by rw [← pow_add]
        _ ≤ lim := hxi_pow_le _ (by omega)
  · constructor
    · rw [charPolySmul_length]
      calc _ ≤ ((charPolyMul hB Wp Vp).length : ℝ) * (Sq.length : ℝ) := by exact_mod_cast charPolyMul_length hB _ _
        _ ≤ ((Wp.length : ℝ) * (Vp.length : ℝ)) * (Sq.length : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast charPolyMul_length hB _ _) (Nat.cast_nonneg _)
        _ ≤ (xi ^ (4 * m) * xi ^ (2 * m)) * xi ^ 4 :=
            mul_le_mul (mul_le_mul hWp_len hVp_len (Nat.cast_nonneg _) (by positivity)) hSq_len (Nat.cast_nonneg _) (by positivity)
        _ = xi ^ (6 * m + 4) := by rw [← pow_add, ← pow_add]; congr 1; omega
        _ ≤ lim := hxi_pow_le _ (by omega)
    · rw [charPolySmul_coeffNorm, abs_of_pos (Real.exp_pos _)]
      calc _ ≤ xi ^ m * ((charPolyMul hB Wp Vp).coeffNorm * Sq.coeffNorm) :=
            mul_le_mul hem_le (charPolyMul_coeffNorm hB _ _) (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ ≤ xi ^ m * ((Wp.coeffNorm * Vp.coeffNorm) * Sq.coeffNorm) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (charPolyMul_coeffNorm hB _ _)
              (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (by positivity)
        _ ≤ xi ^ m * ((xi ^ (4 * m + 2) * xi ^ (2 * m + 1)) * xi ^ 5) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hWp_cn hVp_cn (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
              hSq_cn (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) (by positivity)
        _ = xi ^ (7 * m + 8) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        _ ≤ lim := hxi_pow_le _ (by omega)

end ShaTwistTails.Proofs

