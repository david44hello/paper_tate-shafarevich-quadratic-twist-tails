-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ShaTwistTails.Defs

/-!
# The good-prime product in RS15, Proposition 2

At `v = 1` and `s = 0`, equation (35) separates the coefficient of the squarefree
part from the twisted Euler product. Only the primes dividing `n` change factors.
-/

@[expose] public section

open scoped BigOperators

namespace ShaTwistTails

/-! ## Finite changes of Euler factors -/

variable {E : ShortEllipticCurve} {B : Finset ℕ} {n p : ℕ}

/-- Hasse gives `D_p ≥ (1 - w)²`. The unrestricted factor is positive even at `p = 2`. -/
lemma rs15EulerFactor_pos (hp : p.Prime) (hap : |E.ap p| ≤ 2) :
    0 < rs15EulerFactor E p := by
  let w : ℝ := 1 / (p : ℝ)
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hw : 0 < w := by unfold w; positivity
  have hw1 : w < 1 := (div_lt_one (by positivity : (0 : ℝ) < p)).mpr hp1
  have ha : E.ap p ^ 2 ≤ (2 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa using hap)
  have hD : 0 ≤ (1 + w) ^ 2 - E.ap p ^ 2 * w := by
    nlinarith [sq_nonneg (1 - w), mul_le_mul_of_nonneg_right ha hw.le]
  exact mul_pos (pow_pos (sub_pos.mpr hw1) 2)
    (add_pos_of_pos_of_nonneg (add_pos one_pos hw) (mul_nonneg hw.le hD))

/-- Once the cutoff reaches `n`, the change in the product is independent of the cutoff. -/
lemma rs15TwistedFactor_prod_eq
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hn : 1 ≤ n) (hnB : ∀ p ∈ B, ¬ p ∣ n) {M : ℕ} (hM : n ≤ M) :
    (∏ p ∈ Nat.primesLE M \ B, rs15TwistedFactor E n p) =
      (∏ p ∈ Nat.primesLE M \ B, rs15EulerFactor E p) *
        ∏ p ∈ n.primeFactors, rs15TwistedFactor E n p / rs15EulerFactor E p := by
  have hsub : n.primeFactors ⊆ Nat.primesLE M \ B := by
    intro p hp
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn hd).trans hM, hpr⟩,
      fun h => hnB p h hd⟩
  rw [← Finset.prod_sdiff (f := rs15TwistedFactor E n) hsub,
      ← Finset.prod_sdiff (f := rs15EulerFactor E) hsub, mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl ?_) (Finset.prod_congr rfl ?_)
  · intro p hp
    obtain ⟨hpM, hpn⟩ := Finset.mem_sdiff.mp hp
    have hpr := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hpM).1
    have hd : ¬ p ∣ n := fun h => hpn (hpr.mem_primeFactors h (Nat.ne_of_gt hn))
    exact ite_eq_right hd
  · intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hap := hhasse p hpr (Finset.mem_sdiff.mp (hsub hp)).2
    exact (mul_div_cancel₀ _ (rs15EulerFactor_pos hpr hap).ne').symm

/-! ## Convergence and conversion of the main term -/

section

variable {G_good : ℝ}
    (hG : Filter.Tendsto (fun M : ℕ => ∏ p ∈ Nat.primesLE M \ B, rs15EulerFactor E p)
      Filter.atTop (nhds G_good))
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hn : 1 ≤ n) (hnB : ∀ p ∈ B, ¬ p ∣ n)

include hG hhasse hn hnB

private lemma rs15TwistedFactor_prod_tendsto :
    Filter.Tendsto (fun M : ℕ => ∏ p ∈ Nat.primesLE M \ B, rs15TwistedFactor E n p)
      Filter.atTop (nhds (G_good *
        ∏ p ∈ n.primeFactors, rs15TwistedFactor E n p / rs15EulerFactor E p)) := by
  refine (hG.mul_const _).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop n] with M hM
  exact (rs15TwistedFactor_prod_eq hhasse hn hnB hM).symm

/-- The limit used to define the twisted good-prime product exists. -/
theorem rs15TwistedG_tendsto :
    Filter.Tendsto (fun M : ℕ => ∏ p ∈ Nat.primesLE M \ B, rs15TwistedFactor E n p)
      Filter.atTop (nhds (rs15TwistedG E B n)) :=
  tendsto_nhds_limUnder ⟨_, rs15TwistedFactor_prod_tendsto hG hhasse hn hnB⟩

/-- Only the unrestricted Euler factors occur in denominators. -/
theorem rs15TwistedG_eq :
    rs15TwistedG E B n = G_good *
      ∏ p ∈ n.primeFactors, rs15TwistedFactor E n p / rs15EulerFactor E p :=
  (rs15TwistedFactor_prod_tendsto hG hhasse hn hnB).limUnder_eq

/-- Combine (35) with the squarefree coefficient, including when some `a_p = 0`. -/
theorem rs15TwistedG_mul_rs15SquarefreeCoeff :
    rs15TwistedG E B n * rs15SquarefreeCoeff E n =
      G_good * ∏ p ∈ n.primeFactors, rs15LocalRatio E p (n.factorization p) := by
  rw [rs15TwistedG_eq hG hhasse hn hnB, rs15SquarefreeCoeff, mul_assoc,
    ← Finset.prod_mul_distrib]
  refine congrArg (G_good * ·) (Finset.prod_congr rfl ?_)
  intro p hp
  obtain ⟨hpr, hd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hk := (hpr.factorization_pos_of_dvd hn0 hd).ne'
  rw [div_mul_eq_mul_div]
  by_cases ho : Odd (n.factorization p) <;>
    simp [rs15TwistedFactor, rs15EulerFactor, rs15EulerFactorVal, rs15LocalRatio, hd, hk, ho]

end

end ShaTwistTails
