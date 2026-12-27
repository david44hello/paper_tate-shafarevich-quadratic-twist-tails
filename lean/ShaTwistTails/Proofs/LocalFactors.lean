-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ShaTwistTails.Defs

/-!
# Section 2.1. Local Tamagawa numbers of quadratic twists

The input concerns individual primes and the support of the BSD product.
The common residue modulus and its positive factor are derived below.
-/

@[expose] public section

namespace ShaTwistTails

/-! ## Passage to a common modulus -/

variable {E : ShortEllipticCurve} {bsd : RankZeroBSDInput E} {B : Finset ℕ}

/-- Each local modulus divides the common modulus, so the product is independent
of the fundamental representative of a class. -/
theorem LocalTamagawaFacts.bad_prod_congr {c : ℕ → ℤ → ℕ} (hc : LocalTamagawaFacts E bsd B c)
    {d e : ℤ} (hd : Int.IsFundamentalDiscr d) (he : Int.IsFundamentalDiscr e)
    (h : (d : ZMod (64 * ∏ p ∈ B, p ^ 2)) = e) :
    (∏ p ∈ B, c p d) = ∏ p ∈ B, c p e := by
  have hde := (ZMod.intCast_eq_intCast_iff d e _).mp h
  refine Finset.prod_congr rfl fun p hp => hc.bad_congr p hp d e hd he ?_
  apply hde.of_dvd
  apply Int.natCast_dvd_natCast.mpr
  split
  · exact dvd_mul_right _ _
  · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q ^ 2) hp) _

/-- The Tamagawa factorization of Section 2.1. Extend the positive product over B
by one on classes without a fundamental representative. Primes dividing d that
belong to B are counted only in this first factor. -/
theorem RawTamagawaInput.tamagawa_local (h : RawTamagawaInput E bsd B) :
    ∃ c_bad : ZMod (64 * ∏ p ∈ B, p ^ 2) → ℕ,
      (∀ z, 0 < c_bad z) ∧
      ∀ d : ℤ, Int.IsFundamentalDiscr d →
        bsd.tamagawaProd d =
          c_bad (d : ZMod (64 * ∏ p ∈ B, p ^ 2)) *
            ∏ p ∈ d.natAbs.primeFactors \ B,
              (1 + Nat.card { x : ZMod p //
                x ^ 3 + (((d / (p : ℤ)) ^ 2 * E.A : ℤ) : ZMod p) * x +
                  (((d / (p : ℤ)) ^ 3 * E.B : ℤ) : ZMod p) = 0 }) := by
  obtain ⟨c, hc⟩ := h
  let M := 64 * ∏ p ∈ B, p ^ 2
  let D := {d : ℤ // Int.IsFundamentalDiscr d}
  let residue : D → ZMod M := fun d => (d.val : ZMod M)
  let bad : D → {n : ℕ // 0 < n} := fun d =>
    ⟨∏ p ∈ B, c p d.val, Finset.prod_pos fun p hp => hc.bad_pos p hp d.val d.property⟩
  have hbad : Function.FactorsThrough bad residue := by
    intro d e hde
    exact Subtype.ext (hc.bad_prod_congr d.property e.property hde)
  let c_bad := Function.extend residue bad (fun _ => ⟨1, Nat.zero_lt_one⟩)
  refine ⟨fun z => (c_bad z).val, fun z => (c_bad z).property, ?_⟩
  intro d hd
  have hval : (c_bad d).val = ∏ p ∈ B, c p d :=
    congrArg Subtype.val (hbad.extend_apply _ ⟨d, hd⟩)
  rw [hc.prod_eq d hd, ← Finset.union_sdiff_self_eq_union,
    Finset.prod_union Finset.disjoint_sdiff]
  refine congrArg₂ Nat.mul hval.symm (Finset.prod_congr rfl ?_)
  intro p hp
  obtain ⟨hpd, hpB⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hpd
  rw [hc.good_eq p hprime hpB d hd, ite_eq_left hdvd]

end ShaTwistTails
