-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ShaTwistTails.Defs

@[expose] public section
namespace ShaTwistTails

/-- Multiplying the local bounds gives the conductor divisibility needed even
for ramified twists. -/
lemma TwistConductorAtPrimes.dvd {N q : ℕ} {d : ℤ} (h : TwistConductorAtPrimes N d q)
    (hN : 0 < N) (hq : 0 < q) (hd : d ≠ 0) : q ∣ N * d.natAbs ^ 2 := by
  have hd' := Int.natAbs_ne_zero.mpr hd
  rw [← Nat.factorization_le_iff_dvd hq.ne' (by positivity),
    Nat.factorization_mul hN.ne' (pow_ne_zero _ hd'), Nat.factorization_pow, Finsupp.le_def]
  intro p
  rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p.Prime
  · have := h p hp
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime q hp]
    exact Nat.zero_le _

theorem twist_support {E : ShortEllipticCurve} {bsd : RankZeroBSDInput E}
    (loc : LocalTwistArithmeticInput E bsd) {d : ℤ} {q : ℕ}
    (hm : d ∈ badDiscFactors loc.B) (hq : 0 < q)
    (hc : TwistConductorAtPrimes loc.N d q) (p : ℕ) (hp : p.Prime)
    (hpq : p ∣ q) : p ∈ loc.B := by
  classical
  obtain ⟨hd, hsupp⟩ := (Finset.mem_filter.mp hm).2
  rcases hp.dvd_mul.mp (hpq.trans (hc.dvd loc.hN hq hd.ne_zero)) with hN | hdv
  · exact loc.B_contains_bad p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hN 6) _)
  · exact hsupp p (Nat.mem_primeFactors.mpr
      ⟨hp, hp.dvd_of_dvd_pow hdv, Int.natAbs_ne_zero.mpr hd.ne_zero⟩)

lemma root_one_of_central {v : ℝ} {ε : ℤ} (h : v = (ε : ℝ) * v) (hv : 0 < v) :
    ε = 1 := by
  have : (ε : ℝ) = 1 := mul_right_cancel₀ hv.ne' (by rwa [one_mul, eq_comm])
  exact_mod_cast this

theorem RankZeroBSDInput.pos_imp_rootNumber {E : ShortEllipticCurve}
    (bsd : RankZeroBSDInput E) (d : ℤ) (hd : Int.IsFundamentalDiscr d)
    (hv : 0 < (bsd.LCont d 1).re) : bsd.rootNumber d = 1 :=
  root_one_of_central (bsd.central_fe d hd) hv

theorem Paper207CitedInputs.hN_twist_B {E : ShortEllipticCurve}
    (inp : Paper207CitedInputs E) (d₀ : ℤ) (hm : d₀ ∈ badDiscFactors inp.loc.B) :
    ∀ p : ℕ, p.Prime → p ∣ inp.N_twist d₀ → p ∈ inp.loc.B :=
  twist_support inp.loc hm (inp.hN_twist_pos d₀ hm) (inp.twist_conductor d₀ hm)

end ShaTwistTails
