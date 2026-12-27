-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ShaTwistTails.Defs
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

@[expose] public section

open scoped TensorProduct
namespace ShaTwistTails

/-- Division in the field lifts divisibility to the quotient. -/
theorem twoPrimary_divisible (z : TwoPrimaryCoefficients) (m : ℤ) (hm : m ≠ 0) :
    ∃ w : TwoPrimaryCoefficients, m • w = z := by
  let H := (PadicInt.subring 2).toAddSubgroup
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective H z
  refine ⟨QuotientAddGroup.mk' H (u / (m : ℚ_[2])), ?_⟩
  rw [← map_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hm)]

/-- In rank zero each point is killed by a nonzero integer. Move that integer
across the tensor product after dividing the second factor by it. -/
theorem kummer_tensor_zero {M : Type} [AddCommGroup M] (hr : Module.rank ℤ M = 0)
    (z : M ⊗[ℤ] TwoPrimaryCoefficients) : z = 0 := by
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [hx, hy, zero_add]
  | tmul x y =>
    obtain ⟨m, hm⟩ := (Module.rank_eq_zero_iff_isTorsion.mp hr) (x := x)
    obtain ⟨w, rfl⟩ := twoPrimary_divisible y m.val (nonZeroDivisors.ne_zero m.property)
    change m.val • x = 0 at hm
    rw [← TensorProduct.smul_tmul, hm, TensorProduct.zero_tmul]

/-- Exactness gives an injection of the full Selmer group into finite Sha.
Finiteness is the sufficient special case of corank zero used here. -/
theorem kummer_finite {M S T : Type} [AddCommGroup M] [AddCommGroup S] [AddCommGroup T]
    [Finite T] (hr : Module.rank ℤ M = 0)
    (ι : (M ⊗[ℤ] TwoPrimaryCoefficients) →+ S) (π : S →+ T)
    (he : Function.Exact ι π) : Finite S := by
  apply Finite.of_injective π
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := (he x).mp hx
  rw [kummer_tensor_zero hr z, map_zero]

theorem KummerBSD.normalized {E : ShortEllipticCurve} {d : ℤ} {v Ω : ℝ} {c : ℕ}
    (input : KummerBSD (E.quadTwist d).toAffine v Ω c)
    (hsha : Finite (tateShafarevich (E.quadTwist d).toAffine))
    (ht : Finite (AddCommGroup.torsion (E.quadTwist d).toAffine.Point))
    (hp : 0 < Ω) (hc : 0 < c) (hd : d ≠ 0)
    (hr : Module.rank ℤ (E.quadTwist d).toAffine.Point = 0) :
    normShaOrder E d =
      v * (Nat.card (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) : ℝ) ^ 2 /
      (Real.sqrt (|d| : ℝ) * Ω * (c : ℝ)) := by
  obtain ⟨S, inst, ι, π, _, he, _, hbsd⟩ := input
  have hfin : Finite S := kummer_finite hr ι π he
  have htor : (0 : ℝ) < (Nat.card (AddCommGroup.torsion
      (E.quadTwist d).toAffine.Point) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have habs : 0 < (|d| : ℝ) := by exact_mod_cast abs_pos.mpr hd
  rw [hbsd hfin, div_mul_cancel₀ _ (sq_pos_of_pos htor).ne', normShaOrder]
  field_simp

namespace RankZeroBSDInput

/-- Extract the precise normalized rank-zero formula of Section 2. -/
theorem exact_bsd_rank_zero {E : ShortEllipticCurve} (bsd : RankZeroBSDInput E)
    (d : ℤ) (hd : Int.IsFundamentalDiscr d)
    (hr : Module.rank ℤ (E.quadTwist d).toAffine.Point = 0) :
    normShaOrder E d =
      (bsd.LCont d 1).re *
        (Nat.card (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) : ℝ) ^ 2 /
      (Real.sqrt (|d| : ℝ) * bsd.realPeriod d * (bsd.tamagawaProd d : ℝ)) :=
  (bsd.kummer_bsd d hd).normalized (bsd.sha_finite d hd) (bsd.torsion_finite d hd)
    (bsd.realPeriod_pos d hd) (bsd.tamagawaProd_pos d hd) hd.ne_zero hr

/-- Nonnegativity `L(E_d, 1) ≥ 0` on fundamental discriminants, proved from the exact
rank-zero BSD leading-term formula (`normShaOrder ≥ 0`, positive period/Tamagawa/torsion). -/
lemma L_one_nonneg {E : ShortEllipticCurve} (bsd : RankZeroBSDInput E)
    (d : ℤ) (hd : Int.IsFundamentalDiscr d) :
    0 ≤ (bsd.LCont d 1).re := by
  by_cases h0 : (bsd.LCont d 1).re = 0
  · exact h0.symm.le
  · have hrank : Module.rank ℤ (E.quadTwist d).toAffine.Point = 0 :=
      (bsd.rank_zero_iff d hd).mpr h0
    have hbsd := bsd.exact_bsd_rank_zero d hd hrank
    have hS_nn : 0 ≤ normShaOrder E d := by
      unfold normShaOrder
      exact div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    have : Finite (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) :=
      bsd.torsion_finite d hd
    have : Nonempty (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) :=
      ⟨⟨0, AddSubgroup.zero_mem _⟩⟩
    have ht_pos : (0 : ℝ) <
        (Nat.card (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) : ℝ) :=
      Nat.cast_pos.mpr Nat.card_pos
    have hd_pos : (0 : ℝ) < (|d| : ℝ) := by
      exact_mod_cast abs_pos.mpr hd.ne_zero
    have hden_pos : 0 < Real.sqrt (|d| : ℝ) * bsd.realPeriod d * (bsd.tamagawaProd d : ℝ) :=
      mul_pos (mul_pos (Real.sqrt_pos.mpr hd_pos) (bsd.realPeriod_pos d hd))
        (Nat.cast_pos.mpr (bsd.tamagawaProd_pos d hd))
    have hmul : 0 ≤ (bsd.LCont d 1).re *
        (Nat.card (AddCommGroup.torsion (E.quadTwist d).toAffine.Point) : ℝ) ^ 2 := by
      have h1 := mul_nonneg (hbsd ▸ hS_nn) hden_pos.le
      rwa [div_mul_cancel₀ _ hden_pos.ne'] at h1
    exact nonneg_of_mul_nonneg_left hmul (sq_pos_of_pos ht_pos)

end RankZeroBSDInput

end ShaTwistTails
