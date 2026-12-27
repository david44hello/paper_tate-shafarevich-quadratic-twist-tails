-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Modified from the version 1 formalization. Earlier material retains its Apache-2.0 grant.
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.PsiCalculus
public import ShaTwistTails.Proofs.Prop21
public import ShaTwistTails.Proofs.Prop31
public import ShaTwistTails.Proofs.Lem32
public import ShaTwistTails.Proofs.Blocks
public import ShaTwistTails.Proofs.LocalizedTransfer
public import ShaTwistTails.Proofs.Assembly

/-!
# Formal statements of all numbered results in version 2 of the manuscript

This file states the two main theorems (Theorem 1.1 and Theorem 1.2), the Section 1 large-deviation
rate properties, and all five supporting numbered results (Proposition 2.1, Proposition 3.1,
Lemma 3.2, Lemma 4.1, Lemma 5.1) in the numbering of the public v2 manuscript.

All cited published/preprint results enter explicitly as typed hypotheses (`Paper207CitedInputs`
and its components); no `axiom` declarations are used anywhere.
-/

@[expose] public section

open scoped ContDiff BigOperators

namespace ShaTwistTails.Paper

/-! ## Section 1: Rate function properties -/

/-- For any short integral elliptic curve `E`, `δ_4 > 0` (the identity element of `Gal(f/ℚ)` fixes
all three roots), `δ_1, δ_2 ≥ 0`, and `δ_1 + δ_2 + δ_4 = 1`. -/
theorem galoisDensity_props (E : ShortEllipticCurve) :
    0 ≤ E.galoisDensity 1 ∧ 0 ≤ E.galoisDensity 2 ∧ 0 < E.galoisDensity 4 ∧
      E.galoisDensity 1 + E.galoisDensity 2 + E.galoisDensity 4 = 1 :=
  ShaTwistTails.Proofs.galoisDensity_props_proof E

/-- For every `λ ∈ [0, 1]` and `u ∈ ℝ`, `Ψ_λ'(0) = μ_λ`, `Ψ_λ''(0) = σ_λ²`, `Ψ_λ''(u) ≥ 1`,
and for `λ > 0`, `Ψ_λ'''(u) < 0` (strictly nonquadratic large-deviation rate). -/
theorem psi_calculus (E : ShortEllipticCurve) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    (∀ u : ℝ, HasDerivAt (Psi E lam) (PsiDeriv E lam u) u) ∧
    (∀ u : ℝ, HasDerivAt (PsiDeriv E lam) (PsiDeriv2 E lam u) u) ∧
    (∀ u : ℝ, HasDerivAt (PsiDeriv2 E lam) (PsiDeriv3 E lam u) u) ∧
    PsiDeriv E lam 0 = muLambda E lam ∧
    PsiDeriv2 E lam 0 = sigmaSqLambda E lam ∧
    (∀ u : ℝ, 1 ≤ PsiDeriv2 E lam u) ∧
    (0 < lam → ∀ u : ℝ, PsiDeriv3 E lam u < 0) :=
  ShaTwistTails.Proofs.psi_calculus_proof E hlam0 hlam1

/-- For `λ ∈ [0, 1]`, `A > 0`, `H > 0`, and `0 < V ≤ A H`, there is a unique positive solution
`u` of `Ψ_λ'(u) = μ_λ + V / H`; it satisfies `V / (H σ_λ²) ≤ u ≤ V / H ≤ A`, and at `λ = 0`
the large-deviation exponent is exact Gaussian: `H (Ψ_0(u) - u Ψ_0'(u)) = -V² / (2 H)`. -/
theorem exists_unique_tilt_u (E : ShortEllipticCurve) {lam A H V : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hA : 0 < A) (hH : 0 < H)
    (hV0 : 0 < V) (hVA : V ≤ A * H) :
    (∃! u : ℝ, 0 < u ∧ PsiDeriv E lam u = muLambda E lam + V / H) ∧
    (∀ u : ℝ, 0 < u → PsiDeriv E lam u = muLambda E lam + V / H →
      V / (H * sigmaSqLambda E lam) ≤ u ∧ u ≤ V / H ∧ u ≤ A ∧
      (lam = 0 → H * (Psi E 0 u - u * PsiDeriv E 0 u) = -(V ^ 2 / (2 * H)))) := by
  refine ⟨ShaTwistTails.Proofs.exists_unique_tilt_u_proof E hlam0 hlam1 hA hH hV0 hVA, ?_⟩
  intro u hu heq
  obtain ⟨h1, h2, h3⟩ := ShaTwistTails.Proofs.tilt_u_bounds E hlam0 hlam1 hH hVA hu heq
  refine ⟨h1, h2, h3, fun hlam => ?_⟩
  subst hlam
  exact ShaTwistTails.Proofs.psi_lambda_zero_rate E hH.ne' heq

/-! ## Theorem 1.1 (Mixed moments) -/

/-- **Theorem 1.1 (Mixed moments).**
Given a rational elliptic curve `E` with short integral model `y² = x³ + A x + B`, the cited
arithmetic/analytic inputs `inp : Paper207CitedInputs E`, and fixed real exponents `a, b ≥ 0`
with `k = a + b > 0`, there exist constants `0 < c ≤ C` and `X₀ ≥ 3` (depending on `E, a, b` and
the input constants) such that for all `X ≥ X₀`,
`c X (log X)^{k(k-1)/2 + ∑_c δ_c(c^{-b} - 1)} ≤ ∑_{d ∈ R_E(X)} L_d^a S_d^b ≤ C X (log X)^{...}`. -/
theorem thm_1_1_mixed_moments (E : ShortEllipticCurve) (inp : Paper207CitedInputs E)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < a + b) :
    ∃ (c C X₀ : ℝ), 0 < c ∧ c ≤ C ∧ 3 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        c * X * (Real.log X) ^ (momentExponent E a b) ≤
          (∑ d ∈ rankZeroFinset E X,
            ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b) ∧
        (∑ d ∈ rankZeroFinset E X,
            ((inp.bsd.LCont d 1).re) ^ a * (normShaOrder E d) ^ b) ≤
          C * X * (Real.log X) ^ (momentExponent E a b) :=
  ShaTwistTails.Proofs.thm_1_1_mixed_moments_proof E inp ha hb hk

/-! ## Theorem 1.2 (Upper tails) -/

/-- **Theorem 1.2 (Upper tails).**
Given a rational elliptic curve `E`, the cited inputs `inp : Paper207CitedInputs E`, and fixed
`λ ∈ [0, 1]` and `A > 0`, there exist constants `0 < c ≤ C` and `X₀ ≥ 16` such that uniformly for
all `X ≥ X₀` and all `V` with `σ_λ √H ≤ V ≤ A H` (where `H = log log X`), there is a unique positive `u` solving `Ψ_λ'(u) = μ_λ + V / H`, and
`c (X / (1 + u √H)) exp(H [Ψ_λ(u) - u Ψ_λ'(u)]) ≤ #{d ∈ R_E(X) : Y_λ(d) ≥ μ_λ H + V} ≤ C ...`. -/
theorem thm_1_2_upper_tails (E : ShortEllipticCurve) (inp : Paper207CitedInputs E)
    {lam A : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hA : 0 < A) :
    ∃ (c C X₀ : ℝ), 0 < c ∧ c ≤ C ∧ 16 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        let H := logLog X
        ∀ V : ℝ,
          sigmaLambda E lam * Real.sqrt H ≤ V →
          V ≤ A * H →
          (∃! u : ℝ, 0 < u ∧ PsiDeriv E lam u = muLambda E lam + V / H) ∧
          ∀ u : ℝ, 0 < u →
          PsiDeriv E lam u = muLambda E lam + V / H →
          let cnt : ℝ :=
            (((rankZeroFinset E X).filter fun d =>
              muLambda E lam * H + V ≤
                YLambda (inp.bsd.LCont d 1).re (normShaOrder E d) lam).card : ℝ)
          let target : ℝ :=
            (X / (1 + u * Real.sqrt H)) *
              Real.exp (H * (Psi E lam u - u * PsiDeriv E lam u))
          c * target ≤ cnt ∧ cnt ≤ C * target := by
  obtain ⟨c, C, X₀, hc, hcC, hX₀, htail⟩ :=
    ShaTwistTails.Proofs.thm_1_2_upper_tails_proof E inp hlam0 hlam1 hA
  refine ⟨c, C, max X₀ (Real.exp (Real.exp 1)), hc, hcC,
    hX₀.trans (le_max_left _ _), ?_⟩
  intro X hX H V hlo hhi
  have hH : 0 < H := by
    have h1 := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hX)
    rw [Real.log_exp] at h1
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    exact zero_lt_one.trans_le h2
  have hψ := psi_calculus E hlam0 hlam1
  have hσ : 0 < sigmaLambda E lam := by
    apply Real.sqrt_pos.mpr
    rw [← hψ.2.2.2.2.1]
    exact zero_lt_one.trans_le (hψ.2.2.2.2.2.1 0)
  have hV := (mul_pos hσ (Real.sqrt_pos.mpr hH)).trans_le hlo
  exact ⟨(exists_unique_tilt_u E hlam0 hlam1 hA hH hV hhi).1,
    fun u => htail X ((le_max_left _ _).trans hX) V u hlo hhi⟩

/-! ## Supporting numbered results (Propositions 2.1 & 3.1, Lemmas 3.2, 4.1, 5.1) -/

/-- **Proposition 2.1 (`ar:transfer`).**
For any coprime progression with `RS15ProgressionInput` (where `B` is a finite set of primes
containing `2` and `|a_p| ≤ 2` outside `B`), `r ∈ {0, 1}`, and `1 ≤ n ≤ X^{1/100}` coprime to `B`,
`|∫ χ_d(n) dν_r - E_r[ξ(n)]| ≤ C X^{-1/11}`. -/
theorem prop_2_1_transfer (E : ShortEllipticCurve) (B : Finset ℕ)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) (Lval : ℤ → ℝ)
    (rs : RS15ProgressionInput E B N₀ κ a Φ Lval) (r : Fin 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ n : ℕ, 1 ≤ n →
      (∀ p ∈ B, ¬ p ∣ n) → (n : ℝ) ≤ X ^ (1 / 100 : ℝ) →
      let M_r := (if r = 0 then rs.c0 else rs.c1) * X
      |progAvg N₀ κ a Φ M_r X Lval r (fun d => (chiQuad d n : ℝ)) -
        indepMonomialExp E r n| ≤ C * X ^ (-(1 / 11 : ℝ)) :=
  ShaTwistTails.Proofs.prop_2_1_transfer_proof E B rs.h2B hhasse N₀ κ a Φ Lval rs r

/-- **Proposition 3.1 (`maj:rh`).**
Under the elliptic-curve RH explicit-formula input `EllipticRHExplicitInput E B N dom Lval`,
there is a constant `C_E > 0` such that for every `X ≥ 2`, every fundamental discriminant `d`
satisfying `dom d`, `0 < |d| ≤ 3 X`, and `0 < Lval d`, and every `2 ≤ x ≤ X`,
`log L_d ≤ P(x, d) + C_E (log X / log x)`. -/
theorem prop_3_1_rh_majorant (E : ShortEllipticCurve) (B : Finset ℕ) (N : ℕ) (hN : 0 < N)
    (dom : ℤ → Prop) (Lval : ℤ → ℝ) (rh : EllipticRHExplicitInput E B N dom Lval) :
    ∃ C_E : ℝ, 0 < C_E ∧ ∀ X : ℝ, 2 ≤ X →
      ∀ d : ℤ, Int.IsFundamentalDiscr d → dom d → (|d| : ℝ) ≤ 3 * X → 0 < Lval d →
      ∀ x : ℝ, 2 ≤ x → x ≤ X →
        Real.log (Lval d) ≤ P_sum E B x d + C_E * (Real.log X / Real.log x) :=
  ShaTwistTails.Proofs.prop_3_1_rh_majorant_proof E B N hN dom Lval rh

/-- **Lemma 3.2 (`maj:rough`).**
For every fixed `k > 0`, on any coprime progression satisfying the transfer and RH majorant
inputs (with `Int.IsFundamentalDiscr d` and `dom d` on the support of `Φ`),
`∫ L_d^k dν_0 ≤ exp(C H)` for all sufficiently large `X`. -/
theorem lem_3_2_rough_moments (E : ShortEllipticCurve) (B : Finset ℕ)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (primes : PrimeSumCitedInput E B)
    (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) (dom : ℤ → Prop) (Lval : ℤ → ℝ)
    (hprog_fund : ∀ X : ℝ, 2 ≤ X → ∀ d ∈ coprimeProgFinset N₀ κ a X,
      Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 → Int.IsFundamentalDiscr d ∧ dom d)
    (rs : RS15ProgressionInput E B N₀ κ a Φ Lval)
    (N : ℕ) (hN : 0 < N) (rh : EllipticRHExplicitInput E B N dom Lval)
    {k : ℝ} (hk : 0 < k) :
    ∃ (C X₀ : ℝ), 0 < C ∧ 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      progAvg N₀ κ a Φ (rs.c0 * X) X Lval 0 (fun d => (Lval d) ^ k) ≤
        Real.exp (C * logLog X) :=
  ShaTwistTails.Proofs.lem_3_2_rough_moments_proof E B hhasse primes N₀ κ a Φ dom Lval
    (fun X hX d hd hΦ => by
      obtain ⟨hfund, hdom⟩ := hprog_fund X hX d hd hΦ
      exact (rh.ray d hfund hdom).nonneg) hprog_fund rs N hN rh hk

/-- **Lemma 4.1 (`lem:independent`, Independent estimates).**
For a finite set of primes `B` containing `2`, with `|a_p| ≤ 2`, `c_p ∈ {1, 2, 4}` outside `B`,
`PrimeSumCitedInput E B`, and fixed `K ≥ 1`, there exist `δ₀ > 0` and `δ`-uniform constants
`0 < cZ ≤ CZ`, `CU > 0` (and for each `A > 0` a constant `C_A > 0`) such that for every
`0 < δ ≤ δ₀`, uniformly for `X ≥ X₀(δ)`, `0 ≤ u ≤ K`, `0 ≤ λ ≤ 1`, `r ∈ {0, 1}`, and
`1 ≤ n ≤ j ≤ J(H, δ)`:
1. `cZ exp(H_n Ψ_λ(u)) ≤ ∏_{i=1}^n Z_i ≤ CZ exp(H_n Ψ_λ(u))`;
2. Exponential moments `E_r[exp(A(|P_i|+D_i))]` and `E_r[W_i/Z_i exp(A(|P_i|+D_i))]` are
   bounded by `C_A` for `1 < i ≤ j` and by `exp(C_A H)` for `i = 1`;
3. Unit-interval anti-concentration `E_r[W^{[n]} 1_{|S^{[n]}-y| ≤ 1}] ≤ CU / √H`;
4. Local CLT `\eqref{eq:localclt}` for any real function `F` with compactly supported `C²`
   Fourier transform `h` (`F x = (2π)⁻¹ ∫_{-T}^T h τ exp(i τ x) dτ`), uniformly for
   `|y - H_n Ψ_λ'(u)| ≤ C₁ √H`. -/
theorem lem_4_1_independent (E : ShortEllipticCurve) (B : Finset ℕ)
    (hB_prime : ∀ p ∈ B, p.Prime) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    (primes : PrimeSumCitedInput E B)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ (δ₀ cZ CZ CU : ℝ), 0 < δ₀ ∧ 0 < cZ ∧ cZ ≤ CZ ∧ 0 < CU ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
          ∀ u lam : ℝ, 0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
          ∀ r : Fin 2,
          let J := blockJ (logLog X) δ
          ∀ j n : ℕ, 1 ≤ n → n ≤ j → j ≤ J →
            (cZ * Real.exp (blockH X n * Psi E lam u) ≤
                ∏ i ∈ Finset.Icc 1 n, blockZ E B X u lam r j i ∧
             ∏ i ∈ Finset.Icc 1 n, blockZ E B X u lam r j i ≤
                CZ * Real.exp (blockH X n * Psi E lam u)) ∧
            (∀ y : ℝ,
              let S := (Finset.Icc 1 n).biUnion (primeBlock B X)
              indepExp E r S (fun assign =>
                let χ := extAssign S assign
                if |prefixS E B X lam j n χ - y| ≤ 1 then
                  prefixWNorm E B X u lam r j n χ
                else 0) ≤ CU / Real.sqrt (logLog X))) ∧
      (∀ A : ℝ, 0 < A → ∃ C_A : ℝ, 0 < C_A ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
          ∀ u lam : ℝ, 0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
          ∀ r : Fin 2,
          let J := blockJ (logLog X) δ
          ∀ j i : ℕ, 1 ≤ i → i ≤ j → j ≤ J →
            let S := primeBlock B X i
            let expMom : ℝ := indepExp E r S (fun assign =>
              let χ := extAssign S assign
              Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)))
            let tiltMom : ℝ := indepExp E r S (fun assign =>
              let χ := extAssign S assign
              blockWNorm E B X u lam r j i χ *
                Real.exp (A * (|blockP E B X j i χ| + blockD E B X i χ)))
            if i = 1 then
              expMom ≤ Real.exp (C_A * logLog X) ∧ tiltMom ≤ Real.exp (C_A * logLog X)
            else
              expMom ≤ C_A ∧ tiltMom ≤ C_A) ∧
      (∀ (T C₁ ε : ℝ) (F : ℝ → ℝ) (h : ℝ → ℂ),
        0 < T → 0 < C₁ → 0 < ε →
        ContinuousOn h (Set.uIcc (-T) T) →
        (∀ x : ℝ, (F x : ℂ) =
          (2 * Real.pi : ℂ)⁻¹ * ∫ τ in (-T)..T, h τ * Complex.exp (Complex.I * (τ : ℂ) * (x : ℂ))) →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
          ∀ u lam : ℝ, 0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
          ∀ r : Fin 2,
          let H := logLog X
          let J := blockJ H δ
          ∀ j n : ℕ, 1 ≤ n → n ≤ j → j ≤ J →
          ∀ y : ℝ, |y - blockH X n * PsiDeriv E lam u| ≤ C₁ * Real.sqrt H →
            let S := (Finset.Icc 1 n).biUnion (primeBlock B X)
            |indepExp E r S (fun assign =>
                let χ := extAssign S assign
                prefixWNorm E B X u lam r j n χ * F (prefixS E B X lam j n χ - y)) -
              ((h 0).re / Real.sqrt (2 * Real.pi * H * PsiDeriv2 E lam u)) *
                Real.exp (-((y - blockH X n * PsiDeriv E lam u) ^ 2) /
                  (2 * H * PsiDeriv2 E lam u))| ≤ ε / Real.sqrt H) :=
  ShaTwistTails.Proofs.lem_4_1_independent_proof E B hB_prime h2B hhasse hcp primes hK

/-- **Lemma 5.1 (`lem:local`, Localized transfer).**
Assume Hasse, the three allowed local values outside B, the prime estimates, and a
progression with nonnegative supported weights and the two twisted averages.
For fixed `K ≥ 1`, there exist constants `C_unit > 0`, `C₀ ≥ 2 (K + 1) e²`, `C₃ ≥ 1`, and
`δ₀ > 0` (all independent of `C₁`) such that:
1. For every `0 < δ ≤ δ₀`, sufficiently large `X ≥ X₀(δ)`, `0 ≤ u ≤ K`, `0 ≤ λ ≤ 1`,
   `r ∈ {0, 1}`, `1 ≤ n ≤ j ≤ J`, and every permitted trailing character polynomial `Y` after
   block `n`, `sup_{y ∈ ℝ} ∫_{|S^{[n]}-y| ≤ 1} W^{[n]} Y dν_r ≤ C_unit H^{-1/2}` (with `C_unit`
   held fixed as `δ` decreases);
2. For each fixed `C₁ > 0`, after choosing `δ ≤ δ₁(C₁)` sufficiently small, there exist `W ≥ 1`,
   `c_low > 0`, and `X₀ ≥ 16` such that for `|y - H_j Ψ_λ'(u)| ≤ C₁ √H`,
   `∫_{G_j ∩ {|S_j - y| ≤ W}} exp(u S_j - r P_j) dν_r ≥ c_low exp(H_j Ψ_λ(u)) H^{-1/2}`,
   where S and P denote the full prefix sums through j. -/
theorem lem_5_1_localized_transfer (E : ShortEllipticCurve) (B : Finset ℕ)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    (primes : PrimeSumCitedInput E B)
    (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) (Lval : ℤ → ℝ)
    (hL_nonneg : ∀ X : ℝ, 2 ≤ X → ∀ d ∈ coprimeProgFinset N₀ κ a X,
      Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 → 0 ≤ Lval d)
    (rs : RS15ProgressionInput E B N₀ κ a Φ Lval)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ (C_unit C₀ C₃ δ₀ : ℝ),
      0 < C_unit ∧ 2 * (K + 1) * Real.exp 2 ≤ C₀ ∧ 1 ≤ C₃ ∧ 0 < δ₀ ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
          ∀ u lam : ℝ, 0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
          ∀ r : Fin 2,
          let H := logLog X
          let J := blockJ H δ
          let M_r := (if r = 0 then rs.c0 else rs.c1) * X
          ∀ j n : ℕ, 1 ≤ n → n ≤ j → j ≤ J →
            let b_n : ℝ := (1 / 1000 : ℝ) +
              C₃ * ∑ i ∈ Finset.Ioc n J, blockTheta H i * (blockM H i : ℝ)
            ∀ Y : CharPoly B,
              Y.supportedAbove (blockX X n) →
              Y.nonnegOnAssign →
              Y.indepMean E r ≤ 1 →
              (Y.length : ℝ) ≤ X ^ b_n →
              Y.coeffNorm ≤ X ^ b_n →
              ∀ y : ℝ,
                progAvg N₀ κ a Φ M_r X Lval r (fun d =>
                  if |prefixS E B X lam j n (chiQuad d) - y| ≤ 1 then
                    prefixWNorm E B X u lam r j n (chiQuad d) * Y.eval (chiQuad d)
                  else 0) ≤ C_unit / Real.sqrt H) ∧
      (∀ C₁ : ℝ, 0 < C₁ → ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
          ∃ (W c_low X₀ : ℝ), 1 ≤ W ∧ 0 < c_low ∧ 16 ≤ X₀ ∧
            ∀ X : ℝ, X₀ ≤ X →
            ∀ u lam : ℝ, 0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
            ∀ r : Fin 2,
            let H := logLog X
            let J := blockJ H δ
            let M_r := (if r = 0 then rs.c0 else rs.c1) * X
            ∀ j : ℕ, 1 ≤ j → j ≤ J →
            ∀ y : ℝ, |y - blockH X j * PsiDeriv E lam u| ≤ C₁ * Real.sqrt H →
              progAvg N₀ κ a Φ M_r X Lval r (fun d =>
                if (∀ i ∈ Finset.Icc 1 j,
                      |blockP E B X j i (chiQuad d)| ≤ (blockM H i : ℝ) / C₀ ∧
                      blockD E B X i (chiQuad d) ≤ (blockM H i : ℝ) / C₀) ∧
                    |prefixS E B X lam j j (chiQuad d) - y| ≤ W then
                  Real.exp (u * prefixS E B X lam j j (chiQuad d) -
                    (r.1 : ℝ) * ∑ i ∈ Finset.Icc 1 j, blockP E B X j i (chiQuad d))
                else 0) ≥
                c_low * Real.exp (blockH X j * Psi E lam u) / Real.sqrt H) := by
  obtain ⟨C_unit, C₀, C₃, δ₀, hCu, hC0, hC3, hδ0, hup, hlow⟩ :=
    ShaTwistTails.Proofs.lem_5_1_localized_transfer_proof E B hhasse hcp primes N₀ κ a Φ Lval
      hL_nonneg rs hK
  refine ⟨C_unit, C₀, C₃, δ₀, hCu, hC0, hC3, hδ0, ?_, ?_⟩
  · intro δ hδ0' hδ
    obtain ⟨X₀, hX0, h⟩ := hup δ hδ0' hδ
    exact ⟨X₀, hX0, fun X hX u lam hu0 huK hl0 hl1 r j n hn1 hnj hjJ Y hYa hYn hYm hYl hYc y => by
      convert h X hX u lam hu0 huK hl0 hl1 r j n hn1 hnj hjJ Y hYa hYn hYm hYl hYc y⟩
  · intro C₁ hC1
    obtain ⟨δ₁, hδ1, hδ10, h1⟩ := hlow C₁ hC1
    refine ⟨δ₁, hδ1, hδ10, fun δ hδ0' hδ => ?_⟩
    obtain ⟨W, c_low, X₀, hW, hcl, hX0, h⟩ := h1 δ hδ0' hδ
    exact ⟨W, c_low, X₀, hW, hcl, hX0, fun X hX u lam hu0 huK hl0 hl1 r j hj1 hjJ y hy => by
      convert h X hX u lam hu0 huK hl0 hl1 r j hj1 hjJ y hy⟩

end ShaTwistTails.Paper
