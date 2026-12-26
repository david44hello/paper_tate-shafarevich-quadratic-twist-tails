/-
Copyright (C) Dave Goel 2026--now.
Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.Arithmetic
public import ShaTwistTails.Proofs.BlockExpNorm
public import ShaTwistTails.Proofs.BlockMGF
public import ShaTwistTails.Proofs.CharPolyAlg
public import ShaTwistTails.Proofs.Prop31
public import ShaTwistTails.Proofs.PsiCalculus
public import ShaTwistTails.Proofs.TaylorBlock

/-!
# Exponential normalizers, Taylor-weight comparison, and tilted exponential moments (Section 4)

Proves Parts 1 and 2 of Lemma 4.1 (`lem:independent`):
1. `prefix_expNorm_asymptotic`: `|log(∏_{p ≤ x_n, p ∉ B} expFactorSingle) - (log log x_n) Ψ_λ(u)| ≤ C_norm`;
2. relative normalizer approximation: `|blockZ_i - blockZExp_i| ≤ 4 exp(-m_i) blockZExp_i`;
3. prefix normalizer bounds: `cZ exp(H_n Ψ_λ(u)) ≤ ∏_{i ≤ n} Z_i ≤ CZ exp(H_n Ψ_λ(u))` (`δ`-uniform);
4. unweighted and tilted exponential moment bounds: unweighted and tilted (`W_i / Z_i`) exponential moments of
   `exp(A (|P_i| + D_i))` bounded by `C_A` for `i > 1` and `exp(C_A H)` for `i = 1` (`δ`-uniform).
-/

@[expose] public section

open scoped BigOperators Classical

namespace ShaTwistTails.Proofs

/-! ## 1. Prefix exponential normalizer asymptotic -/

/-- Block real exponential normalizer `Z_i^{exp} = ∏_{p ∈ B_i} expFactorSingle`. -/
noncomputable def blockZExp (E : ShortEllipticCurve) (B : Finset ℕ) (X u lam : ℝ)
    (r : Fin 2) (j i : ℕ) : ℝ :=
  ∏ p ∈ primeBlock B X i, expFactorSingle E lam (blockX X j) u r p

lemma blockZExp_eq_indepExp (E : ShortEllipticCurve) (B : Finset ℕ) (X u lam : ℝ)
    (r : Fin 2) (j i : ℕ) :
    blockZExp E B X u lam r j i =
      indepExp E r (primeBlock B X i) (fun assign =>
        let χ := extAssign (primeBlock B X i) assign
        Real.exp (u * blockS E B X lam j i χ - (r.1 : ℝ) * blockP E B X j i χ)) := by
  unfold blockZExp expFactorSingle
  rw [← indepExp_prod_coords E r (primeBlock B X i)
    (fun p x => Real.exp (u * sTerm E lam (blockX X j) p x - (r.1 : ℝ) * pTerm E (blockX X j) p x))]
  congr 1; funext assign
  rw [← Real.exp_sum]
  congr 1
  unfold blockS blockP blockD sTerm pTerm dTerm
  dsimp only
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_attach (primeBlock B X i)]
  apply Finset.sum_congr rfl
  intro ⟨p, hp⟩ _
  simp only [extAssign, hp, ↓reduceDIte]
  ring

lemma blockZExp_pos (E : ShortEllipticCurve) (B : Finset ℕ) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (X u lam : ℝ) (r : Fin 2) (j i : ℕ) :
    0 < blockZExp E B X u lam r j i := by
  unfold blockZExp
  apply Finset.prod_pos
  intro p hp
  have hpr : p.Prime := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1).2
  have hpB : p ∉ B := (Finset.mem_sdiff.mp hp).2
  have hne2 : p ≠ 2 := fun h => hpB (h ▸ h2B)
  have hp2 := hpr.two_le
  exact expFactorSingle_pos E lam (blockX X j) u r (by omega) (hhasse p hpr hpB)

/-- Sum of `muTermUnsmooth` over `Nat.primesLE ⌊y⌋₊ \ B` equals `(log log y) * Psi E lam u + O_K(1)`. -/
lemma sum_muTermUnsmooth_approx (E : ShortEllipticCurve) (B : Finset ℕ)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    (primes : PrimeSumCitedInput E B) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C_mu : ℝ, 0 < C_mu ∧ ∀ y u lam : ℝ, 3 ≤ y → 0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 →
      ∀ r : Fin 2,
        |(∑ p ∈ Nat.primesLE ⌊y⌋₊ \ B, muTermUnsmooth E lam u r p) -
          Real.log (Real.log y) * Psi E lam u| ≤ C_mu := by
  obtain ⟨C_ap, hCap_pos, hap_sum⟩ := eq_ar_prime_sum_ap E B primes
  obtain ⟨C_m2, hCm2_pos, hm2⟩ := primes.mertens_second
  obtain ⟨C_1, hC1_pos, hcp1⟩ := eq_ar_prime_sum_cp E B primes (by simp : (1 : ℕ) ∈ ({1, 2, 4} : Finset ℕ))
  obtain ⟨C_2, hC2_pos, hcp2⟩ := eq_ar_prime_sum_cp E B primes (by simp : (2 : ℕ) ∈ ({1, 2, 4} : Finset ℕ))
  obtain ⟨C_4, hC4_pos, hcp4⟩ := eq_ar_prime_sum_cp E B primes (by simp : (4 : ℕ) ∈ ({1, 2, 4} : Finset ℕ))
  let CB : ℝ := ∑ p ∈ B, (1 : ℝ) / (p : ℝ)
  have hCB_nn : 0 ≤ CB := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨(K + 1) * (K + 2) * C_ap + (K + 1) * (C_m2 + CB) + (C_1 + C_2 + C_4) + 1, by positivity, ?_⟩
  intro y u lam hy hu0 huK hlam0 hlam1 r
  let S := Nat.primesLE ⌊y⌋₊ \ B
  have hS_split :
      ∑ p ∈ S, muTermUnsmooth E lam u r p =
        ((u - (r.1 : ℝ)) * (u + (r.1 : ℝ) + 1) / 2) * (∑ p ∈ S, (E.ap p) ^ 2 / (p : ℝ)) -
        (u - (r.1 : ℝ)) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) +
        (((1 : ℝ) ^ (-(u * lam)) - 1) * (∑ p ∈ S.filter (fun p => E.cp p = 1), (1 : ℝ) / (p : ℝ)) +
         ((2 : ℝ) ^ (-(u * lam)) - 1) * (∑ p ∈ S.filter (fun p => E.cp p = 2), (1 : ℝ) / (p : ℝ)) +
         ((4 : ℝ) ^ (-(u * lam)) - 1) * (∑ p ∈ S.filter (fun p => E.cp p = 4), (1 : ℝ) / (p : ℝ))) := by
    unfold muTermUnsmooth
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hmid : ∑ p ∈ S, (u - (r.1 : ℝ)) / (p : ℝ) = (u - (r.1 : ℝ)) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
    rw [hmid]
    congr 1
    -- Partition S by c_p ∈ {1, 2, 4}
    have hpart : ∀ f : ℕ → ℝ,
        ∑ p ∈ S, f p =
          (∑ p ∈ S.filter (fun p => E.cp p = 1), f p) +
          (∑ p ∈ S.filter (fun p => E.cp p = 2), f p) +
          (∑ p ∈ S.filter (fun p => E.cp p = 4), f p) := by
      intro f
      have hdisj12 : Disjoint (S.filter fun p => E.cp p = 1) (S.filter fun p => E.cp p = 2) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hdisj12_4 : Disjoint (S.filter (fun p => E.cp p = 1) ∪ S.filter (fun p => E.cp p = 2))
          (S.filter fun p => E.cp p = 4) := by
        rw [Finset.disjoint_left]; intro p h12 h4
        have := (Finset.mem_filter.mp h4).2
        rcases Finset.mem_union.mp h12 with h1 | h2
        · have := (Finset.mem_filter.mp h1).2; omega
        · have := (Finset.mem_filter.mp h2).2; omega
      have hunion : S = (S.filter (fun p => E.cp p = 1) ∪ S.filter (fun p => E.cp p = 2)) ∪
          S.filter (fun p => E.cp p = 4) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hp
          have hpr : p.Prime := (Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2
          have hpB : p ∉ B := (Finset.mem_sdiff.mp hp).2
          rcases hcp p hpr hpB with h | h | h
          · exact Or.inl (Or.inl ⟨hp, h⟩)
          · exact Or.inl (Or.inr ⟨hp, h⟩)
          · exact Or.inr ⟨hp, h⟩
        · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj12_4, Finset.sum_union hdisj12]
    rw [hpart]
    congr 1
    · congr 1
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p hp
        rw [(Finset.mem_filter.mp hp).2]; push_cast; ring
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p hp
        rw [(Finset.mem_filter.mp hp).2]; push_cast; ring
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p hp
      rw [(Finset.mem_filter.mp hp).2]; push_cast; ring
  have hPsi_split :
      Real.log (Real.log y) * Psi E lam u =
        ((u - (r.1 : ℝ)) * (u + (r.1 : ℝ) + 1) / 2) * Real.log (Real.log y) -
        (u - (r.1 : ℝ)) * Real.log (Real.log y) +
        (((1 : ℝ) ^ (-(u * lam)) - 1) * (E.galoisDensity 1 * Real.log (Real.log y)) +
         ((2 : ℝ) ^ (-(u * lam)) - 1) * (E.galoisDensity 2 * Real.log (Real.log y)) +
         ((4 : ℝ) ^ (-(u * lam)) - 1) * (E.galoisDensity 4 * Real.log (Real.log y))) := by
    unfold Psi
    have hr_id : (u - (r.1 : ℝ)) * (u + (r.1 : ℝ) + 1) / 2 - (u - (r.1 : ℝ)) = u * (u - 1) / 2 := by
      fin_cases r <;> simp <;> ring
    have hexp_eq : ∀ c : ℝ, c ^ (-lam * u) = c ^ (-(u * lam)) := fun c => by congr 1; ring
    rw [hexp_eq 1, hexp_eq 2, hexp_eq 4]
    linear_combination -Real.log (Real.log y) * hr_id
  -- Bound each of the 5 error terms!
  have h1p_diff : |(∑ p ∈ S, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y)| ≤ C_m2 + CB := by
    have hsplit : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y) =
        ((∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y)) -
        ∑ p ∈ Nat.primesLE ⌊y⌋₊ ∩ B, (1 : ℝ) / (p : ℝ) := by
      have h := Finset.sum_union (Finset.disjoint_sdiff_inter (Nat.primesLE ⌊y⌋₊) B)
        (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      rw [Finset.sdiff_union_inter] at h
      dsimp only [S]; linarith
    have hinter : |∑ p ∈ Nat.primesLE ⌊y⌋₊ ∩ B, (1 : ℝ) / (p : ℝ)| ≤ CB := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => by positivity
    rw [hsplit]
    linarith [abs_sub ((∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y))
      (∑ p ∈ Nat.primesLE ⌊y⌋₊ ∩ B, (1 : ℝ) / (p : ℝ)), hm2 y hy]
  have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := by fin_cases r <;> norm_num
  have hr1 : (r.1 : ℝ) ≤ 1 := by fin_cases r <;> norm_num
  have hα1 : |u - (r.1 : ℝ)| ≤ K + 1 := by rw [abs_le]; constructor <;> linarith
  have hα2 : |(u - (r.1 : ℝ)) * (u + (r.1 : ℝ) + 1) / 2| ≤ (K + 1) * (K + 2) := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : |u + (r.1 : ℝ) + 1| ≤ K + 2 := by rw [abs_le]; constructor <;> linarith
    have hmul := mul_le_mul hα1 h2 (abs_nonneg _) (by linarith)
    linarith [mul_nonneg (by linarith : 0 ≤ K + 1) (by linarith : 0 ≤ K + 2)]
  have hc_abs : ∀ c : ℝ, 1 ≤ c → |c ^ (-(u * lam)) - 1| ≤ 1 := by
    intro c hc
    have hnn : 0 ≤ c ^ (-(u * lam)) := Real.rpow_nonneg (by linarith) _
    have hle : c ^ (-(u * lam)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc (by nlinarith)
    rw [abs_le]; constructor <;> linarith
  rw [hS_split, hPsi_split]
  set E_ap := (∑ p ∈ S, (E.ap p) ^ 2 / (p : ℝ)) - Real.log (Real.log y)
  set E_1p := (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y)
  set E_c1 := (∑ p ∈ S.filter (fun p => E.cp p = 1), (1 : ℝ) / (p : ℝ)) -
      E.galoisDensity 1 * Real.log (Real.log y)
  set E_c2 := (∑ p ∈ S.filter (fun p => E.cp p = 2), (1 : ℝ) / (p : ℝ)) -
      E.galoisDensity 2 * Real.log (Real.log y)
  set E_c4 := (∑ p ∈ S.filter (fun p => E.cp p = 4), (1 : ℝ) / (p : ℝ)) -
      E.galoisDensity 4 * Real.log (Real.log y)
  have hdiff_all :
      ((u - (r.1 : ℝ)) * (u + (r.1 : ℝ) + 1) / 2) * (∑ p ∈ S, (E.ap p) ^ 2 / (p : ℝ)) -
      (u - (r.1 : ℝ)) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) +
      (((1 : ℝ) ^ (-(u * lam)) - 1) * (∑ p ∈ S.filter (fun p => E.cp p = 1), (1 : ℝ) / (p : ℝ)) +
       ((2 : ℝ) ^ (-(u * lam)) - 1) * (∑ p ∈ S.filter (fun p => E.cp p = 2), (1 : ℝ) / (p : ℝ)) +
       ((4 : ℝ) ^ (-(u * lam)) - 1) * (∑ p ∈ S.filter (fun p => E.cp p = 4), (1 : ℝ) / (p : ℝ))) -
      (((u - (r.1 : ℝ)) * (u + (r.1 : ℝ) + 1) / 2) * Real.log (Real.log y) -
       (u - (r.1 : ℝ)) * Real.log (Real.log y) +
       (((1 : ℝ) ^ (-(u * lam)) - 1) * (E.galoisDensity 1 * Real.log (Real.log y)) +
        ((2 : ℝ) ^ (-(u * lam)) - 1) * (E.galoisDensity 2 * Real.log (Real.log y)) +
        ((4 : ℝ) ^ (-(u * lam)) - 1) * (E.galoisDensity 4 * Real.log (Real.log y)))) =
      ((u - (r.1 : ℝ)) * (u + (r.1 : ℝ) + 1) / 2) * E_ap -
      (u - (r.1 : ℝ)) * E_1p +
      ((1 : ℝ) ^ (-(u * lam)) - 1) * E_c1 +
      ((2 : ℝ) ^ (-(u * lam)) - 1) * E_c2 +
      ((4 : ℝ) ^ (-(u * lam)) - 1) * E_c4 := by
    dsimp only [E_ap, E_1p, E_c1, E_c2, E_c4]; ring
  rw [hdiff_all]
  have b1 : |((u - (r.1 : ℝ)) * (u + (r.1 : ℝ) + 1) / 2) * E_ap| ≤ (K + 1) * (K + 2) * C_ap := by
    rw [abs_mul]; exact mul_le_mul hα2 (hap_sum y hy) (abs_nonneg _) (by positivity)
  have b2 : |(u - (r.1 : ℝ)) * E_1p| ≤ (K + 1) * (C_m2 + CB) := by
    rw [abs_mul]; exact mul_le_mul hα1 h1p_diff (abs_nonneg _) (by linarith)
  have b3 : |((1 : ℝ) ^ (-(u * lam)) - 1) * E_c1| ≤ C_1 := by
    rw [abs_mul]; calc _ ≤ 1 * C_1 := mul_le_mul (hc_abs 1 le_rfl) (hcp1 y hy) (abs_nonneg _) (by norm_num)
      _ = C_1 := one_mul _
  have b4 : |((2 : ℝ) ^ (-(u * lam)) - 1) * E_c2| ≤ C_2 := by
    rw [abs_mul]; calc _ ≤ 1 * C_2 := mul_le_mul (hc_abs 2 (by norm_num)) (hcp2 y hy) (abs_nonneg _) (by norm_num)
      _ = C_2 := one_mul _
  have b5 : |((4 : ℝ) ^ (-(u * lam)) - 1) * E_c4| ≤ C_4 := by
    rw [abs_mul]; calc _ ≤ 1 * C_4 := mul_le_mul (hc_abs 4 (by norm_num)) (hcp4 y hy) (abs_nonneg _) (by norm_num)
      _ = C_4 := one_mul _
  have t1 := abs_add_le
    (((u - (r.1 : ℝ)) * (u + (r.1 : ℝ) + 1) / 2) * E_ap - (u - (r.1 : ℝ)) * E_1p +
      ((1 : ℝ) ^ (-(u * lam)) - 1) * E_c1 + ((2 : ℝ) ^ (-(u * lam)) - 1) * E_c2)
    (((4 : ℝ) ^ (-(u * lam)) - 1) * E_c4)
  have t2 := abs_add_le
    (((u - (r.1 : ℝ)) * (u + (r.1 : ℝ) + 1) / 2) * E_ap - (u - (r.1 : ℝ)) * E_1p +
      ((1 : ℝ) ^ (-(u * lam)) - 1) * E_c1)
    (((2 : ℝ) ^ (-(u * lam)) - 1) * E_c2)
  have t3 := abs_add_le
    (((u - (r.1 : ℝ)) * (u + (r.1 : ℝ) + 1) / 2) * E_ap - (u - (r.1 : ℝ)) * E_1p)
    (((1 : ℝ) ^ (-(u * lam)) - 1) * E_c1)
  have t4 := abs_sub
    (((u - (r.1 : ℝ)) * (u + (r.1 : ℝ) + 1) / 2) * E_ap)
    ((u - (r.1 : ℝ)) * E_1p)
  linarith

/-- Prefix real exponential normalizer asymptotic:
`|log(∏_{p ≤ x_n, p ∉ B} expFactorSingle) - (log log x_n) * Psi E lam u| ≤ C_norm`. -/
theorem prefix_expNorm_asymptotic (E : ShortEllipticCurve) (B : Finset ℕ) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    (primes : PrimeSumCitedInput E B) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C_norm : ℝ, 0 < C_norm ∧ ∀ x_n x_j u lam : ℝ, 3 ≤ x_n → x_n ≤ x_j →
      0 ≤ u → u ≤ K → 0 ≤ lam → lam ≤ 1 → ∀ r : Fin 2,
        |Real.log (∏ p ∈ Nat.primesLE ⌊x_n⌋₊ \ B, expFactorSingle E lam x_j u r p) -
          Real.log (Real.log x_n) * Psi E lam u| ≤ C_norm := by
  obtain ⟨C_mu, hCmu_pos, hmu_sum⟩ := sum_muTermUnsmooth_approx E B hcp primes hK
  obtain ⟨C_m1, hCm1_pos, hm1⟩ := primes.mertens_first
  -- Threshold P₀ large enough that |expFactorSingle - 1| ≤ 1/2 for all p ≥ P₀
  let C_err : ℝ := 1000 * Real.exp (6 * (K + 1))
  let C_mu_pt : ℝ := 32 * (K + 1) ^ 2
  let P₀ : ℕ := max 40 (⌈4 * (C_err + C_mu_pt)⌉₊)
  have hP0_40 : 40 ≤ P₀ := le_max_left _ _
  let S_p32 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hS32_nn : 0 ≤ S_p32 := tsum_nonneg fun n => by positivity
  let C_tail : ℝ := (C_err + 2 * (C_err + C_mu_pt) ^ 2) * S_p32
  let C_small : ℝ := (P₀ : ℝ) * (5 * (K + 1) + C_mu_pt)
  let C_sm : ℝ := 32 * (K + 1) ^ 2 * C_m1
  refine ⟨C_mu + C_tail + C_small + C_sm + 1, by positivity, ?_⟩
  intro x_n x_j u lam hxn hxn_le hu0 huK hlam0 hlam1 r
  let S := Nat.primesLE ⌊x_n⌋₊ \ B
  have hS_pr : ∀ p ∈ S, p.Prime ∧ p ∉ B := fun p hp =>
    ⟨(Nat.mem_primesBelow.mp (Finset.mem_sdiff.mp hp).1).2, (Finset.mem_sdiff.mp hp).2⟩
  have hS3 : ∀ p ∈ S, 3 ≤ p ∧ |E.ap p| ≤ 2 := by
    intro p hp; obtain ⟨hpr, hpB⟩ := hS_pr p hp
    have hne2 : p ≠ 2 := fun h => hpB (h ▸ h2B)
    have := hpr.two_le
    exact ⟨by omega, hhasse p hpr hpB⟩
  have hlog_prod :
      Real.log (∏ p ∈ S, expFactorSingle E lam x_j u r p) =
        ∑ p ∈ S, Real.log (expFactorSingle E lam x_j u r p) := by
    rw [Real.log_prod]
    intro p hp
    exact (expFactorSingle_pos E lam x_j u r (hS3 p hp).1 (hS3 p hp).2).ne'
  rw [hlog_prod]
  -- Pointwise |muTermSmooth| ≤ C_mu_pt / p
  have hmu_pt : ∀ p ∈ S, |muTermSmooth E lam x_j u r p| ≤ C_mu_pt / (p : ℝ) := by
    intro p hp
    obtain ⟨hpr, hpB⟩ := hS_pr p hp
    obtain ⟨hp3, hap⟩ := hS3 p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hr0 : (0 : ℝ) ≤ (r.1 : ℝ) := by fin_cases r <;> norm_num
    have hr1 : (r.1 : ℝ) ≤ 1 := by fin_cases r <;> norm_num
    have hα : |u - (r.1 : ℝ)| ≤ K + 1 := by rw [abs_le]; constructor <;> linarith
    have hap2 : (E.ap p) ^ 2 ≤ 4 := by
      have := sq_le_sq.mpr (show |E.ap p| ≤ |(2 : ℝ)| by simpa using hap); linarith
    have hap2_sub : |(E.ap p) ^ 2 - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith [sq_nonneg (E.ap p)]
    have hw1_nn := wSmooth_nonneg x_j p
    have hw1_le := wSmooth_le_one (x := x_j) (by linarith) hpr.one_le
    have hw2_nn := wSmooth_nonneg x_j (p ^ 2)
    have hw2_le := wSmooth_le_one (x := x_j) (by linarith) (Nat.one_le_pow 2 p hpr.pos)
    have hcp1 : (1 : ℝ) ≤ (E.cp p : ℝ) := by
      rcases hcp p hpr hpB with h | h | h <;> rw [h] <;> norm_num
    have hcp_abs : |(E.cp p : ℝ) ^ (-(u * lam)) - 1| ≤ 1 := by
      have h1 : 0 ≤ (E.cp p : ℝ) ^ (-(u * lam)) := Real.rpow_nonneg (by linarith) _
      have h2 : (E.cp p : ℝ) ^ (-(u * lam)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hcp1 (by nlinarith)
      rw [abs_le]; constructor <;> linarith
    unfold muTermSmooth
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (p : ℝ)), one_div_mul_eq_div]
    apply div_le_div_of_nonneg_right _ hp_pos.le
    have h1 : |(r.1 : ℝ) * (u - (r.1 : ℝ)) * (E.ap p) ^ 2 * wSmooth x_j p| ≤ 4 * (K + 1) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr0,
        abs_of_nonneg (a := (E.ap p) ^ 2) (sq_nonneg _), abs_of_nonneg hw1_nn]
      calc (r.1 : ℝ) * |u - (r.1 : ℝ)| * (E.ap p) ^ 2 * wSmooth x_j p
          ≤ 1 * (K + 1) * 4 * 1 := by
            apply mul_le_mul _ hw1_le hw1_nn (by positivity)
            apply mul_le_mul _ hap2 (sq_nonneg _) (by positivity)
            exact mul_le_mul hr1 hα (abs_nonneg _) (by norm_num)
        _ = 4 * (K + 1) := by ring
    have h2 : |((u - (r.1 : ℝ)) / 2) * ((E.ap p) ^ 2 - 2) * wSmooth x_j (p ^ 2)| ≤ K + 1 := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hw2_nn]
      calc |u - (r.1 : ℝ)| / 2 * |(E.ap p) ^ 2 - 2| * wSmooth x_j (p ^ 2)
          ≤ (K + 1) / 2 * 2 * 1 := by
            apply mul_le_mul _ hw2_le hw2_nn (by positivity)
            exact mul_le_mul (div_le_div_of_nonneg_right hα (by norm_num)) hap2_sub (abs_nonneg _) (by positivity)
        _ = K + 1 := by ring
    have h3 : |((u - (r.1 : ℝ)) ^ 2 / 2) * (E.ap p) ^ 2 * (wSmooth x_j p) ^ 2| ≤ 2 * (K + 1) ^ 2 := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow,
        abs_of_nonneg (a := (E.ap p) ^ 2) (sq_nonneg _),
        abs_of_nonneg (a := (wSmooth x_j p) ^ 2) (sq_nonneg _)]
      calc |u - (r.1 : ℝ)| ^ 2 / 2 * (E.ap p) ^ 2 * (wSmooth x_j p) ^ 2
          ≤ (K + 1) ^ 2 / 2 * 4 * 1 := by
            apply mul_le_mul _ (by nlinarith) (sq_nonneg _) (by positivity)
            exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hα 2) (by norm_num))
              hap2 (sq_nonneg _) (by positivity)
        _ = 2 * (K + 1) ^ 2 := by ring
    have t1 := abs_add_le
      ((r.1 : ℝ) * (u - (r.1 : ℝ)) * (E.ap p) ^ 2 * wSmooth x_j p +
       ((u - (r.1 : ℝ)) / 2) * ((E.ap p) ^ 2 - 2) * wSmooth x_j (p ^ 2) +
       ((u - (r.1 : ℝ)) ^ 2 / 2) * (E.ap p) ^ 2 * (wSmooth x_j p) ^ 2)
      ((E.cp p : ℝ) ^ (-(u * lam)) - 1)
    have t2 := abs_add_le
      ((r.1 : ℝ) * (u - (r.1 : ℝ)) * (E.ap p) ^ 2 * wSmooth x_j p +
       ((u - (r.1 : ℝ)) / 2) * ((E.ap p) ^ 2 - 2) * wSmooth x_j (p ^ 2))
      (((u - (r.1 : ℝ)) ^ 2 / 2) * (E.ap p) ^ 2 * (wSmooth x_j p) ^ 2)
    have t3 := abs_add_le
      ((r.1 : ℝ) * (u - (r.1 : ℝ)) * (E.ap p) ^ 2 * wSmooth x_j p)
      (((u - (r.1 : ℝ)) / 2) * ((E.ap p) ^ 2 - 2) * wSmooth x_j (p ^ 2))
    dsimp only [C_mu_pt]; nlinarith
  -- Bound ∑_{p ∈ S} |log(expFactorSingle) - muTermSmooth| ≤ C_small + C_tail
  have hlog_vs_sm :
      |∑ p ∈ S, (Real.log (expFactorSingle E lam x_j u r p) - muTermSmooth E lam x_j u r p)| ≤
        C_small + C_tail := by
    have hpt : ∀ p ∈ S,
        |Real.log (expFactorSingle E lam x_j u r p) - muTermSmooth E lam x_j u r p| ≤
          (if p < P₀ then 5 * (K + 1) + C_mu_pt else 0) +
          (C_err + 2 * (C_err + C_mu_pt) ^ 2) * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      intro p hp
      obtain ⟨hpr, hpB⟩ := hS_pr p hp
      obtain ⟨hp3, hap⟩ := hS3 p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hsqp_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
      by_cases hlt : p < P₀
      · rw [if_pos hlt]
        obtain ⟨hlo, hhi⟩ := expFactorSingle_bounds_small E r (x_j := x_j) (by linarith) hK hu0 huK hlam0 hlam1
          hp3 hap (hcp p hpr hpB)
        have hlog_abs : |Real.log (expFactorSingle E lam x_j u r p)| ≤ 5 * (K + 1) := by
          rw [abs_le]
          constructor
          · have := Real.log_le_log (Real.exp_pos _) hlo; simpa using this
          · have := Real.log_le_log (expFactorSingle_pos E lam x_j u r hp3 hap) hhi; simpa using this
        have hmu_le : |muTermSmooth E lam x_j u r p| ≤ C_mu_pt := by
          have := hmu_pt p hp
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
          exact le_trans this (div_le_self (by positivity) hp1)
        have htri := abs_sub (Real.log (expFactorSingle E lam x_j u r p)) (muTermSmooth E lam x_j u r p)
        have hnn : 0 ≤ (C_err + 2 * (C_err + C_mu_pt) ^ 2) * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by positivity
        linarith
      · push Not at hlt
        rw [if_neg (by omega), zero_add]
        have hp40 : 40 ≤ p := le_trans hP0_40 hlt
        have hp_big : 4 * (C_err + C_mu_pt) ≤ (p : ℝ) := by
          have h1 : ⌈4 * (C_err + C_mu_pt)⌉₊ ≤ P₀ := le_max_right _ _
          exact le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans h1 hlt)
        let y : ℝ := expFactorSingle E lam x_j u r p - 1
        have hy_diff : |y - muTermSmooth E lam x_j u r p| ≤ C_err / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          have h1 := expFactorSingle_approx E r (x_j := x_j) (by linarith) hK hu0 huK hlam0 hlam1 hp40 hap (hcp p hpr hpB)
          simpa [y, C_err, sub_add_eq_sub_sub] using h1
        have hy_abs : |y| ≤ (C_err + C_mu_pt) / (p : ℝ) := by
          have hsqp_ge1 : 1 ≤ Real.sqrt (p : ℝ) := by
            simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.one_le)
          have h1 : C_err / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ C_err / (p : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hp_pos (by nlinarith)
          have htri := abs_sub_abs_le_abs_sub y (muTermSmooth E lam x_j u r p)
          have h2 := hmu_pt p hp
          have hadd : C_err / (p : ℝ) + C_mu_pt / (p : ℝ) = (C_err + C_mu_pt) / (p : ℝ) := by ring
          linarith
        have hy_half : |y| ≤ 1 / 2 := by
          calc |y| ≤ (C_err + C_mu_pt) / (p : ℝ) := hy_abs
            _ ≤ (C_err + C_mu_pt) / (4 * (C_err + C_mu_pt)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hp_big
            _ = 1 / 4 := by
                have hpos : C_err + C_mu_pt ≠ 0 := by positivity
                field_simp [hpos]
            _ ≤ 1 / 2 := by norm_num
        have hlog_y := abs_log_one_add_sub_le hy_half
        have h1py : 1 + y = expFactorSingle E lam x_j u r p := by dsimp only [y]; ring
        rw [h1py] at hlog_y
        have hp32_eq : (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) * Real.sqrt (p : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          conv_rhs => arg 1; rw [← Real.rpow_one (p : ℝ)]
          rw [← Real.rpow_add hp_pos]; norm_num
        have h2y2 : 2 * y ^ 2 ≤ 2 * (C_err + C_mu_pt) ^ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
          have hy2 : y ^ 2 ≤ (C_err + C_mu_pt) ^ 2 / (p : ℝ) ^ 2 := by
            rw [← sq_abs y, ← div_pow]
            exact pow_le_pow_left₀ (abs_nonneg y) hy_abs 2
          have hinv : 1 / (p : ℝ) ^ 2 ≤ 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
            apply one_div_le_one_div_of_le (mul_pos hp_pos hsqp_pos)
            rw [sq]; exact mul_le_mul_of_nonneg_left (by
              have h1 := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hpr.one_le)
              rw [Real.sqrt_one] at h1
              have hsq := Real.mul_self_sqrt hp_pos.le
              nlinarith [Real.sqrt_nonneg (p : ℝ)]) hp_pos.le
          calc 2 * y ^ 2 ≤ 2 * ((C_err + C_mu_pt) ^ 2 / (p : ℝ) ^ 2) := by linarith
            _ = 2 * (C_err + C_mu_pt) ^ 2 * (1 / (p : ℝ) ^ 2) := by ring
            _ ≤ 2 * (C_err + C_mu_pt) ^ 2 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
            _ = 2 * (C_err + C_mu_pt) ^ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
        have htri : |Real.log (expFactorSingle E lam x_j u r p) - muTermSmooth E lam x_j u r p| ≤
            |Real.log (expFactorSingle E lam x_j u r p) - y| + |y - muTermSmooth E lam x_j u r p| := by
          have : Real.log (expFactorSingle E lam x_j u r p) - muTermSmooth E lam x_j u r p =
              (Real.log (expFactorSingle E lam x_j u r p) - y) + (y - muTermSmooth E lam x_j u r p) := by ring
          rw [this]; exact abs_add_le _ _
        rw [hp32_eq, ← div_eq_mul_inv]
        have hcomb : 2 * (C_err + C_mu_pt) ^ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) +
            C_err / ((p : ℝ) * Real.sqrt (p : ℝ)) =
            (C_err + 2 * (C_err + C_mu_pt) ^ 2) / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
        linarith
    calc |∑ p ∈ S, (Real.log (expFactorSingle E lam x_j u r p) - muTermSmooth E lam x_j u r p)|
        ≤ ∑ p ∈ S, |Real.log (expFactorSingle E lam x_j u r p) - muTermSmooth E lam x_j u r p| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ S, ((if p < P₀ then 5 * (K + 1) + C_mu_pt else 0) +
            (C_err + 2 * (C_err + C_mu_pt) ^ 2) * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
          Finset.sum_le_sum hpt
      _ = (∑ p ∈ S, if p < P₀ then 5 * (K + 1) + C_mu_pt else 0) +
          (C_err + 2 * (C_err + C_mu_pt) ^ 2) * ∑ p ∈ S, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ C_small + C_tail := by
          have h1 : ∑ p ∈ S, (if p < P₀ then 5 * (K + 1) + C_mu_pt else 0) ≤ C_small := by
            rw [← Finset.sum_filter]
            have hsub : S.filter (· < P₀) ⊆ Finset.range P₀ := fun p hp =>
              Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
            calc ∑ _p ∈ S.filter (· < P₀), (5 * (K + 1) + C_mu_pt)
                = ((S.filter (· < P₀)).card : ℝ) * (5 * (K + 1) + C_mu_pt) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (P₀ : ℝ) * (5 * (K + 1) + C_mu_pt) := by
                  have hc : (S.filter (· < P₀)).card ≤ P₀ := by simpa using Finset.card_le_card hsub
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
          have h2 : ∑ p ∈ S, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ S_p32 :=
            inv_rpow_three_halves_summable.sum_le_tsum S (fun n _ => by positivity)
          have h2' : (C_err + 2 * (C_err + C_mu_pt) ^ 2) * ∑ p ∈ S, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ C_tail :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith
  -- Bound ∑_{p ∈ S} |muTermSmooth - muTermUnsmooth| ≤ C_sm via mertens_first
  have hsm_vs_unsm :
      |∑ p ∈ S, (muTermSmooth E lam x_j u r p - muTermUnsmooth E lam u r p)| ≤ C_sm := by
    have hlogxj_pos : 0 < Real.log x_j := Real.log_pos (by linarith)
    have hlogxn_le : Real.log x_n ≤ Real.log x_j := Real.log_le_log (by linarith) hxn_le
    calc |∑ p ∈ S, (muTermSmooth E lam x_j u r p - muTermUnsmooth E lam u r p)|
        ≤ ∑ p ∈ S, |muTermSmooth E lam x_j u r p - muTermUnsmooth E lam u r p| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ S, 32 * (K + 1) ^ 2 * Real.log (p : ℝ) / ((p : ℝ) * Real.log x_j) :=
          Finset.sum_le_sum fun p hp =>
            abs_muTermSmooth_sub_unsmooth_le E r (by linarith) hK hu0 huK (hS3 p hp).1 (hS3 p hp).2
      _ = (32 * (K + 1) ^ 2 / Real.log x_j) * ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ (32 * (K + 1) ^ 2 / Real.log x_j) * (C_m1 * Real.log x_n) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)
              ≤ ∑ p ∈ Nat.primesLE ⌊x_n⌋₊, Real.log (p : ℝ) / (p : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p hp _ => by
                  have hpr := (Nat.mem_primesBelow.mp hp).2
                  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) (Nat.cast_nonneg p)
            _ ≤ C_m1 * Real.log x_n := hm1 x_n (by linarith)
      _ ≤ C_sm := by
          dsimp only [C_sm]
          have hdiv_le : Real.log x_n / Real.log x_j ≤ 1 := (div_le_one hlogxj_pos).mpr hlogxn_le
          calc (32 * (K + 1) ^ 2 / Real.log x_j) * (C_m1 * Real.log x_n)
              = 32 * (K + 1) ^ 2 * C_m1 * (Real.log x_n / Real.log x_j) := by ring
            _ ≤ 32 * (K + 1) ^ 2 * C_m1 * 1 := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
            _ = 32 * (K + 1) ^ 2 * C_m1 := mul_one _
  -- Combine all 3 pieces!
  have hmu_bd := hmu_sum x_n u lam hxn hu0 huK hlam0 hlam1 r
  have hdecomp :
      (∑ p ∈ S, Real.log (expFactorSingle E lam x_j u r p)) - Real.log (Real.log x_n) * Psi E lam u =
        (∑ p ∈ S, (Real.log (expFactorSingle E lam x_j u r p) - muTermSmooth E lam x_j u r p)) +
        (∑ p ∈ S, (muTermSmooth E lam x_j u r p - muTermUnsmooth E lam u r p)) +
        ((∑ p ∈ S, muTermUnsmooth E lam u r p) - Real.log (Real.log x_n) * Psi E lam u) := by
    simp only [Finset.sum_sub_distrib]; ring
  rw [hdecomp]
  have t1 := abs_add_le
    ((∑ p ∈ S, (Real.log (expFactorSingle E lam x_j u r p) - muTermSmooth E lam x_j u r p)) +
     (∑ p ∈ S, (muTermSmooth E lam x_j u r p - muTermUnsmooth E lam u r p)))
    ((∑ p ∈ S, muTermUnsmooth E lam u r p) - Real.log (Real.log x_n) * Psi E lam u)
  have t2 := abs_add_le
    (∑ p ∈ S, (Real.log (expFactorSingle E lam x_j u r p) - muTermSmooth E lam x_j u r p))
    (∑ p ∈ S, (muTermSmooth E lam x_j u r p - muTermUnsmooth E lam u r p))
  linarith

end ShaTwistTails.Proofs