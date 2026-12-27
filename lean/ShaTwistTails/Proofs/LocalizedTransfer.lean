-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Modified from the version 1 formalization. Earlier material retains its Apache-2.0 grant.
module

public import ShaTwistTails.Defs
public import ShaTwistTails.Proofs.BandlimitedBump
public import ShaTwistTails.Proofs.BlockPolys
public import ShaTwistTails.Proofs.Blocks
public import ShaTwistTails.Proofs.CharPolyAlg
public import ShaTwistTails.Proofs.CharPolyOps
public import ShaTwistTails.Proofs.LocalizedCore
public import ShaTwistTails.Proofs.Prop21
public import ShaTwistTails.Proofs.TaylorBlock

/-!
# Proof of Lemma 5.1 (`lem:local`, Localized transfer)

Proves both parts of Lemma 5.1 (`lem_5_1_localized_transfer_proof`):
1. `δ`-uniform unit-interval localized transfer `\eqref{eq:unit}`:
   `sup_y ∫_{|S^{[n]}-y| ≤ 1} W^{[n]} Y dν_r ≤ C_unit / √H` for any permitted trailing
   character polynomial `Y` after block `n`;
2. Lower window bound `\eqref{eq:lowerwindow}`:
   for fixed `C₁ > 0` and sufficiently small `δ ≤ δ₁(C₁)`, there exist `W ≥ 1`, `c_low > 0`
   such that for `|y - H_j Ψ_λ'(u)| ≤ C₁ √H`,
   `∫_{G_j ∩ {|S_j - y| ≤ W}} exp(u S_j - r P_j) dν_r ≥ c_low exp(H_j Ψ_λ(u)) / √H`,
   where S and P denote the full prefix sums through j.
-/

@[expose] public section

open scoped BigOperators Classical

namespace ShaTwistTails.Proofs

/-! ## 1. `progAvg` linearity/monotonicity for general `r : Fin 2` and `CharPoly` block products -/

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have h0a : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
      have hga : 0 ≤ g a := le_trans h0a (hle a (Finset.mem_insert_self a s))
      exact mul_le_mul (hle a (Finset.mem_insert_self a s))
        (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)) hga

private lemma prod_le_const_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ C) :
    ∏ i ∈ s, f i ≤ C ^ s.card := by
  calc ∏ i ∈ s, f i ≤ ∏ _i ∈ s, C := prod_le_prod_of_nonneg s h0 hle
    _ = C ^ s.card := by rw [Finset.prod_const]

private lemma exp_ge_800_mul {H : ℝ} (hH : 240 ≤ H) : 800 * H ≤ Real.exp H := by
  have h2 := Real.pow_div_factorial_le_exp H (by linarith) 3
  have h3f : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3f] at h2
  have hH2 : 4800 ≤ H ^ 2 := by
    have : (70 : ℝ) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2; linarith
  have h3 : 800 * H ≤ H ^ 3 / 6 := by
    calc 800 * H = H * 4800 / 6 := by ring
      _ ≤ H * H ^ 2 / 6 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH2 (by linarith)) (by norm_num)
      _ = H ^ 3 / 6 := by ring
  linarith

private lemma exp_ge_30_mul {H : ℝ} (hH : 240 ≤ H) : 30 * H ≤ Real.exp H := by
  have h1 := exp_ge_800_mul hH; linarith

private lemma sq_add_two_le_cube {H : ℝ} (hH : 240 ≤ H) : H ^ 2 + 2 * H ≤ H ^ 3 := by
  have hH2 : H + 2 ≤ H ^ 2 := by
    have h1 : 2 * H ≤ H ^ 2 := by
      calc 2 * H = H * 2 := by ring
        _ ≤ H * H := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = H ^ 2 := by ring
    linarith
  calc H ^ 2 + 2 * H = H * (H + 2) := by ring
    _ ≤ H * H ^ 2 := mul_le_mul_of_nonneg_left hH2 (by linarith)
    _ = H ^ 3 := by ring

private lemma sqrt_le_self_of_ge_one {H : ℝ} (hH : 1 ≤ H) : Real.sqrt H ≤ H := by
  have hsq1 : 1 ≤ Real.sqrt H := by simpa using Real.sqrt_le_sqrt hH
  calc Real.sqrt H = Real.sqrt H * 1 := (mul_one _).symm
    _ ≤ Real.sqrt H * Real.sqrt H := mul_le_mul_of_nonneg_left hsq1 (Real.sqrt_nonneg _)
    _ = H := Real.mul_self_sqrt (by linarith)

lemma progAvg_add (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) (M X : ℝ) (Lval : ℤ → ℝ) (r : Fin 2)
    (f g : ℤ → ℝ) :
    progAvg N₀ κ a Φ M X Lval r (fun d => f d + g d) =
      progAvg N₀ κ a Φ M X Lval r f + progAvg N₀ κ a Φ M X Lval r g := by
  unfold progAvg
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl; intro d _; ring

lemma progAvg_sub (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) (M X : ℝ) (Lval : ℤ → ℝ) (r : Fin 2)
    (f g : ℤ → ℝ) :
    progAvg N₀ κ a Φ M X Lval r (fun d => f d - g d) =
      progAvg N₀ κ a Φ M X Lval r f - progAvg N₀ κ a Φ M X Lval r g := by
  unfold progAvg
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; apply Finset.sum_congr rfl; intro d _; ring

lemma progAvg_const_mul (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) (M X : ℝ) (Lval : ℤ → ℝ) (r : Fin 2)
    (c : ℝ) (f : ℤ → ℝ) :
    progAvg N₀ κ a Φ M X Lval r (fun d => c * f d) =
      c * progAvg N₀ κ a Φ M X Lval r f := by
  unfold progAvg
  rw [← mul_assoc, mul_comm c M⁻¹, mul_assoc]
  congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring

lemma progAvg_sum {ι : Type*} (s : Finset ι) (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) (M X : ℝ)
    (Lval : ℤ → ℝ) (r : Fin 2) (f : ι → ℤ → ℝ) :
    progAvg N₀ κ a Φ M X Lval r (fun d => ∑ i ∈ s, f i d) =
      ∑ i ∈ s, progAvg N₀ κ a Φ M X Lval r (f i) := by
  unfold progAvg
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma progAvg_mono (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) {M X : ℝ} (hM : 0 < M)
    (Lval : ℤ → ℝ) (r : Fin 2)
    (hL_nn : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 → 0 ≤ Lval d)
    {f g : ℤ → ℝ}
    (hfg : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 → f d ≤ g d) :
    progAvg N₀ κ a Φ M X Lval r f ≤ progAvg N₀ κ a Φ M X Lval r g := by
  unfold progAvg
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hM.le)
  apply Finset.sum_le_sum; intro d hd
  by_cases hΦ : Φ.Φ ((κ : ℝ) * (d : ℝ) / X) = 0
  · simp [hΦ]
  · have hΦ_nn : 0 ≤ Φ.Φ ((κ : ℝ) * (d : ℝ) / X) := Φ.nonneg _
    have hw_nn : 0 ≤ (if r = 0 then (1 : ℝ) else Lval d) := by
      split_ifs
      · norm_num
      · exact hL_nn d hd hΦ
    exact mul_le_mul_of_nonneg_left (hfg d hd hΦ) (mul_nonneg hΦ_nn hw_nn)

lemma progAvg_abs_le (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) {M X : ℝ} (hM : 0 < M)
    (Lval : ℤ → ℝ) (r : Fin 2)
    (hL_nn : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 → 0 ≤ Lval d)
    (f : ℤ → ℝ) :
    |progAvg N₀ κ a Φ M X Lval r f| ≤ progAvg N₀ κ a Φ M X Lval r (fun d => |f d|) := by
  rw [abs_le]
  constructor
  · have h := progAvg_mono N₀ κ a Φ hM Lval r hL_nn (f := fun d => -|f d|) (g := f)
      (fun d _ _ => neg_abs_le (f d))
    have hneg : progAvg N₀ κ a Φ M X Lval r (fun d => -|f d|) =
        -progAvg N₀ κ a Φ M X Lval r (fun d => |f d|) := by
      have := progAvg_const_mul N₀ κ a Φ M X Lval r (-1) (fun d => |f d|)
      simpa using this
    linarith
  · exact progAvg_mono N₀ κ a Φ hM Lval r hL_nn (fun d _ _ => le_abs_self (f d))

/-- Finite product of `CharPoly B`s over `h ∈ Finset.Icc a b`. -/
noncomputable def charPolyIccProd {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime)
    (a b : ℕ) (f : ℕ → CharPoly B) : CharPoly B :=
  match b with
  | 0 => if a = 0 then f 0 else charPolyOne hB
  | k + 1 =>
      if a ≤ k + 1 then charPolyMul hB (charPolyIccProd hB a k f) (f (k + 1)) else charPolyOne hB

lemma charPolyIccProd_eval {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (a b : ℕ)
    (f : ℕ → CharPoly B) (χ : ℕ → ℤ) :
    (charPolyIccProd hB a b f).eval χ = ∏ h ∈ Finset.Icc a b, (f h).eval χ := by
  induction b with
  | zero =>
      by_cases ha : a = 0
      · subst ha; simp [charPolyIccProd]
      · simp [charPolyIccProd, ha, charPolyOne_eval, Finset.Icc_eq_empty (by omega : ¬ a ≤ 0)]
  | succ k ih =>
      by_cases ha : a ≤ k + 1
      · simp only [charPolyIccProd, ha, ↓reduceIte, charPolyMul_eval, ih]
        have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), mul_comm]
      · simp [charPolyIccProd, ha, charPolyOne_eval, Finset.Icc_eq_empty ha]

lemma charPolyIccProd_length {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (a b : ℕ)
    (f : ℕ → CharPoly B) (L : ℕ → ℝ) (hL : ∀ h ∈ Finset.Icc a b, ((f h).length : ℝ) ≤ L h) :
    ((charPolyIccProd hB a b f).length : ℝ) ≤ ∏ h ∈ Finset.Icc a b, L h := by
  induction b with
  | zero =>
      by_cases ha : a = 0
      · subst ha; simp only [charPolyIccProd, ↓reduceIte, Finset.Icc_self, Finset.prod_singleton]
        exact hL 0 (by simp)
      · simp [charPolyIccProd, ha, charPolyOne_length, Finset.Icc_eq_empty (by omega : ¬ a ≤ 0)]
  | succ k ih =>
      by_cases ha : a ≤ k + 1
      · simp only [charPolyIccProd, ha, ↓reduceIte]
        have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), mul_comm]
        have hsub : ∀ h ∈ Finset.Icc a k, h ∈ Finset.Icc a (k + 1) := fun h hh =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩
        have hprev := ih fun h hh => hL h (hsub h hh)
        have hcur := hL (k + 1) (Finset.mem_Icc.mpr ⟨ha, le_rfl⟩)
        calc _ ≤ ((charPolyIccProd hB a k f).length : ℝ) * ((f (k + 1)).length : ℝ) := by
              exact_mod_cast charPolyMul_length hB _ _
          _ ≤ (∏ h ∈ Finset.Icc a k, L h) * L (k + 1) :=
              mul_le_mul hprev hcur (Nat.cast_nonneg _)
                (Finset.prod_nonneg fun h hh => le_trans (Nat.cast_nonneg _) (hL h (hsub h hh)))
      · simp [charPolyIccProd, ha, charPolyOne_length, Finset.Icc_eq_empty ha]

lemma charPolyIccProd_coeffNorm {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (a b : ℕ)
    (f : ℕ → CharPoly B) (L : ℕ → ℝ) (hL : ∀ h ∈ Finset.Icc a b, (f h).coeffNorm ≤ L h) :
    (charPolyIccProd hB a b f).coeffNorm ≤ ∏ h ∈ Finset.Icc a b, L h := by
  induction b with
  | zero =>
      by_cases ha : a = 0
      · subst ha; simp only [charPolyIccProd, ↓reduceIte, Finset.Icc_self, Finset.prod_singleton]
        exact hL 0 (by simp)
      · simp [charPolyIccProd, ha, charPolyOne_coeffNorm, Finset.Icc_eq_empty (by omega : ¬ a ≤ 0)]
  | succ k ih =>
      by_cases ha : a ≤ k + 1
      · simp only [charPolyIccProd, ha, ↓reduceIte]
        have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), mul_comm]
        have hsub : ∀ h ∈ Finset.Icc a k, h ∈ Finset.Icc a (k + 1) := fun h hh =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩
        have hprev := ih fun h hh => hL h (hsub h hh)
        have hcur := hL (k + 1) (Finset.mem_Icc.mpr ⟨ha, le_rfl⟩)
        have hnn : ∀ h ∈ Finset.Icc a k, 0 ≤ L h := fun h hh =>
          le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hL h (hsub h hh))
        calc _ ≤ (charPolyIccProd hB a k f).coeffNorm * (f (k + 1)).coeffNorm := charPolyMul_coeffNorm hB _ _
          _ ≤ (∏ h ∈ Finset.Icc a k, L h) * L (k + 1) :=
              mul_le_mul hprev hcur (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.prod_nonneg hnn)
      · simp [charPolyIccProd, ha, charPolyOne_coeffNorm, Finset.Icc_eq_empty ha]

lemma charPolyIccProd_supportedIn {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (a b : ℕ)
    (f : ℕ → CharPoly B) (S : ℕ → Finset ℕ) (hS : ∀ h ∈ Finset.Icc a b, (f h).supportedIn (S h)) :
    (charPolyIccProd hB a b f).supportedIn ((Finset.Icc a b).biUnion S) := by
  induction b with
  | zero =>
      by_cases ha : a = 0
      · subst ha; simp only [charPolyIccProd, ↓reduceIte, Finset.Icc_self, Finset.singleton_biUnion]
        exact hS 0 (by simp)
      · simp only [charPolyIccProd, ha, ↓reduceIte]; exact charPolyOne_supportedIn hB _
  | succ k ih =>
      by_cases ha : a ≤ k + 1
      · simp only [charPolyIccProd, ha, ↓reduceIte]
        have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.biUnion_insert, Finset.union_comm]
        have hsub : ∀ h ∈ Finset.Icc a k, h ∈ Finset.Icc a (k + 1) := fun h hh =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩
        exact charPolyMul_supportedIn hB (ih fun h hh => hS h (hsub h hh))
          (hS (k + 1) (Finset.mem_Icc.mpr ⟨ha, le_rfl⟩))
      · simp only [charPolyIccProd, ha, ↓reduceIte]; exact charPolyOne_supportedIn hB _

lemma charPolyIccProd_indepMean (E : ShortEllipticCurve) (r : Fin 2)
    {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    {X : ℝ} (hX : 16 ≤ X) (hH : 240 ≤ logLog X)
    (a b : ℕ) (ha1 : 1 ≤ a) (f : ℕ → CharPoly B)
    (hsupp : ∀ h ∈ Finset.Icc a b, (f h).supportedIn (primeBlock B X h)) :
    (charPolyIccProd hB a b f).indepMean E r = ∏ h ∈ Finset.Icc a b, (f h).indepMean E r := by
  induction b with
  | zero =>
      have hne : a ≠ 0 := by omega
      simp only [charPolyIccProd, hne, ↓reduceIte, Finset.Icc_eq_empty (by omega : ¬ a ≤ 0), Finset.prod_empty]
      simp [CharPoly.indepMean, charPolyOne, indepMonomialExp]
  | succ k ih =>
      by_cases ha : a ≤ k + 1
      · simp only [charPolyIccProd, ha, ↓reduceIte]
        have hIcc : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), mul_comm]
        have hsub : ∀ h ∈ Finset.Icc a k, h ∈ Finset.Icc a (k + 1) := fun h hh =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩
        have hdisj : Disjoint ((Finset.Icc a k).biUnion (primeBlock B X)) (primeBlock B X (k + 1)) := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          obtain ⟨h, hh, hph⟩ := Finset.mem_biUnion.mp hp1
          have hh1 : 1 ≤ h := le_trans ha1 (Finset.mem_Icc.mp hh).1
          have hne : h ≠ k + 1 := by have := (Finset.mem_Icc.mp hh).2; omega
          exact Finset.disjoint_left.mp (primeBlock_disjoint B hX hh1 (by omega) hne) hph hp2
        have hS1 : ∀ p ∈ (Finset.Icc a k).biUnion (primeBlock B X), p.Prime ∧ p ∉ B := fun p hp => by
          obtain ⟨h, _, hph⟩ := Finset.mem_biUnion.mp hp; exact primeBlock_mem_props hph
        have hS2 : ∀ p ∈ primeBlock B X (k + 1), p.Prime ∧ p ∉ B := fun p hp => primeBlock_mem_props hp
        rw [charPolyMul_indepMean_of_disjoint E r hB h2B hhasse
              (charPolyIccProd_supportedIn hB a k f (primeBlock B X) fun h hh => hsupp h (hsub h hh))
              (hsupp (k + 1) (Finset.mem_Icc.mpr ⟨ha, le_rfl⟩)) hS1 hS2 hdisj,
            ih fun h hh => hsupp h (hsub h hh)]
      · simp only [charPolyIccProd, ha, ↓reduceIte, Finset.Icc_eq_empty ha, Finset.prod_empty]
        simp [CharPoly.indepMean, charPolyOne, indepMonomialExp]

/-! ## 2. Geometric sum bound `∑_{i ∈ Icc 2 n} C^{n - i} exp(-m_i) ≤ 2 exp(-δ^{-3/4})` -/

lemma sum_C_pow_exp_neg_blockM_le {C H δ : ℝ} (hC : 1 ≤ C) (hH : 1 ≤ H) (hδ0 : 0 < δ)
    (hδC : 2 * (Real.log C + 1) ≤ δ ^ (-(3 / 4 : ℝ))) {n : ℕ} (hnJ : n ≤ blockJ H δ) :
    ∑ i ∈ Finset.Icc 2 n, C ^ (n - i) * Real.exp (-(blockM H i : ℝ)) ≤
      2 * Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) := by
  have hterm : ∀ i ∈ Finset.Icc 2 n,
      C ^ (n - i) * Real.exp (-(blockM H i : ℝ)) ≤
        Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) * (Real.exp (-1)) ^ (n - i) := by
    intro i hi
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
    have hthn : blockTheta H n ≤ δ :=
      le_trans (blockTheta_mono (by linarith) hnJ) (blockTheta_blockJ_le (by linarith) hδ0 (by omega))
    have hth_eq : blockTheta H i = blockTheta H n / (2 : ℝ) ^ (n - i) := by
      unfold blockTheta
      have hsub : n - 1 = (i - 1) + (n - i) := by omega
      rw [hsub, pow_add]
      have h2ne : (2 : ℝ) ^ (n - i) ≠ 0 := by positivity
      field_simp [h2ne]
    have hth_le : blockTheta H i ≤ δ / (2 : ℝ) ^ (n - i) := by
      rw [hth_eq]; exact div_le_div_of_nonneg_right hthn (by positivity)
    have hrpow : (δ / (2 : ℝ) ^ (n - i)) ^ (-(3 / 4 : ℝ)) ≤ (blockM H i : ℝ) :=
      le_trans (Real.rpow_le_rpow_of_nonpos (blockTheta_pos (by linarith) i) hth_le (by norm_num))
        (blockM_ge_theta_rpow (by linarith) i)
    have hsplit : (δ / (2 : ℝ) ^ (n - i)) ^ (-(3 / 4 : ℝ)) =
        δ ^ (-(3 / 4 : ℝ)) * ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (n - i) := by
      rw [Real.div_rpow hδ0.le (by positivity), ← Real.rpow_natCast (2 : ℝ) (n - i),
        ← Real.rpow_mul (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) (n - i), ← Real.rpow_mul (by norm_num)]
      congr 2; ring
    have h2_34_ge : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by
      have h4 : ((3 / 2 : ℝ)) ^ 4 ≤ ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]; norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4
    have hbern : ∀ k : ℕ, 1 + (k : ℝ) / 2 ≤ ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ]; push_cast
          have := mul_le_mul ih h2_34_ge (by norm_num) (by positivity)
          linarith [Nat.cast_nonneg (α := ℝ) k]
    have hm_lin : δ ^ (-(3 / 4 : ℝ)) + ((n - i : ℕ) : ℝ) * (Real.log C + 1) ≤ (blockM H i : ℝ) := by
      have hb := hbern (n - i)
      have h1 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ δ ^ (-(3 / 4 : ℝ)))
      rw [hsplit] at hrpow
      have h2 : ((n - i : ℕ) : ℝ) * (Real.log C + 1) ≤ δ ^ (-(3 / 4 : ℝ)) * (((n - i : ℕ) : ℝ) / 2) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (n - i)]
      linarith
    have hC_pow : C ^ (n - i) = Real.exp (((n - i : ℕ) : ℝ) * Real.log C) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [hC_pow, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc ∑ i ∈ Finset.Icc 2 n, C ^ (n - i) * Real.exp (-(blockM H i : ℝ))
      ≤ ∑ i ∈ Finset.Icc 2 n, Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) * (Real.exp (-1)) ^ (n - i) :=
        Finset.sum_le_sum hterm
    _ = Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) * ∑ i ∈ Finset.Icc 2 n, (Real.exp (-1)) ^ (n - i) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have hinj : Set.InjOn (fun i : ℕ => n - i) (Finset.Icc 2 n : Set ℕ) := fun a ha b hb hab => by
          dsimp only at hab
          have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).2; omega
        have himg : (Finset.Icc 2 n).image (fun i => n - i) ⊆ Finset.range (n + 1) := by
          intro k hk; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hi).2; omega)
        rw [← Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
        calc _ ≤ ∑ k ∈ Finset.range (n + 1), (Real.exp (-1)) ^ k :=
              Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
          _ = ((Real.exp (-1)) ^ (n + 1) - 1) / (Real.exp (-1) - 1) :=
              geom_sum_eq (ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0))) (n + 1)
          _ = (1 - (Real.exp (-1)) ^ (n + 1)) / (1 - Real.exp (-1)) := by rw [← neg_div_neg_eq]; ring_nf
          _ ≤ 1 / (1 - Real.exp (-1)) :=
              div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-1)).le (n + 1)])
                (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)])
          _ ≤ 2 := by
              have he1 : Real.exp (-1) ≤ 1 / 2 := by
                rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
                linarith [Real.add_one_le_exp (1 : ℝ)]
              rw [div_le_iff₀ (by linarith)]; linarith
    _ = 2 * Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) := by ring

/-! ## 3. Core backwards-telescoping comparison between `progAvg` and `indepExp` -/

/-- Helper: every prime in `primeBlock B X h` satisfies `blockX X (h - 1) < p` (for `2 ≤ h`)
and `p ≤ blockX X h`. -/
lemma primeBlock_range_bounds {B : Finset ℕ} {X : ℝ} (hX : 16 ≤ X) (hH : 240 ≤ logLog X)
    {h p : ℕ} (hp : p ∈ primeBlock B X h) :
    (p : ℝ) ≤ blockX X h ∧ (2 ≤ h → blockX X (h - 1) < (p : ℝ)) := by
  unfold primeBlock at hp
  have h1 := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1
  have hle : p ≤ ⌊blockX X h⌋₊ := by
    have := (Nat.mem_primesBelow.mp h1.1).1; omega
  have hpr : p.Prime := (Nat.mem_primesBelow.mp h1.1).2
  have hnn_bx : 0 ≤ blockX X h := by
    unfold blockX; split_ifs
    · norm_num
    · exact Real.rpow_nonneg (by linarith) _
  refine ⟨le_trans (by exact_mod_cast hle) (Nat.floor_le hnn_bx), fun hh2 => ?_⟩
  have hnot := h1.2
  rw [Nat.primesLE, Nat.mem_primesBelow] at hnot
  have hgt : ⌊blockX X (h - 1)⌋₊ < p := by
    by_contra hle2; push Not at hle2
    exact hnot ⟨by omega, hpr⟩
  have hlt := Nat.lt_floor_add_one (blockX X (h - 1))
  have hge : ⌊blockX X (h - 1)⌋₊ + 1 ≤ p := hgt
  have hgeR : (⌊blockX X (h - 1)⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hge
  linarith

/-- Helper: `∑_{h ∈ Icc i n} f h + ∑_{h ∈ Ioc n J} f h = ∑_{h ∈ Ioc (i - 1) J} f h`
for `1 ≤ i ≤ n ≤ J`. -/
lemma sum_Icc_add_Ioc_eq {i n J : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hnJ : n ≤ J) (f : ℕ → ℝ) :
    (∑ h ∈ Finset.Icc i n, f h) + (∑ h ∈ Finset.Ioc n J, f h) = ∑ h ∈ Finset.Ioc (i - 1) J, f h := by
  have hdisj : Disjoint (Finset.Icc i n) (Finset.Ioc n J) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
  have hunion : Finset.Icc i n ∪ Finset.Ioc n J = Finset.Ioc (i - 1) J := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [← Finset.sum_union hdisj, hunion]

set_option maxHeartbeats 800000 in
/-- Core backwards-telescoping comparison between `progAvg` and `indepExp` for test `bumpF`:
compares `progAvg (W^{[n]} Y bumpF(S^{[n]} - y))` with `Y.indepMean * indepExp (W^{[n]} bumpF(S^{[n]} - y))`
given a uniform unit-interval bound `M_prev / √H` on levels `1 ≤ m < n`! -/
theorem progAvg_bumpF_sub_indep_le
    (E : ShortEllipticCurve) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (h2B : 2 ∈ B)
    (hhasse : ∀ p : ℕ, p.Prime → p ∉ B → |E.ap p| ≤ 2)
    (hcp : ∀ p : ℕ, p.Prime → p ∉ B → E.cp p = 1 ∨ E.cp p = 2 ∨ E.cp p = 4)
    (N₀ : ℕ) (κ a : ℤ) (Φ : SmoothWeight) (Lval : ℤ → ℝ)
    (hL_nonneg : ∀ X : ℝ, 2 ≤ X → ∀ d ∈ coprimeProgFinset N₀ κ a X,
      Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 → 0 ≤ Lval d)
    (rs : RS15ProgressionInput E B N₀ κ a Φ Lval)
    {C_tr C₂ CU X u lam δ M_prev : ℝ}
    (hCtr : 0 < C_tr) (hC2 : 1 ≤ C₂) (hCU : 0 < CU) (hMprev : 0 ≤ M_prev)
    (hX : 16 ≤ X) (hH : 240 ≤ logLog X) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (r : Fin 2)
    (htr : ∀ P : CharPoly B, (P.length : ℝ) ≤ X ^ (1 / 100 : ℝ) →
      let M_r := (if r = 0 then rs.c0 else rs.c1) * X
      |progAvg N₀ κ a Φ M_r X Lval r (fun d => P.eval (chiQuad d)) - P.indepMean E r| ≤
        C_tr * X ^ (-(1 / 11 : ℝ)) * P.coeffNorm)
    (hb0 : (1 / 1000 : ℝ) + 40 * ∑ i ∈ Finset.Icc 1 (blockJ (logLog X) δ),
      blockTheta (logLog X) i * (blockM (logLog X) i : ℝ) ≤ 1 / 100)
    (h2J : 2 * (2 : ℝ) ^ (blockJ (logLog X) δ) * X ^ (1 / 100 : ℝ) ≤ X ^ (1 / 50 : ℝ))
    {j n : ℕ} (hn : 1 ≤ n) (hnj : n ≤ j) (hjJ : j ≤ blockJ (logLog X) δ)
    -- Size and mean bounds on blocks 1..n
    (hmean : ∀ i ∈ Finset.Icc 1 n,
      let Wp := polyBlockWNorm E B hB X u lam r j i
      let Rp := polyBlockR E B hB X lam j i 3
      let Up := polyBlockU E B hB X lam j i 2 3
      (charPolyMul hB Wp Rp).indepMean E r ≤ Real.exp (-(blockM (logLog X) i : ℝ)) ∧
      (1 < i → (charPolyMul hB Wp Up).indepMean E r ≤ C₂))
    (hsz : ∀ i ∈ Finset.Icc 1 n,
      let lim : ℝ := X ^ (40 * (blockM (logLog X) i : ℝ) * blockTheta (logLog X) i)
      let Wp := polyBlockWNorm E B hB X u lam r j i
      let Rp := polyBlockR E B hB X lam j i 3
      let Up := polyBlockU E B hB X lam j i 2 3
      let em : ℝ := Real.exp (blockM (logLog X) i : ℝ)
      (∀ τ : ℝ, |τ| ≤ 1 →
        ((charPolyMul hB Wp (polyBlockB_re E B hB X lam j i τ)).length : ℝ) ≤ lim ∧
        (charPolyMul hB Wp (polyBlockB_re E B hB X lam j i τ)).coeffNorm ≤ lim ∧
        ((charPolyMul hB Wp (polyBlockB_im E B hB X lam j i τ)).length : ℝ) ≤ lim ∧
        (charPolyMul hB Wp (polyBlockB_im E B hB X lam j i τ)).coeffNorm ≤ lim) ∧
      (((charPolySmul em (charPolyMul hB Wp Rp)).length : ℝ) ≤ lim ∧
        (charPolySmul em (charPolyMul hB Wp Rp)).coeffNorm ≤ lim) ∧
      (((charPolyMul hB Wp Up).length : ℝ) ≤ lim ∧
        (charPolyMul hB Wp Up).coeffNorm ≤ lim))
    -- Independent unit-interval bound on levels 1..n-1
    (hunit_indep : ∀ m : ℕ, 1 ≤ m → m < n → ∀ y' : ℝ,
      let Sm := (Finset.Icc 1 m).biUnion (primeBlock B X)
      indepExp E r Sm (fun assign =>
        let χ := extAssign Sm assign
        if |prefixS E B X lam j m χ - y'| ≤ 1 then prefixWNorm E B X u lam r j m χ else 0) ≤
        CU / Real.sqrt (logLog X))
    -- Induction hypothesis on progAvg levels 1..n-1
    (hIH : ∀ m : ℕ, 1 ≤ m → m < n →
      let b_m : ℝ := (1 / 1000 : ℝ) +
        40 * ∑ i ∈ Finset.Ioc m (blockJ (logLog X) δ), blockTheta (logLog X) i * (blockM (logLog X) i : ℝ)
      ∀ Y' : CharPoly B, Y'.supportedAbove (blockX X m) → Y'.nonnegOnAssign →
        Y'.indepMean E r ≤ 1 → (Y'.length : ℝ) ≤ X ^ b_m → Y'.coeffNorm ≤ X ^ b_m →
        ∀ y' : ℝ,
          let M_r := (if r = 0 then rs.c0 else rs.c1) * X
          progAvg N₀ κ a Φ M_r X Lval r (fun d =>
            if |prefixS E B X lam j m (chiQuad d) - y'| ≤ 1 then
              prefixWNorm E B X u lam r j m (chiQuad d) * Y'.eval (chiQuad d)
            else 0) ≤ M_prev / Real.sqrt (logLog X))
    -- Target trailing polynomial Y after block n
    (Y : CharPoly B)
    (hY_supp : Y.supportedAbove (blockX X n))
    (hY_nn : Y.nonnegOnAssign)
    (hY_mean : Y.indepMean E r ≤ 1)
    (hY_len : (Y.length : ℝ) ≤ X ^ ((1 / 1000 : ℝ) +
      40 * ∑ i ∈ Finset.Ioc n (blockJ (logLog X) δ), blockTheta (logLog X) i * (blockM (logLog X) i : ℝ)))
    (hY_cn : Y.coeffNorm ≤ X ^ ((1 / 1000 : ℝ) +
      40 * ∑ i ∈ Finset.Ioc n (blockJ (logLog X) δ), blockTheta (logLog X) i * (blockM (logLog X) i : ℝ)))
    (y : ℝ) :
    let H := logLog X
    let M_r := (if r = 0 then rs.c0 else rs.c1) * X
    let Sn := (Finset.Icc 1 n).biUnion (primeBlock B X)
    |progAvg N₀ κ a Φ M_r X Lval r (fun d =>
        prefixWNorm E B X u lam r j n (chiQuad d) * Y.eval (chiQuad d) *
          bumpF (prefixS E B X lam j n (chiQuad d) - y)) -
      Y.indepMean E r * indepExp E r Sn (fun assign =>
        let χ := extAssign Sn assign
        prefixWNorm E B X u lam r j n χ * bumpF (prefixS E B X lam j n χ - y))| ≤
      16 * C_tr * X ^ (-(1 / 15 : ℝ)) +
      3000 * (2 + C_tr) * C₂ ^ (n - 1) * Real.exp (-(blockM H 1 : ℝ)) +
      30000 * (M_prev + CU) / Real.sqrt H *
        ∑ i ∈ Finset.Icc 2 n, C₂ ^ (n - i) * Real.exp (-(blockM H i : ℝ)) := by
  intro H M_r Sn
  have hX_pos : 0 < X := by linarith
  have hMr_pos : 0 < M_r := by
    dsimp only [M_r]; split_ifs
    · exact mul_pos rs.hc0 hX_pos
    · exact mul_pos rs.hc1 hX_pos
  have hL_nn : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 → 0 ≤ Lval d :=
    hL_nonneg X (by linarith)
  have hSn_gd : ∀ p ∈ Sn, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp => by
    obtain ⟨k, _, hpk⟩ := Finset.mem_biUnion.mp hp; exact primeBlock_good h2B hhasse hpk
  -- Define the polynomial-Fourier-integral test P_int(χ) := (2 π)⁻¹ ∫_{-1}^1 (8 π k(τ)) * (polyPrefixBPair ...).1.eval χ dτ
  let Ppair : ℝ → CharPoly B := fun τ => (polyPrefixBPair E B hB X u lam r j Y y τ n).1
  have hPpair_re : ∀ (τ : ℝ) (χ : ℕ → ℤ),
      (Ppair τ).eval χ =
        prefixWNorm E B X u lam r j n χ * Y.eval χ *
          (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
            ∏ h ∈ Finset.Icc 1 n,
              taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ))).re := by
    intro τ χ
    have hev0 := polyPrefixBPair_eval E B hB X u lam r j Y y τ n χ
    rw [mul_assoc ((prefixWNorm E B X u lam r j n χ : ℂ) * (Y.eval χ : ℂ)), ← Complex.ofReal_mul] at hev0
    have hev := congrArg Complex.re hev0
    have hre_l : (((polyPrefixBPair E B hB X u lam r j Y y τ n).1.eval χ : ℂ) +
        ((polyPrefixBPair E B hB X u lam r j Y y τ n).2.eval χ : ℂ) * Complex.I).re =
        (polyPrefixBPair E B hB X u lam r j Y y τ n).1.eval χ := by simp
    have hre_r : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z => by simp
    rw [hre_l, hre_r] at hev
    exact hev
  have hPpair_int_eq : ∀ χ : ℕ → ℤ,
      prefixWNorm E B X u lam r j n χ * Y.eval χ *
        ((2 * (Real.pi : ℂ))⁻¹ *
          ∫ τ in (-1 : ℝ)..1, bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
            ∏ h ∈ Finset.Icc 1 n,
              taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ))).re =
      4 * ∫ τ in (-1 : ℝ)..1, bumpKernel τ * (Ppair τ).eval χ := by
    intro χ
    have hpull :
        (2 * (Real.pi : ℂ))⁻¹ *
          ∫ τ in (-1 : ℝ)..1, bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
            ∏ h ∈ Finset.Icc 1 n,
              taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ)) =
        (4 : ℂ) * ∫ τ in (-1 : ℝ)..1,
          ((bumpKernel τ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
            ∏ h ∈ Finset.Icc 1 n,
              taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ))) := by
      have hhat : ∀ τ : ℝ, bumpHat τ = (8 * (Real.pi : ℂ)) * ((bumpKernel τ : ℝ) : ℂ) := fun τ => by
        unfold bumpHat; push_cast; ring
      have hfun : (fun τ : ℝ => bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
          ∏ h ∈ Finset.Icc 1 n,
            taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ))) =
        fun τ : ℝ => (8 * (Real.pi : ℂ)) * (((bumpKernel τ : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
            ∏ h ∈ Finset.Icc 1 n,
              taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ)))) := by
        funext τ; rw [hhat τ]; ring
      rw [hfun, intervalIntegral.integral_const_mul, ← mul_assoc]
      congr 1
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp [hpi]; norm_num
    rw [hpull]
    have hre_int :
        ((4 : ℂ) * ∫ τ in (-1 : ℝ)..1,
          ((bumpKernel τ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
            ∏ h ∈ Finset.Icc 1 n,
              taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ)))).re =
        4 * ∫ τ in (-1 : ℝ)..1,
          bumpKernel τ * (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
            ∏ h ∈ Finset.Icc 1 n,
              taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ))).re := by
      have hcont : Continuous fun τ : ℝ =>
          ((bumpKernel τ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
            ∏ h ∈ Finset.Icc 1 n,
              taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ))) := by
        have hk : Continuous bumpKernel :=
          continuous_iff_continuousAt.mpr fun t => (hasDerivAt_bumpKernel t).continuousAt
        have hprod : Continuous fun τ : ℝ => ∏ h ∈ Finset.Icc 1 n,
            taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ)) :=
          continuous_finsetProd _ fun h _ => by unfold taylorPolyC; fun_prop
        have hexp_c : Continuous fun τ : ℝ => Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) :=
          Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
        exact (Complex.continuous_ofReal.comp hk).mul (hexp_c.mul hprod)
      have h4re : ∀ z : ℂ, ((4 : ℂ) * z).re = 4 * z.re := fun z => by simp
      rw [h4re]
      congr 1
      have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM (hcont.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1)
      simp only [Complex.reCLM_apply] at hcomm
      rw [← hcomm]
      apply intervalIntegral.integral_congr; intro τ _
      simp
    rw [hre_int, ← mul_assoc, mul_comm _ (4 : ℝ), mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1; apply intervalIntegral.integral_congr; intro τ _
    dsimp only; rw [hPpair_re τ χ]; ring
  -- Step A: Transfer error for 4 * ∫_{-1}^1 bumpKernel τ * (progAvg(Ppair τ) - indepMean(Ppair τ)) dτ ≤ 16 C_tr X^{-1/15}
  have htransfer_int :
      |progAvg N₀ κ a Φ M_r X Lval r (fun d => 4 * ∫ τ in (-1 : ℝ)..1, bumpKernel τ * (Ppair τ).eval (chiQuad d)) -
        4 * ∫ τ in (-1 : ℝ)..1, bumpKernel τ * (Ppair τ).indepMean E r| ≤
      16 * C_tr * X ^ (-(1 / 15 : ℝ)) := by
    -- Swap progAvg and intervalIntegral!
    have hcont_eval : ∀ χ : ℕ → ℤ, Continuous fun τ : ℝ => bumpKernel τ * (Ppair τ).eval χ := fun χ => by
      have hk : Continuous bumpKernel :=
        continuous_iff_continuousAt.mpr fun t => (hasDerivAt_bumpKernel t).continuousAt
      have hprod : Continuous fun τ : ℝ => ∏ h ∈ Finset.Icc 1 n,
          taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ)) :=
        continuous_finsetProd _ fun h _ => by unfold taylorPolyC; fun_prop
      have hexp_c : Continuous fun τ : ℝ => Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) :=
        Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      have hre_c : Continuous fun τ : ℝ => (Ppair τ).eval χ := by
        have hfun : (fun τ : ℝ => (Ppair τ).eval χ) =
            fun τ : ℝ => prefixWNorm E B X u lam r j n χ * Y.eval χ *
              (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                ∏ h ∈ Finset.Icc 1 n,
                  taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ))).re :=
          funext fun τ => hPpair_re τ χ
        rw [hfun]
        exact continuous_const.mul (Complex.continuous_re.comp (hexp_c.mul hprod))
      exact hk.mul hre_c
    have hswap : progAvg N₀ κ a Φ M_r X Lval r (fun d => 4 * ∫ τ in (-1 : ℝ)..1, bumpKernel τ * (Ppair τ).eval (chiQuad d)) =
        4 * ∫ τ in (-1 : ℝ)..1, bumpKernel τ * progAvg N₀ κ a Φ M_r X Lval r (fun d => (Ppair τ).eval (chiQuad d)) := by
      rw [progAvg_const_mul]
      congr 1
      unfold progAvg
      simp_rw [← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_finsetSum, ← intervalIntegral.integral_const_mul]
      · apply intervalIntegral.integral_congr; intro τ _
        dsimp only; rw [← mul_assoc, mul_comm (bumpKernel τ) M_r⁻¹, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d _; ring
      · intro d _
        exact (continuous_const.mul (hcont_eval (chiQuad d))).intervalIntegrable (-1) 1
    rw [hswap, ← mul_sub]
    have hcont_prog : Continuous fun τ : ℝ =>
        bumpKernel τ * progAvg N₀ κ a Φ M_r X Lval r (fun d => (Ppair τ).eval (chiQuad d)) := by
      unfold progAvg
      have h1 : Continuous fun τ : ℝ =>
          ∑ d ∈ coprimeProgFinset N₀ κ a X,
            Φ.Φ ((κ : ℝ) * (d : ℝ) / X) * (if r = 0 then (1 : ℝ) else Lval d) * (bumpKernel τ * (Ppair τ).eval (chiQuad d)) :=
        continuous_finset_sum _ fun d _ => continuous_const.mul (hcont_eval (chiQuad d))
      have hfun : (fun τ : ℝ => bumpKernel τ *
          (M_r⁻¹ * ∑ d ∈ coprimeProgFinset N₀ κ a X,
            Φ.Φ ((κ : ℝ) * (d : ℝ) / X) * (if r = 0 then (1 : ℝ) else Lval d) * (Ppair τ).eval (chiQuad d))) =
        fun τ => M_r⁻¹ * ∑ d ∈ coprimeProgFinset N₀ κ a X,
            Φ.Φ ((κ : ℝ) * (d : ℝ) / X) * (if r = 0 then (1 : ℝ) else Lval d) * (bumpKernel τ * (Ppair τ).eval (chiQuad d)) := by
        funext τ; rw [← mul_assoc, mul_comm (bumpKernel τ) M_r⁻¹, mul_assoc, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro d _; ring
      rw [hfun]; exact continuous_const.mul h1
    have hPpair_mean_eq : ∀ τ : ℝ,
        (Ppair τ).indepMean E r = Y.indepMean E r * indepExp E r Sn (fun assign =>
          let χ := extAssign Sn assign
          prefixWNorm E B X u lam r j n χ *
            (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
              ∏ h ∈ Finset.Icc 1 n,
                taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ))).re) := by
      intro τ
      -- Note: Ppair τ = charPolyMul (prefix_part) Y? Actually Ppair τ has prime factors in Sn ∪ supp(Y),
      -- and we can compute Ppair τ's indepMean directly using indepExp on Sn ∪ S_Y!
      -- Wait: let S_Y := Y.supp.biUnion Nat.primeFactors (disjoint from Sn since Y.supportedAbove (blockX X n))!
      let SY := Y.supp.biUnion Nat.primeFactors
      have hY_in : Y.supportedIn SY := fun m hm p hp => Finset.mem_biUnion.mpr ⟨m, hm, hp⟩
      have hSY_pr : ∀ p ∈ SY, p.Prime ∧ p ∉ B := fun p hp => by
        obtain ⟨m, hm, hpm⟩ := Finset.mem_biUnion.mp hp
        exact ⟨Nat.prime_of_mem_primeFactors hpm, fun hpB => (Y.coprime_B m hm).2 p hpB (Nat.dvd_of_mem_primeFactors hpm)⟩
      have hSn_le : ∀ p ∈ Sn, (p : ℝ) ≤ blockX X n := fun p hp => by
        obtain ⟨k, hk, hpk⟩ := Finset.mem_biUnion.mp hp
        exact le_trans (primeBlock_range_bounds hX hH hpk).1
          (blockX_mono hX (Finset.mem_Icc.mp hk).2)
      have hdisj : Disjoint Sn SY := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        obtain ⟨m, hm, hpm⟩ := Finset.mem_biUnion.mp hp2
        linarith [hSn_le p hp1, hY_supp m hm p hpm]
      have hPpair_in : (Ppair τ).supportedIn (Sn ∪ SY) := by
        -- Prove by induction on m ≤ n that both components of polyPrefixBPair m are supported in S_m ∪ SY!
        have hall : ∀ m : ℕ, m ≤ n →
            (polyPrefixBPair E B hB X u lam r j Y y τ m).1.supportedIn (Sn ∪ SY) ∧
            (polyPrefixBPair E B hB X u lam r j Y y τ m).2.supportedIn (Sn ∪ SY) := by
          intro m; induction m with
          | zero =>
              intro _; constructor <;>
                exact charPolySmul_supportedIn (fun k hk => Finset.Subset.trans (hY_in k hk) Finset.subset_union_right)
          | succ m ihm =>
              intro hm
              obtain ⟨h1, h2⟩ := ihm (by omega)
              have hsub_m : primeBlock B X (m + 1) ⊆ Sn ∪ SY :=
                Finset.Subset.trans (Finset.subset_biUnion_of_mem (primeBlock B X) (Finset.mem_Icc.mpr ⟨by omega, hm⟩))
                  Finset.subset_union_left
              have hW_in : (polyBlockWNorm E B hB X u lam r j (m + 1)).supportedIn (Sn ∪ SY) :=
                fun k hk => Finset.Subset.trans (polyBlockWNorm_supportedIn E B hB X u lam r j (m + 1) k hk) hsub_m
              have hBr_in : (polyBlockB_re E B hB X lam j (m + 1) τ).supportedIn (Sn ∪ SY) :=
                fun k hk => Finset.Subset.trans (polyBlockB_re_supportedIn E B hB X lam j (m + 1) τ k hk) hsub_m
              have hBi_in : (polyBlockB_im E B hB X lam j (m + 1) τ).supportedIn (Sn ∪ SY) :=
                fun k hk => Finset.Subset.trans (polyBlockB_im_supportedIn E B hB X lam j (m + 1) τ k hk) hsub_m
              constructor
              · exact charPolyAdd_supportedIn
                  (charPolyMul_supportedIn_same hB h1 (charPolyMul_supportedIn_same hB hW_in hBr_in))
                  (charPolySmul_supportedIn (charPolyMul_supportedIn_same hB h2 (charPolyMul_supportedIn_same hB hW_in hBi_in)))
              · exact charPolyAdd_supportedIn
                  (charPolyMul_supportedIn_same hB h1 (charPolyMul_supportedIn_same hB hW_in hBi_in))
                  (charPolyMul_supportedIn_same hB h2 (charPolyMul_supportedIn_same hB hW_in hBr_in))
        exact (hall n le_rfl).1
      have hSY_gd : ∀ p ∈ SY, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp => by
        obtain ⟨hpr, hpB⟩ := hSY_pr p hp
        have hne2 : p ≠ 2 := fun h => hpB (h ▸ h2B)
        have := hpr.two_le; exact ⟨by omega, hhasse p hpr hpB⟩
      have hU_gd : ∀ p ∈ Sn ∪ SY, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp =>
        (Finset.mem_union.mp hp).elim (hSn_gd p) (hSY_gd p)
      rw [charPoly_indepMean_eq_indepExp E r hU_gd (Ppair τ) hPpair_in,
          charPoly_indepMean_eq_indepExp E r hSY_gd Y hY_in]
      have hsplit_ev : ∀ a : (Sn ∪ SY : Finset ℕ) → Fin 3,
          (Ppair τ).eval (extAssign (Sn ∪ SY) a) =
            (prefixWNorm E B X u lam r j n (extAssign Sn (fun p => a ⟨p.1, Finset.mem_union_left SY p.2⟩)) *
              (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                ∏ h ∈ Finset.Icc 1 n,
                  taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) *
                    (blockS E B X lam j h (extAssign Sn (fun p => a ⟨p.1, Finset.mem_union_left SY p.2⟩)) : ℂ))).re) *
            Y.eval (extAssign SY (fun p => a ⟨p.1, Finset.mem_union_right Sn p.2⟩)) := by
        intro a
        rw [hPpair_re τ (extAssign (Sn ∪ SY) a)]
        have hW_eq : prefixWNorm E B X u lam r j n (extAssign (Sn ∪ SY) a) =
            prefixWNorm E B X u lam r j n (extAssign Sn (fun p => a ⟨p.1, Finset.mem_union_left SY p.2⟩)) := by
          unfold prefixWNorm; apply Finset.prod_congr rfl; intro h hh
          apply blockWNorm_congr_block; intro p hp
          have hpSn : p ∈ Sn := Finset.mem_biUnion.mpr ⟨h, hh, hp⟩
          simp [extAssign, hpSn, Finset.mem_union_left SY hpSn]
        have hS_eq : ∀ h ∈ Finset.Icc 1 n,
            blockS E B X lam j h (extAssign (Sn ∪ SY) a) =
            blockS E B X lam j h (extAssign Sn (fun p => a ⟨p.1, Finset.mem_union_left SY p.2⟩)) := by
          intro h hh; apply blockS_congr_block; intro p hp
          have hpSn : p ∈ Sn := Finset.mem_biUnion.mpr ⟨h, hh, hp⟩
          simp [extAssign, hpSn, Finset.mem_union_left SY hpSn]
        have hY_eq : Y.eval (extAssign (Sn ∪ SY) a) =
            Y.eval (extAssign SY (fun p => a ⟨p.1, Finset.mem_union_right Sn p.2⟩)) := by
          unfold CharPoly.eval; apply Finset.sum_congr rfl; intro m hm
          congr 1; apply Finset.prod_congr rfl; intro p hp
          have hpSY : p ∈ SY := hY_in m hm hp
          simp [extAssign, hpSY, Finset.mem_union_right Sn hpSY]
        rw [hW_eq, hY_eq]
        have hprod_eq : ∏ h ∈ Finset.Icc 1 n,
            taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h (extAssign (Sn ∪ SY) a) : ℂ)) =
          ∏ h ∈ Finset.Icc 1 n,
            taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) *
              (blockS E B X lam j h (extAssign Sn (fun p => a ⟨p.1, Finset.mem_union_left SY p.2⟩)) : ℂ)) :=
          Finset.prod_congr rfl fun h hh => by rw [hS_eq h hh]
        rw [hprod_eq]; ring
      simp_rw [hsplit_ev]
      rw [indepExp_union_disjoint E r hdisj
        (f := fun a1 => prefixWNorm E B X u lam r j n (extAssign Sn a1) *
          (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
            ∏ h ∈ Finset.Icc 1 n,
              taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h (extAssign Sn a1) : ℂ))).re)
        (g := fun a2 => Y.eval (extAssign SY a2)), mul_comm]
    have hcont_indep : Continuous fun τ : ℝ => bumpKernel τ * (Ppair τ).indepMean E r := by
      have hk : Continuous bumpKernel :=
        continuous_iff_continuousAt.mpr fun t => (hasDerivAt_bumpKernel t).continuousAt
      have hfun : (fun τ : ℝ => bumpKernel τ * (Ppair τ).indepMean E r) =
          fun τ => Y.indepMean E r * (∑ a : Sn → Fin 3,
            (∏ p : Sn, probR E r p.1 (val3 (a p))) * prefixWNorm E B X u lam r j n (extAssign Sn a) *
              (bumpKernel τ * (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                ∏ h ∈ Finset.Icc 1 n,
                  taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h (extAssign Sn a) : ℂ))).re)) := by
        funext τ; rw [hPpair_mean_eq τ]; unfold indepExp
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _; ring
      rw [hfun]
      have hexp_c : Continuous fun τ : ℝ => Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) :=
        Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      refine continuous_const.mul (continuous_finset_sum _ fun a _ => continuous_const.mul (hk.mul ?_))
      exact Complex.continuous_re.comp (hexp_c.mul
        (continuous_finsetProd _ fun h _ => by unfold taylorPolyC; fun_prop))
    rw [← intervalIntegral.integral_sub (hcont_prog.intervalIntegrable (-1) 1) (hcont_indep.intervalIntegrable (-1) 1),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    -- Pointwise transfer error at each τ ∈ [-1, 1]!
    have hpt_tr : ∀ τ ∈ Set.uIoc (-1 : ℝ) 1,
        ‖bumpKernel τ * progAvg N₀ κ a Φ M_r X Lval r (fun d => (Ppair τ).eval (chiQuad d)) -
          bumpKernel τ * (Ppair τ).indepMean E r‖ ≤ 2 * C_tr * X ^ (-(1 / 15 : ℝ)) := by
      intro τ hτ
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
      have hτ1 : |τ| ≤ 1 := abs_le.mpr ⟨hτ.1.le, hτ.2⟩
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      have hk2 : |bumpKernel τ| ≤ 2 := by
        unfold bumpKernel
        have h1m : |(1 - |τ|)| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith [abs_nonneg τ]
        have t1 : |(1 - |τ|) * Real.cos (Real.pi * τ)| ≤ 1 := by
          rw [abs_mul]; calc _ ≤ 1 * 1 := mul_le_mul h1m (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
            _ = 1 := one_mul 1
        have t2 : |Real.sin (Real.pi * |τ|) / Real.pi| ≤ 1 := by
          rw [abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
          linarith [Real.abs_sin_le_one (Real.pi * |τ|), Real.pi_gt_three]
        exact le_trans (abs_add_le _ _) (by linarith)
      let L : ℕ → ℝ := fun h => X ^ (40 * (blockM H h : ℝ) * blockTheta H h)
      have hL1 : ∀ h ∈ Finset.Icc 1 n, 1 ≤ L h := fun h _ =>
        Real.one_le_rpow (by linarith) (by have := blockTheta_pos (by linarith : 0 < H) h; positivity)
      obtain ⟨hlen1, _, hcn12⟩ := polyPrefixBPair_sizes E B hB X u lam r j Y y τ n L hL1
        (fun h hh => (hsz h hh).1 τ hτ1)
      have hprod_L : ∏ h ∈ Finset.Icc 1 n, L h =
          X ^ (40 * ∑ h ∈ Finset.Icc 1 n, blockTheta H h * (blockM H h : ℝ)) := by
        dsimp only [L]
        rw [← Real.rpow_sum_of_pos hX_pos, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro h _; ring
      have hexp_comb :
          ((1 / 1000 : ℝ) + 40 * ∑ i ∈ Finset.Ioc n (blockJ H δ), blockTheta H i * (blockM H i : ℝ)) +
          40 * ∑ h ∈ Finset.Icc 1 n, blockTheta H h * (blockM H h : ℝ) ≤ 1 / 100 := by
        have h1 := sum_Icc_add_Ioc_eq le_rfl hn (le_trans hnj hjJ) (fun h => blockTheta H h * (blockM H h : ℝ))
        have hIoc0 : Finset.Ioc 0 (blockJ H δ) = Finset.Icc 1 (blockJ H δ) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
        rw [Nat.sub_self, hIoc0] at h1
        linarith
      have hlen_le : ((Ppair τ).length : ℝ) ≤ X ^ (1 / 100 : ℝ) := by
        calc ((Ppair τ).length : ℝ) ≤ (Y.length : ℝ) * ∏ h ∈ Finset.Icc 1 n, L h := hlen1
          _ ≤ X ^ ((1 / 1000 : ℝ) + 40 * ∑ i ∈ Finset.Ioc n (blockJ H δ), blockTheta H i * (blockM H i : ℝ)) *
              X ^ (40 * ∑ h ∈ Finset.Icc 1 n, blockTheta H h * (blockM H h : ℝ)) := by
              rw [hprod_L]; exact mul_le_mul hY_len le_rfl (Real.rpow_nonneg hX_pos.le _) (Real.rpow_nonneg hX_pos.le _)
          _ = X ^ (((1 / 1000 : ℝ) + 40 * ∑ i ∈ Finset.Ioc n (blockJ H δ), blockTheta H i * (blockM H i : ℝ)) +
              40 * ∑ h ∈ Finset.Icc 1 n, blockTheta H h * (blockM H h : ℝ)) := (Real.rpow_add hX_pos _ _).symm
          _ ≤ X ^ (1 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_comb
      have hcn_le : (Ppair τ).coeffNorm ≤ X ^ (1 / 50 : ℝ) := by
        have h2nn : 0 ≤ (polyPrefixBPair E B hB X u lam r j Y y τ n).2.coeffNorm :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hnJ : n ≤ blockJ H δ := le_trans hnj hjJ
        calc (Ppair τ).coeffNorm
            ≤ 2 * (2 : ℝ) ^ n * Y.coeffNorm * ∏ h ∈ Finset.Icc 1 n, L h := by linarith
          _ ≤ 2 * (2 : ℝ) ^ (blockJ H δ) *
              (X ^ ((1 / 1000 : ℝ) + 40 * ∑ i ∈ Finset.Ioc n (blockJ H δ), blockTheta H i * (blockM H i : ℝ)) *
                X ^ (40 * ∑ h ∈ Finset.Icc 1 n, blockTheta H h * (blockM H h : ℝ))) := by
              rw [hprod_L, mul_assoc]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hnJ) (by norm_num))
                (mul_le_mul hY_cn le_rfl (Real.rpow_nonneg hX_pos.le _) (Real.rpow_nonneg hX_pos.le _))
                (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Real.rpow_nonneg hX_pos.le _)) (by positivity)
          _ ≤ 2 * (2 : ℝ) ^ (blockJ H δ) * X ^ (1 / 100 : ℝ) := by
              rw [← Real.rpow_add hX_pos]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_comb) (by positivity)
          _ ≤ X ^ (1 / 50 : ℝ) := h2J
      have htr_τ := htr (Ppair τ) hlen_le
      have hpow_comb : X ^ (-(1 / 11 : ℝ)) * X ^ (1 / 50 : ℝ) ≤ X ^ (-(1 / 15 : ℝ)) := by
        rw [← Real.rpow_add hX_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      calc |bumpKernel τ| * |progAvg N₀ κ a Φ M_r X Lval r (fun d => (Ppair τ).eval (chiQuad d)) - (Ppair τ).indepMean E r|
          ≤ 2 * (C_tr * X ^ (-(1 / 11 : ℝ)) * (Ppair τ).coeffNorm) :=
            mul_le_mul hk2 htr_τ (abs_nonneg _) (by norm_num)
        _ ≤ 2 * (C_tr * X ^ (-(1 / 11 : ℝ)) * X ^ (1 / 50 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcn_le (by positivity)) (by norm_num)
        _ = 2 * C_tr * (X ^ (-(1 / 11 : ℝ)) * X ^ (1 / 50 : ℝ)) := by ring
        _ ≤ 2 * C_tr * X ^ (-(1 / 15 : ℝ)) := mul_le_mul_of_nonneg_left hpow_comb (by positivity)
    have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt_tr
    rw [Real.norm_eq_abs] at hint_bd
    have hlen2 : |(1 : ℝ) - (-1)| = 2 := by norm_num
    rw [hlen2] at hint_bd
    linarith
  -- Step B: Helper to construct permitted normalized trailing polynomial for step i ∈ [1, n]
  let Ytail : ℕ → CharPoly B := fun i =>
    let Wp_i := polyBlockWNorm E B hB X u lam r j i
    let Rp_i := polyBlockR E B hB X lam j i 3
    let em_i := Real.exp (blockM H i : ℝ)
    charPolySmul (C₂ ^ (n - i))⁻¹
      (charPolyMul hB
        (charPolySmul em_i (charPolyMul hB Wp_i Rp_i))
        (charPolyMul hB
          (charPolyIccProd hB (i + 1) n fun h =>
            charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockU E B hB X lam j h 2 3))
          Y))
  have hYtail_eval : ∀ i ∈ Finset.Icc 1 n, ∀ χ : ℕ → ℤ,
      (Ytail i).eval χ =
        (Real.exp (blockM H i : ℝ) / C₂ ^ (n - i)) *
          ((∏ h ∈ Finset.Icc i n, blockWNorm E B X u lam r j h χ) * Y.eval χ *
            ((polyBlockR E B hB X lam j i 3).eval χ *
              ∏ h ∈ Finset.Icc (i + 1) n, (polyBlockU E B hB X lam j h 2 3).eval χ)) := by
    intro i hi χ
    have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
    dsimp only [Ytail]
    rw [charPolySmul_eval, charPolyMul_eval, charPolySmul_eval, charPolyMul_eval,
      charPolyMul_eval, charPolyIccProd_eval, polyBlockWNorm_eval]
    have hprod_split : ∏ h ∈ Finset.Icc (i + 1) n,
        (charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockU E B hB X lam j h 2 3)).eval χ =
        (∏ h ∈ Finset.Icc (i + 1) n, blockWNorm E B X u lam r j h χ) *
        (∏ h ∈ Finset.Icc (i + 1) n, (polyBlockU E B hB X lam j h 2 3).eval χ) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro h _; rw [charPolyMul_eval, polyBlockWNorm_eval]
    have hW_split : ∏ h ∈ Finset.Icc i n, blockWNorm E B X u lam r j h χ =
        blockWNorm E B X u lam r j i χ * ∏ h ∈ Finset.Icc (i + 1) n, blockWNorm E B X u lam r j h χ := by
      have hIcc : Finset.Icc i n = insert i (Finset.Icc (i + 1) n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
    rw [hprod_split, hW_split]; ring
  have hYtail_props : ∀ i ∈ Finset.Icc 1 n,
      (Ytail i).nonnegOnAssign ∧
      (Ytail i).indepMean E r ≤ 1 ∧
      ((Ytail i).length : ℝ) ≤ X ^ ((1 / 1000 : ℝ) +
        40 * ∑ h ∈ Finset.Ioc (i - 1) (blockJ H δ), blockTheta H h * (blockM H h : ℝ)) ∧
      (Ytail i).coeffNorm ≤ X ^ ((1 / 1000 : ℝ) +
        40 * ∑ h ∈ Finset.Ioc (i - 1) (blockJ H δ), blockTheta H h * (blockM H h : ℝ)) ∧
      (2 ≤ i → (Ytail i).supportedAbove (blockX X (i - 1))) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
    have hnn : (Ytail i).nonnegOnAssign := fun χ hχ => by
      rw [hYtail_eval i hi χ]
      have hW : 0 ≤ ∏ h ∈ Finset.Icc i n, blockWNorm E B X u lam r j h χ :=
        Finset.prod_nonneg fun h _ => div_nonneg (blockW_pos E B X u lam r j h χ).le
          (blockZ_pos E B h2B hhasse X u lam r j h).le
      have hR := polyBlockR_nonneg E B hB X lam j i (by norm_num : (0 : ℝ) ≤ 3) χ hχ
      have hU : 0 ≤ ∏ h ∈ Finset.Icc (i + 1) n, (polyBlockU E B hB X lam j h 2 3).eval χ :=
        Finset.prod_nonneg fun h _ => polyBlockU_nonneg E B hB X lam j h (by norm_num) (by norm_num) χ hχ
      exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hW (hY_nn χ hχ)) (mul_nonneg hR hU))
    have hmean_i : (Ytail i).indepMean E r ≤ 1 := by
      dsimp only [Ytail]
      rw [charPolySmul_indepMean]
      have hS_i : (charPolySmul (Real.exp (blockM H i : ℝ))
          (charPolyMul hB (polyBlockWNorm E B hB X u lam r j i) (polyBlockR E B hB X lam j i 3))).supportedIn
          (primeBlock B X i) :=
        charPolySmul_supportedIn (charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
          (polyBlockR_supportedIn _ _ _ _ _ _ _ _))
      have hS_rest : (charPolyIccProd hB (i + 1) n fun h =>
          charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockU E B hB X lam j h 2 3)).supportedIn
          ((Finset.Icc (i + 1) n).biUnion (primeBlock B X)) :=
        charPolyIccProd_supportedIn hB (i + 1) n _ (primeBlock B X) fun h _ =>
          charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
            (polyBlockU_supportedIn _ _ _ _ _ _ _ _ _)
      have hrest_above : (charPolyMul hB
          (charPolyIccProd hB (i + 1) n fun h =>
            charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockU E B hB X lam j h 2 3))
          Y).supportedAbove (blockX X i) := by
        apply charPolyMul_supportedAbove hB
        · apply charPoly_supportedAbove_of_supportedIn hS_rest
          intro p hp; obtain ⟨h, hh, hph⟩ := Finset.mem_biUnion.mp hp
          have hh2 : 2 ≤ h := by have := (Finset.mem_Icc.mp hh).1; omega
          have h1 := (primeBlock_range_bounds hX hH hph).2 hh2
          have h2 : blockX X i ≤ blockX X (h - 1) :=
            blockX_mono hX (by have := (Finset.mem_Icc.mp hh).1; omega)
          linarith
        · exact fun m hm p hp => lt_of_le_of_lt (blockX_mono hX hin) (hY_supp m hm p hp)
      have hbi_le : ∀ p ∈ primeBlock B X i, p.Prime ∧ p ∉ B ∧ (p : ℝ) ≤ blockX X i := fun p hp =>
        ⟨(primeBlock_mem_props hp).1, (primeBlock_mem_props hp).2, (primeBlock_range_bounds hX hH hp).1⟩
      have hrest_le : ∀ p ∈ (Finset.Icc (i + 1) n).biUnion (primeBlock B X),
          p.Prime ∧ p ∉ B ∧ (p : ℝ) ≤ blockX X n := fun p hp => by
        obtain ⟨h, hh, hph⟩ := Finset.mem_biUnion.mp hp
        exact ⟨(primeBlock_mem_props hph).1, (primeBlock_mem_props hph).2,
          le_trans (primeBlock_range_bounds hX hH hph).1 (blockX_mono hX (Finset.mem_Icc.mp hh).2)⟩
      rw [charPolyMul_indepMean_of_cut E r hB h2B hhasse hS_i hbi_le hrest_above,
          charPolyMul_indepMean_of_cut E r hB h2B hhasse hS_rest hrest_le hY_supp,
          charPolySmul_indepMean,
          charPolyIccProd_indepMean E r hB h2B hhasse hX hH (i + 1) n (by omega) _
            (fun h _ => charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
              (polyBlockU_supportedIn _ _ _ _ _ _ _ _ _))]
      have h1 : Real.exp (blockM H i : ℝ) * (charPolyMul hB (polyBlockWNorm E B hB X u lam r j i)
          (polyBlockR E B hB X lam j i 3)).indepMean E r ≤ 1 := by
        calc _ ≤ Real.exp (blockM H i : ℝ) * Real.exp (-(blockM H i : ℝ)) :=
              mul_le_mul_of_nonneg_left (hmean i hi).1 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h2 : ∏ h ∈ Finset.Icc (i + 1) n,
          (charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockU E B hB X lam j h 2 3)).indepMean E r ≤
          C₂ ^ (n - i) := by
        have hcard : (Finset.Icc (i + 1) n).card = n - i := by rw [Nat.card_Icc]; omega
        calc _ ≤ C₂ ^ (Finset.Icc (i + 1) n).card := by
              apply prod_le_const_pow _ _ C₂ (by linarith)
              · intro h _
                rw [charPoly_indepMean_eq_indepExp E r (fun p hp => primeBlock_good h2B hhasse hp) _
                  (charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
                    (polyBlockU_supportedIn _ _ _ _ _ _ _ _ _))]
                have hzero : indepExp E r (primeBlock B X h) (fun _ => (0 : ℝ)) = 0 := by simp [indepExp]
                rw [← hzero]
                exact indepExp_mono E r _ (fun p hp => primeBlock_good h2B hhasse hp) fun assign => by
                  rw [charPolyMul_eval, polyBlockWNorm_eval]
                  exact mul_nonneg (div_nonneg (blockW_pos E B X u lam r j h _).le
                    (blockZ_pos E B h2B hhasse X u lam r j h).le)
                    (polyBlockU_nonneg E B hB X lam j h (by norm_num) (by norm_num) _ (extAssign_values _ assign))
              · intro h hh
                have hh1 : 1 < h := by have := (Finset.mem_Icc.mp hh).1; omega
                exact (hmean h (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hh).2⟩)).2 hh1
          _ = C₂ ^ (n - i) := by rw [hcard]
      have hY_nn_m : 0 ≤ Y.indepMean E r := by
        let SY := Y.supp.biUnion Nat.primeFactors
        have hY_in : Y.supportedIn SY := fun m hm p hp => Finset.mem_biUnion.mpr ⟨m, hm, hp⟩
        have hSY_gd : ∀ p ∈ SY, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp => by
          obtain ⟨m, hm, hpm⟩ := Finset.mem_biUnion.mp hp
          have hpr := Nat.prime_of_mem_primeFactors hpm
          have hpB : p ∉ B := fun h => (Y.coprime_B m hm).2 p h (Nat.dvd_of_mem_primeFactors hpm)
          have hne2 : p ≠ 2 := fun h => hpB (h ▸ h2B)
          have := hpr.two_le; exact ⟨by omega, hhasse p hpr hpB⟩
        rw [charPoly_indepMean_eq_indepExp E r hSY_gd Y hY_in]
        have hzero : indepExp E r SY (fun _ => (0 : ℝ)) = 0 := by simp [indepExp]
        rw [← hzero]
        exact indepExp_mono E r SY hSY_gd fun assign => hY_nn _ (extAssign_values SY assign)
      have h1_nn : 0 ≤ Real.exp (blockM H i : ℝ) * (charPolyMul hB (polyBlockWNorm E B hB X u lam r j i)
          (polyBlockR E B hB X lam j i 3)).indepMean E r := by
        apply mul_nonneg (Real.exp_pos _).le
        rw [charPoly_indepMean_eq_indepExp E r (fun p hp => primeBlock_good h2B hhasse hp) _
          (charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
            (polyBlockR_supportedIn _ _ _ _ _ _ _ _))]
        have hzero : indepExp E r (primeBlock B X i) (fun _ => (0 : ℝ)) = 0 := by simp [indepExp]
        rw [← hzero]
        exact indepExp_mono E r _ (fun p hp => primeBlock_good h2B hhasse hp) fun assign => by
          rw [charPolyMul_eval, polyBlockWNorm_eval]
          exact mul_nonneg (div_nonneg (blockW_pos E B X u lam r j i _).le
            (blockZ_pos E B h2B hhasse X u lam r j i).le)
            (polyBlockR_nonneg E B hB X lam j i (by norm_num) _ (extAssign_values _ assign))
      have h2_nn : 0 ≤ ∏ h ∈ Finset.Icc (i + 1) n,
          (charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockU E B hB X lam j h 2 3)).indepMean E r := by
        apply Finset.prod_nonneg; intro h _
        rw [charPoly_indepMean_eq_indepExp E r (fun p hp => primeBlock_good h2B hhasse hp) _
          (charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
            (polyBlockU_supportedIn _ _ _ _ _ _ _ _ _))]
        have hzero : indepExp E r (primeBlock B X h) (fun _ => (0 : ℝ)) = 0 := by simp [indepExp]
        rw [← hzero]
        exact indepExp_mono E r _ (fun p hp => primeBlock_good h2B hhasse hp) fun assign => by
          rw [charPolyMul_eval, polyBlockWNorm_eval]
          exact mul_nonneg (div_nonneg (blockW_pos E B X u lam r j h _).le
            (blockZ_pos E B h2B hhasse X u lam r j h).le)
            (polyBlockU_nonneg E B hB X lam j h (by norm_num) (by norm_num) _ (extAssign_values _ assign))
      calc (C₂ ^ (n - i))⁻¹ * (_ * (_ * Y.indepMean E r))
          ≤ (C₂ ^ (n - i))⁻¹ * (1 * (C₂ ^ (n - i) * 1)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul h1 (mul_le_mul h2 hY_mean hY_nn_m (by positivity)) (mul_nonneg h2_nn hY_nn_m) (by norm_num)
        _ = 1 := by rw [one_mul, mul_one]; exact inv_mul_cancel₀ (by positivity)
    -- Length and coeffNorm bounds ≤ X^{b_{i-1}}!
    let L : ℕ → ℝ := fun h => X ^ (40 * (blockM H h : ℝ) * blockTheta H h)
    have hprod_eq : L i * (∏ h ∈ Finset.Icc (i + 1) n, L h) =
        X ^ (40 * ∑ h ∈ Finset.Icc i n, blockTheta H h * (blockM H h : ℝ)) := by
      have hIcc : Finset.Icc i n = insert i (Finset.Icc (i + 1) n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [← Finset.prod_insert (by simp : i ∉ Finset.Icc (i + 1) n), ← hIcc]
      dsimp only [L]; rw [← Real.rpow_sum_of_pos hX_pos, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro h _; ring
    have hexp_eq :
        40 * (∑ h ∈ Finset.Icc i n, blockTheta H h * (blockM H h : ℝ)) +
        ((1 / 1000 : ℝ) + 40 * ∑ h ∈ Finset.Ioc n (blockJ H δ), blockTheta H h * (blockM H h : ℝ)) =
        (1 / 1000 : ℝ) + 40 * ∑ h ∈ Finset.Ioc (i - 1) (blockJ H δ), blockTheta H h * (blockM H h : ℝ) := by
      have h1 := sum_Icc_add_Ioc_eq hi1 hin (le_trans hnj hjJ) (fun h => blockTheta H h * (blockM H h : ℝ))
      linarith
    have hlen_i : ((Ytail i).length : ℝ) ≤ X ^ ((1 / 1000 : ℝ) +
        40 * ∑ h ∈ Finset.Ioc (i - 1) (blockJ H δ), blockTheta H h * (blockM H h : ℝ)) := by
      dsimp only [Ytail]; rw [charPolySmul_length]
      have h1 : ((charPolySmul (Real.exp (blockM H i : ℝ)) (charPolyMul hB (polyBlockWNorm E B hB X u lam r j i)
          (polyBlockR E B hB X lam j i 3))).length : ℝ) ≤ L i := (hsz i hi).2.1.1
      have h2 : ((charPolyIccProd hB (i + 1) n fun h =>
          charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockU E B hB X lam j h 2 3)).length : ℝ) ≤
          ∏ h ∈ Finset.Icc (i + 1) n, L h :=
        charPolyIccProd_length hB (i + 1) n _ L fun h hh =>
          (hsz h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)).2.2.1
      calc _ ≤ L i * ((∏ h ∈ Finset.Icc (i + 1) n, L h) * (Y.length : ℝ)) := by
            let P1 := charPolySmul (Real.exp (blockM H i : ℝ))
              (charPolyMul hB (polyBlockWNorm E B hB X u lam r j i) (polyBlockR E B hB X lam j i 3))
            let P2 := charPolyIccProd hB (i + 1) n fun h =>
              charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockU E B hB X lam j h 2 3)
            have m1 : ((charPolyMul hB P1 (charPolyMul hB P2 Y)).length : ℝ) ≤
                (P1.length : ℝ) * ((charPolyMul hB P2 Y).length : ℝ) := by
              exact_mod_cast charPolyMul_length hB P1 (charPolyMul hB P2 Y)
            have m2 : ((charPolyMul hB P2 Y).length : ℝ) ≤ (P2.length : ℝ) * (Y.length : ℝ) := by
              exact_mod_cast charPolyMul_length hB P2 Y
            exact m1.trans (mul_le_mul h1 (m2.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)))
              (Nat.cast_nonneg _) (Real.rpow_nonneg hX_pos.le _))
        _ = (L i * ∏ h ∈ Finset.Icc (i + 1) n, L h) * (Y.length : ℝ) := by ring
        _ ≤ X ^ (40 * ∑ h ∈ Finset.Icc i n, blockTheta H h * (blockM H h : ℝ)) *
            X ^ ((1 / 1000 : ℝ) + 40 * ∑ h ∈ Finset.Ioc n (blockJ H δ), blockTheta H h * (blockM H h : ℝ)) := by
            rw [hprod_eq]
            exact mul_le_mul_of_nonneg_left hY_len (Real.rpow_nonneg hX_pos.le _)
        _ = X ^ ((1 / 1000 : ℝ) + 40 * ∑ h ∈ Finset.Ioc (i - 1) (blockJ H δ), blockTheta H h * (blockM H h : ℝ)) := by
            rw [← Real.rpow_add hX_pos, hexp_eq]
    have hcn_i : (Ytail i).coeffNorm ≤ X ^ ((1 / 1000 : ℝ) +
        40 * ∑ h ∈ Finset.Ioc (i - 1) (blockJ H δ), blockTheta H h * (blockM H h : ℝ)) := by
      dsimp only [Ytail]; rw [charPolySmul_coeffNorm, abs_of_pos (by positivity : 0 < (C₂ ^ (n - i))⁻¹)]
      have hinv1 : (C₂ ^ (n - i))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hC2)
      have h1 : (charPolySmul (Real.exp (blockM H i : ℝ)) (charPolyMul hB (polyBlockWNorm E B hB X u lam r j i)
          (polyBlockR E B hB X lam j i 3))).coeffNorm ≤ L i := (hsz i hi).2.1.2
      have h2 : (charPolyIccProd hB (i + 1) n fun h =>
          charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockU E B hB X lam j h 2 3)).coeffNorm ≤
          ∏ h ∈ Finset.Icc (i + 1) n, L h :=
        charPolyIccProd_coeffNorm hB (i + 1) n _ L fun h hh =>
          (hsz h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)).2.2.2
      calc _ ≤ 1 * (L i * ((∏ h ∈ Finset.Icc (i + 1) n, L h) * Y.coeffNorm)) := by
            refine mul_le_mul hinv1 ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
            exact (charPolyMul_coeffNorm hB _ _).trans (mul_le_mul h1
              ((charPolyMul_coeffNorm hB _ Y).trans (mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
              (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Real.rpow_nonneg hX_pos.le _))
        _ = (L i * ∏ h ∈ Finset.Icc (i + 1) n, L h) * Y.coeffNorm := by ring
        _ ≤ X ^ (40 * ∑ h ∈ Finset.Icc i n, blockTheta H h * (blockM H h : ℝ)) *
            X ^ ((1 / 1000 : ℝ) + 40 * ∑ h ∈ Finset.Ioc n (blockJ H δ), blockTheta H h * (blockM H h : ℝ)) := by
            rw [hprod_eq]; exact mul_le_mul_of_nonneg_left hY_cn (Real.rpow_nonneg hX_pos.le _)
        _ = X ^ ((1 / 1000 : ℝ) + 40 * ∑ h ∈ Finset.Ioc (i - 1) (blockJ H δ), blockTheta H h * (blockM H h : ℝ)) := by
            rw [← Real.rpow_add hX_pos, hexp_eq]
    refine ⟨hnn, hmean_i, hlen_i, hcn_i, fun hi2 => ?_⟩
    dsimp only [Ytail]
    apply charPolySmul_supportedAbove
    apply charPolyMul_supportedAbove hB
    · apply charPoly_supportedAbove_of_supportedIn
        (charPolySmul_supportedIn (charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
          (polyBlockR_supportedIn _ _ _ _ _ _ _ _)))
      intro p hp; exact (primeBlock_range_bounds hX hH hp).2 hi2
    · apply charPolyMul_supportedAbove hB
      · apply charPoly_supportedAbove_of_supportedIn
          (charPolyIccProd_supportedIn hB (i + 1) n _ (primeBlock B X) fun h _ =>
            charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
              (polyBlockU_supportedIn _ _ _ _ _ _ _ _ _))
        intro p hp; obtain ⟨h, hh, hph⟩ := Finset.mem_biUnion.mp hp
        have hh2 : 2 ≤ h := by have := (Finset.mem_Icc.mp hh).1; omega
        exact lt_of_le_of_lt (blockX_mono hX (by have := (Finset.mem_Icc.mp hh).1; omega))
          ((primeBlock_range_bounds hX hH hph).2 hh2)
      · exact fun m hm p hp => lt_of_le_of_lt (blockX_mono hX (by omega)) (hY_supp m hm p hp)
  -- Step C: Bound the telescoping error on BOTH progAvg and indepExp sides!
  have hprog_tele :
      |progAvg N₀ κ a Φ M_r X Lval r (fun d =>
          prefixWNorm E B X u lam r j n (chiQuad d) * Y.eval (chiQuad d) *
            bumpF (prefixS E B X lam j n (chiQuad d) - y)) -
        progAvg N₀ κ a Φ M_r X Lval r (fun d => 4 * ∫ τ in (-1 : ℝ)..1, bumpKernel τ * (Ppair τ).eval (chiQuad d))| ≤
      3000 * (1 + C_tr) * C₂ ^ (n - 1) * Real.exp (-(blockM H 1 : ℝ)) +
      30000 * M_prev / Real.sqrt H * ∑ i ∈ Finset.Icc 2 n, C₂ ^ (n - i) * Real.exp (-(blockM H i : ℝ)) := by
    rw [← progAvg_sub]
    refine le_trans (progAvg_abs_le N₀ κ a Φ hMr_pos Lval r hL_nn _) ?_
    -- Pointwise via bumpF_telescope_bound!
    have hpt : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
        |prefixWNorm E B X u lam r j n (chiQuad d) * Y.eval (chiQuad d) *
            bumpF (prefixS E B X lam j n (chiQuad d) - y) -
          4 * ∫ τ in (-1 : ℝ)..1, bumpKernel τ * (Ppair τ).eval (chiQuad d)| ≤
        ∑ i ∈ Finset.Icc 1 n,
          3000 * (C₂ ^ (n - i) * Real.exp (-(blockM H i : ℝ))) *
            (prefixWNorm E B X u lam r j (i - 1) (chiQuad d) * (Ytail i).eval (chiQuad d) /
              (1 + (prefixS E B X lam j (i - 1) (chiQuad d) - y) ^ 2)) := by
      intro d _ _
      set χ := chiQuad d
      have hχ : ∀ p : ℕ, χ p = 0 ∨ χ p = 1 ∨ χ p = -1 := fun p => by
        dsimp only [χ, chiQuad]; rcases jacobiSym.trichotomy d p with h | h | h <;> simp [h]
      rw [← hPpair_int_eq χ, ← mul_sub, abs_mul]
      have hWY_nn : 0 ≤ prefixWNorm E B X u lam r j n χ * Y.eval χ :=
        mul_nonneg (Finset.prod_nonneg fun k _ => div_nonneg (blockW_pos E B X u lam r j k χ).le
          (blockZ_pos E B h2B hhasse X u lam r j k).le) (hY_nn χ hχ)
      rw [abs_of_nonneg hWY_nn]
      refine le_trans (mul_le_mul_of_nonneg_left (bumpF_telescope_bound E B hB (by linarith) lam j n y χ) hWY_nn) ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
      have hW_split : prefixWNorm E B X u lam r j n χ =
          prefixWNorm E B X u lam r j (i - 1) χ * ∏ h ∈ Finset.Icc i n, blockWNorm E B X u lam r j h χ := by
        unfold prefixWNorm
        have hdisj : Disjoint (Finset.Icc 1 (i - 1)) (Finset.Icc i n) := by
          rw [Finset.disjoint_left]; intro k h1 h2
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
        have hu : Finset.Icc 1 (i - 1) ∪ Finset.Icc i n = Finset.Icc 1 n := by
          ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        rw [← hu, Finset.prod_union hdisj]
      rw [hYtail_eval i hi χ, hW_split]
      have hem_ne : Real.exp (blockM H i : ℝ) ≠ 0 := (Real.exp_pos _).ne'
      have hC2_ne : C₂ ^ (n - i) ≠ 0 := by positivity
      have hexp_inv : Real.exp (-(blockM H i : ℝ)) * Real.exp (blockM H i : ℝ) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      apply le_of_eq
      have hcancel : (C₂ ^ (n - i) * Real.exp (-(blockM H i : ℝ))) * (Real.exp (blockM H i : ℝ) / C₂ ^ (n - i)) = 1 := by
        field_simp [hC2_ne]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc (prefixWNorm E B X u lam r j (i - 1) χ * ∏ h ∈ Finset.Icc i n, blockWNorm E B X u lam r j h χ) * Y.eval χ *
            (3000 * ((polyBlockR E B hB X lam j i 3).eval χ *
              ∏ h ∈ Finset.Icc (i + 1) n, (polyBlockU E B hB X lam j h 2 3).eval χ) /
              (1 + (prefixS E B X lam j (i - 1) χ - y) ^ 2))
          = 1 * (3000 * (prefixWNorm E B X u lam r j (i - 1) χ *
              ((∏ h ∈ Finset.Icc i n, blockWNorm E B X u lam r j h χ) * Y.eval χ *
                ((polyBlockR E B hB X lam j i 3).eval χ *
                  ∏ h ∈ Finset.Icc (i + 1) n, (polyBlockU E B hB X lam j h 2 3).eval χ))) /
              (1 + (prefixS E B X lam j (i - 1) χ - y) ^ 2)) := by ring
        _ = ((C₂ ^ (n - i) * Real.exp (-(blockM H i : ℝ))) * (Real.exp (blockM H i : ℝ) / C₂ ^ (n - i))) *
              (3000 * (prefixWNorm E B X u lam r j (i - 1) χ *
                ((∏ h ∈ Finset.Icc i n, blockWNorm E B X u lam r j h χ) * Y.eval χ *
                  ((polyBlockR E B hB X lam j i 3).eval χ *
                    ∏ h ∈ Finset.Icc (i + 1) n, (polyBlockU E B hB X lam j h 2 3).eval χ))) /
                (1 + (prefixS E B X lam j (i - 1) χ - y) ^ 2)) := by rw [hcancel]
        _ = _ := by ring
    refine le_trans (progAvg_mono N₀ κ a Φ hMr_pos Lval r hL_nn hpt) ?_
    rw [progAvg_sum]
    have hIcc_split : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_split, Finset.sum_insert (by simp)]
    refine add_le_add ?_ ?_
    · -- i = 1 term: discard denominator and use charPoly_transfer directly on Ytail 1!
      rw [progAvg_const_mul]
      have h1_mem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
      obtain ⟨hnn1, hmean1, hlen1, hcn1, _⟩ := hYtail_props 1 h1_mem
      have hIoc0 : Finset.Ioc 0 (blockJ H δ) = Finset.Icc 1 (blockJ H δ) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [Nat.sub_self, hIoc0] at hlen1 hcn1
      have hlen1' : ((Ytail 1).length : ℝ) ≤ X ^ (1 / 100 : ℝ) :=
        hlen1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hb0)
      have hcn1' : (Ytail 1).coeffNorm ≤ X ^ (1 / 100 : ℝ) :=
        hcn1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hb0)
      have hW0 : ∀ χ : ℕ → ℤ, prefixWNorm E B X u lam r j 0 χ = 1 := fun χ => by
        unfold prefixWNorm; simp [Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0))]
      have hdrop : progAvg N₀ κ a Φ M_r X Lval r (fun d =>
          prefixWNorm E B X u lam r j 0 (chiQuad d) * (Ytail 1).eval (chiQuad d) /
            (1 + (prefixS E B X lam j 0 (chiQuad d) - y) ^ 2)) ≤
          progAvg N₀ κ a Φ M_r X Lval r (fun d => (Ytail 1).eval (chiQuad d)) := by
        apply progAvg_mono N₀ κ a Φ hMr_pos Lval r hL_nn; intro d _ _
        rw [hW0, one_mul]
        have hχ : ∀ p : ℕ, chiQuad d p = 0 ∨ chiQuad d p = 1 ∨ chiQuad d p = -1 := fun p => by
          unfold chiQuad; rcases jacobiSym.trichotomy d p with h | h | h <;> simp [h]
        exact div_le_self (hnn1 (chiQuad d) hχ) (by linarith [sq_nonneg (prefixS E B X lam j 0 (chiQuad d) - y)])
      have htr1 := (abs_le.mp (htr (Ytail 1) hlen1')).2
      have hpow1 : X ^ (-(1 / 11 : ℝ)) * (Ytail 1).coeffNorm ≤ 1 := by
        calc _ ≤ X ^ (-(1 / 11 : ℝ)) * X ^ (1 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_left hcn1' (Real.rpow_nonneg hX_pos.le _)
          _ = X ^ (-(1 / 11 : ℝ) + 1 / 100) := (Real.rpow_add hX_pos _ _).symm
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have havg1 : progAvg N₀ κ a Φ M_r X Lval r (fun d => (Ytail 1).eval (chiQuad d)) ≤ 1 + C_tr := by
        have hmul := mul_le_mul_of_nonneg_left hpow1 hCtr.le
        linarith
      calc 3000 * (C₂ ^ (n - 1) * Real.exp (-(blockM H 1 : ℝ))) * _
          ≤ 3000 * (C₂ ^ (n - 1) * Real.exp (-(blockM H 1 : ℝ))) * (1 + C_tr) :=
            mul_le_mul_of_nonneg_left (le_trans hdrop havg1) (by positivity)
        _ = 3000 * (1 + C_tr) * C₂ ^ (n - 1) * Real.exp (-(blockM H 1 : ℝ)) := by ring
    · -- i ∈ [2, n] terms: use unit-interval cover + hIH at level i - 1!
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro i hi
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
      have hi_mem : i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hin⟩
      obtain ⟨hnn_i, hmean_i, hlen_i, hcn_i, hsupp_i⟩ := hYtail_props i hi_mem
      rw [progAvg_const_mul]
      -- Nonempty-free integer bound K_max := ⌈∑_{d ∈ prog} |S^{[i-1]}(d) - y|⌉ + 1
      let K_max : ℤ := ⌈∑ d ∈ coprimeProgFinset N₀ κ a X, |prefixS E B X lam j (i - 1) (chiQuad d) - y|⌉ + 1
      have hcov : progAvg N₀ κ a Φ M_r X Lval r (fun d =>
          prefixWNorm E B X u lam r j (i - 1) (chiQuad d) * (Ytail i).eval (chiQuad d) /
            (1 + (prefixS E B X lam j (i - 1) (chiQuad d) - y) ^ 2)) ≤
          10 * (M_prev / Real.sqrt H) := by
        have hpt_cov : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
            prefixWNorm E B X u lam r j (i - 1) (chiQuad d) * (Ytail i).eval (chiQuad d) /
              (1 + (prefixS E B X lam j (i - 1) (chiQuad d) - y) ^ 2) ≤
            ∑ k ∈ Finset.Icc (-K_max) K_max,
              (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
                (if |prefixS E B X lam j (i - 1) (chiQuad d) - (y + (k : ℝ))| ≤ 1 then
                  prefixWNorm E B X u lam r j (i - 1) (chiQuad d) * (Ytail i).eval (chiQuad d)
                else 0) := by
          intro d hd _
          have hχ : ∀ p : ℕ, chiQuad d p = 0 ∨ chiQuad d p = 1 ∨ chiQuad d p = -1 := fun p => by
            unfold chiQuad; rcases jacobiSym.trichotomy d p with h | h | h <;> simp [h]
          have hWY_nn : 0 ≤ prefixWNorm E B X u lam r j (i - 1) (chiQuad d) * (Ytail i).eval (chiQuad d) :=
            mul_nonneg (Finset.prod_nonneg fun k _ => div_nonneg (blockW_pos E B X u lam r j k _).le
              (blockZ_pos E B h2B hhasse X u lam r j k).le) (hnn_i (chiQuad d) hχ)
          have hbd_K : |prefixS E B X lam j (i - 1) (chiQuad d) - y| ≤ (K_max : ℝ) := by
            have h1 : |prefixS E B X lam j (i - 1) (chiQuad d) - y| ≤
                ∑ d' ∈ coprimeProgFinset N₀ κ a X, |prefixS E B X lam j (i - 1) (chiQuad d') - y| :=
              Finset.single_le_sum (f := fun d' => |prefixS E B X lam j (i - 1) (chiQuad d') - y|)
                (fun _ _ => abs_nonneg _) hd
            have h2 := Int.le_ceil (∑ d' ∈ coprimeProgFinset N₀ κ a X, |prefixS E B X lam j (i - 1) (chiQuad d') - y|)
            dsimp only [K_max]; push_cast; linarith
          have hsum := inv_one_add_sq_le_unit_sum hbd_K
          rw [div_eq_mul_one_div]
          calc _ ≤ (prefixWNorm E B X u lam r j (i - 1) (chiQuad d) * (Ytail i).eval (chiQuad d)) *
                (∑ k ∈ Finset.Icc (-K_max) K_max, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
                  (if |prefixS E B X lam j (i - 1) (chiQuad d) - (y + (k : ℝ))| ≤ 1 then (1 : ℝ) else 0)) :=
                mul_le_mul_of_nonneg_left hsum hWY_nn
            _ = _ := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
                split_ifs <;> ring
        calc _ ≤ progAvg N₀ κ a Φ M_r X Lval r (fun d => ∑ k ∈ Finset.Icc (-K_max) K_max,
              (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
                (if |prefixS E B X lam j (i - 1) (chiQuad d) - (y + (k : ℝ))| ≤ 1 then
                  prefixWNorm E B X u lam r j (i - 1) (chiQuad d) * (Ytail i).eval (chiQuad d)
                else 0)) := progAvg_mono N₀ κ a Φ hMr_pos Lval r hL_nn hpt_cov
          _ = ∑ k ∈ Finset.Icc (-K_max) K_max, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
                progAvg N₀ κ a Φ M_r X Lval r (fun d =>
                  if |prefixS E B X lam j (i - 1) (chiQuad d) - (y + (k : ℝ))| ≤ 1 then
                    prefixWNorm E B X u lam r j (i - 1) (chiQuad d) * (Ytail i).eval (chiQuad d)
                  else 0) := by
                rw [progAvg_sum]; apply Finset.sum_congr rfl; intro k _
                exact progAvg_const_mul N₀ κ a Φ M_r X Lval r _ _
          _ ≤ ∑ k ∈ Finset.Icc (-K_max) K_max, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
                (M_prev / Real.sqrt H) := by
                apply Finset.sum_le_sum; intro k _
                exact mul_le_mul_of_nonneg_left
                  (hIH (i - 1) (by omega) (by omega) (Ytail i) (hsupp_i hi2) hnn_i hmean_i hlen_i hcn_i (y + (k : ℝ)))
                  (by positivity)
          _ = (∑ k ∈ Finset.Icc (-K_max) K_max, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2)) *
                (M_prev / Real.sqrt H) := (Finset.sum_mul _ _ _).symm
          _ ≤ 10 * (M_prev / Real.sqrt H) :=
                mul_le_mul_of_nonneg_right (sum_inv_one_add_sq_int_le K_max) (by positivity)
      calc 3000 * (C₂ ^ (n - i) * Real.exp (-(blockM H i : ℝ))) * _
          ≤ 3000 * (C₂ ^ (n - i) * Real.exp (-(blockM H i : ℝ))) * (10 * (M_prev / Real.sqrt H)) :=
            mul_le_mul_of_nonneg_left hcov (by positivity)
        _ = 30000 * M_prev / Real.sqrt H * (C₂ ^ (n - i) * Real.exp (-(blockM H i : ℝ))) := by ring
  -- Step D: Independent-side telescoping error ≤ 3000 C₂^{n-1} e^{-m_1} + 30000 CU / √H * ∑ C₂^{n-i} e^{-m_i}
  have hindep_tele :
      |Y.indepMean E r * indepExp E r Sn (fun assign =>
          let χ := extAssign Sn assign
          prefixWNorm E B X u lam r j n χ * bumpF (prefixS E B X lam j n χ - y)) -
        4 * ∫ τ in (-1 : ℝ)..1, bumpKernel τ * (Ppair τ).indepMean E r| ≤
      3000 * C₂ ^ (n - 1) * Real.exp (-(blockM H 1 : ℝ)) +
      30000 * CU / Real.sqrt H * ∑ i ∈ Finset.Icc 2 n, C₂ ^ (n - i) * Real.exp (-(blockM H i : ℝ)) := by
    -- Express 4 * ∫_{-1}^1 bumpKernel τ * (Ppair τ).indepMean E r as Y.indepMean * indepExp Sn (W^{[n]} * P_int)!
    have hY_nn_m : 0 ≤ Y.indepMean E r := by
      let SY := Y.supp.biUnion Nat.primeFactors
      have hY_in : Y.supportedIn SY := fun m hm p hp => Finset.mem_biUnion.mpr ⟨m, hm, hp⟩
      have hSY_gd : ∀ p ∈ SY, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp => by
        obtain ⟨m, hm, hpm⟩ := Finset.mem_biUnion.mp hp
        have hpr := Nat.prime_of_mem_primeFactors hpm
        have hpB : p ∉ B := fun h => (Y.coprime_B m hm).2 p h (Nat.dvd_of_mem_primeFactors hpm)
        have hne2 : p ≠ 2 := fun h => hpB (h ▸ h2B)
        have := hpr.two_le; exact ⟨by omega, hhasse p hpr hpB⟩
      rw [charPoly_indepMean_eq_indepExp E r hSY_gd Y hY_in]
      have hzero : indepExp E r SY (fun _ => (0 : ℝ)) = 0 := by simp [indepExp]
      rw [← hzero]
      exact indepExp_mono E r SY hSY_gd fun assign => hY_nn _ (extAssign_values SY assign)
    have hind_int_eq :
        4 * ∫ τ in (-1 : ℝ)..1, bumpKernel τ * (Ppair τ).indepMean E r =
        Y.indepMean E r * indepExp E r Sn (fun assign =>
          let χ := extAssign Sn assign
          prefixWNorm E B X u lam r j n χ *
            ((2 * (Real.pi : ℂ))⁻¹ *
              ∫ τ in (-1 : ℝ)..1, bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                ∏ h ∈ Finset.Icc 1 n,
                  taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ))).re) := by
      -- Swap integral and finite sum over Sn → Fin 3
      have hrew : ∀ assign : Sn → Fin 3,
          let χ := extAssign Sn assign
          prefixWNorm E B X u lam r j n χ *
            ((2 * (Real.pi : ℂ))⁻¹ *
              ∫ τ in (-1 : ℝ)..1, bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                ∏ h ∈ Finset.Icc 1 n,
                  taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ))).re =
          4 * ∫ τ in (-1 : ℝ)..1, bumpKernel τ *
            (prefixWNorm E B X u lam r j n χ *
              (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                ∏ h ∈ Finset.Icc 1 n,
                  taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ))).re) := by
        intro assign; dsimp only
        have h := hPpair_int_eq (extAssign Sn assign)
        -- Use Y = 1 version: just extract directly from the integral!
        have hpull :
            (2 * (Real.pi : ℂ))⁻¹ *
              ∫ τ in (-1 : ℝ)..1, bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                ∏ h ∈ Finset.Icc 1 n,
                  taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h (extAssign Sn assign) : ℂ)) =
            (4 : ℂ) * ∫ τ in (-1 : ℝ)..1,
              ((bumpKernel τ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                ∏ h ∈ Finset.Icc 1 n,
                  taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h (extAssign Sn assign) : ℂ))) := by
          have hhat : ∀ τ : ℝ, bumpHat τ = (8 * (Real.pi : ℂ)) * ((bumpKernel τ : ℝ) : ℂ) := fun τ => by
            unfold bumpHat; push_cast; ring
          have hfun : (fun τ : ℝ => bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
              ∏ h ∈ Finset.Icc 1 n,
                taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h (extAssign Sn assign) : ℂ))) =
            fun τ : ℝ => (8 * (Real.pi : ℂ)) * (((bumpKernel τ : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                ∏ h ∈ Finset.Icc 1 n,
                  taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h (extAssign Sn assign) : ℂ)))) := by
            funext τ; rw [hhat τ]; ring
          rw [hfun, intervalIntegral.integral_const_mul, ← mul_assoc]
          congr 1; have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
          field_simp [hpi]; norm_num
        rw [hpull]
        have hcont : Continuous fun τ : ℝ =>
            ((bumpKernel τ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
              ∏ h ∈ Finset.Icc 1 n,
                taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h (extAssign Sn assign) : ℂ))) := by
          have hk : Continuous bumpKernel := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_bumpKernel t).continuousAt
          have hexp_c : Continuous fun τ : ℝ => Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) :=
            Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
          exact (Complex.continuous_ofReal.comp hk).mul (hexp_c.mul
            (continuous_finsetProd _ fun h _ => by unfold taylorPolyC; fun_prop))
        have h4re : ∀ z : ℂ, ((4 : ℂ) * z).re = 4 * z.re := fun z => by simp
        have hre_pull : ((4 : ℂ) * ∫ τ in (-1 : ℝ)..1,
            ((bumpKernel τ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
              ∏ h ∈ Finset.Icc 1 n,
                taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h (extAssign Sn assign) : ℂ)))).re =
            4 * ∫ τ in (-1 : ℝ)..1, bumpKernel τ *
              (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                ∏ h ∈ Finset.Icc 1 n,
                  taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h (extAssign Sn assign) : ℂ))).re := by
          rw [h4re]; congr 1
          have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM (hcont.intervalIntegrable (μ := MeasureTheory.volume) (-1) 1)
          simp only [Complex.reCLM_apply] at hcomm
          rw [← hcomm]
          apply intervalIntegral.integral_congr; intro τ _; simp
        rw [hre_pull, ← mul_assoc, mul_comm _ (4 : ℝ), mul_assoc, ← intervalIntegral.integral_const_mul]
        congr 1; apply intervalIntegral.integral_congr; intro τ _
        dsimp only; ring
      simp_rw [hrew]
      rw [indepExp_const_mul, ← mul_assoc, mul_comm (Y.indepMean E r) 4, mul_assoc]
      congr 1
      unfold indepExp
      rw [Finset.mul_sum]
      simp_rw [← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_finset_sum]
      · apply intervalIntegral.integral_congr; intro τ _
        -- Match with bumpKernel τ * (Ppair τ).indepMean E r!
        -- Using hPpair_mean_eq from above:
        let SY := Y.supp.biUnion Nat.primeFactors
        have hY_in : Y.supportedIn SY := fun m hm p hp => Finset.mem_biUnion.mpr ⟨m, hm, hp⟩
        have hSY_pr : ∀ p ∈ SY, p.Prime ∧ p ∉ B := fun p hp => by
          obtain ⟨m, hm, hpm⟩ := Finset.mem_biUnion.mp hp
          exact ⟨Nat.prime_of_mem_primeFactors hpm, fun hpB => (Y.coprime_B m hm).2 p hpB (Nat.dvd_of_mem_primeFactors hpm)⟩
        have hSn_le : ∀ p ∈ Sn, (p : ℝ) ≤ blockX X n := fun p hp => by
          obtain ⟨k, hk, hpk⟩ := Finset.mem_biUnion.mp hp
          exact le_trans (primeBlock_range_bounds hX hH hpk).1
            (blockX_mono hX (Finset.mem_Icc.mp hk).2)
        have hdisj : Disjoint Sn SY := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          obtain ⟨m, hm, hpm⟩ := Finset.mem_biUnion.mp hp2
          linarith [hSn_le p hp1, hY_supp m hm p hpm]
        have hmean_eq : (Ppair τ).indepMean E r = Y.indepMean E r * indepExp E r Sn (fun assign =>
            let χ := extAssign Sn assign
            prefixWNorm E B X u lam r j n χ *
              (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                ∏ h ∈ Finset.Icc 1 n,
                  taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ))).re) := by
          have hall : ∀ m : ℕ, m ≤ n →
              (polyPrefixBPair E B hB X u lam r j Y y τ m).1.supportedIn (Sn ∪ SY) ∧
              (polyPrefixBPair E B hB X u lam r j Y y τ m).2.supportedIn (Sn ∪ SY) := by
            intro m; induction m with
            | zero =>
                intro _; constructor <;>
                  exact charPolySmul_supportedIn (fun k hk => Finset.Subset.trans (hY_in k hk) Finset.subset_union_right)
            | succ m ihm =>
                intro hm; obtain ⟨h1, h2⟩ := ihm (by omega)
                have hsub_m : primeBlock B X (m + 1) ⊆ Sn ∪ SY :=
                  Finset.Subset.trans (Finset.subset_biUnion_of_mem (primeBlock B X) (Finset.mem_Icc.mpr ⟨by omega, hm⟩))
                    Finset.subset_union_left
                have hW_in : (polyBlockWNorm E B hB X u lam r j (m + 1)).supportedIn (Sn ∪ SY) :=
                  fun k hk => Finset.Subset.trans (polyBlockWNorm_supportedIn E B hB X u lam r j (m + 1) k hk) hsub_m
                have hBr_in : (polyBlockB_re E B hB X lam j (m + 1) τ).supportedIn (Sn ∪ SY) :=
                  fun k hk => Finset.Subset.trans (polyBlockB_re_supportedIn E B hB X lam j (m + 1) τ k hk) hsub_m
                have hBi_in : (polyBlockB_im E B hB X lam j (m + 1) τ).supportedIn (Sn ∪ SY) :=
                  fun k hk => Finset.Subset.trans (polyBlockB_im_supportedIn E B hB X lam j (m + 1) τ k hk) hsub_m
                constructor
                · exact charPolyAdd_supportedIn
                    (charPolyMul_supportedIn_same hB h1 (charPolyMul_supportedIn_same hB hW_in hBr_in))
                    (charPolySmul_supportedIn (charPolyMul_supportedIn_same hB h2 (charPolyMul_supportedIn_same hB hW_in hBi_in)))
                · exact charPolyAdd_supportedIn
                    (charPolyMul_supportedIn_same hB h1 (charPolyMul_supportedIn_same hB hW_in hBi_in))
                    (charPolyMul_supportedIn_same hB h2 (charPolyMul_supportedIn_same hB hW_in hBr_in))
          have hSY_gd : ∀ p ∈ SY, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp => by
            obtain ⟨hpr, hpB⟩ := hSY_pr p hp
            have hne2 : p ≠ 2 := fun h => hpB (h ▸ h2B)
            have := hpr.two_le; exact ⟨by omega, hhasse p hpr hpB⟩
          have hU_gd : ∀ p ∈ Sn ∪ SY, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp =>
            (Finset.mem_union.mp hp).elim (hSn_gd p) (hSY_gd p)
          rw [charPoly_indepMean_eq_indepExp E r hU_gd (Ppair τ) (hall n le_rfl).1,
              charPoly_indepMean_eq_indepExp E r hSY_gd Y hY_in]
          have hsplit_ev : ∀ a : (Sn ∪ SY : Finset ℕ) → Fin 3,
              (Ppair τ).eval (extAssign (Sn ∪ SY) a) =
                (prefixWNorm E B X u lam r j n (extAssign Sn (fun p => a ⟨p.1, Finset.mem_union_left SY p.2⟩)) *
                  (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                    ∏ h ∈ Finset.Icc 1 n,
                      taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) *
                        (blockS E B X lam j h (extAssign Sn (fun p => a ⟨p.1, Finset.mem_union_left SY p.2⟩)) : ℂ))).re) *
                Y.eval (extAssign SY (fun p => a ⟨p.1, Finset.mem_union_right Sn p.2⟩)) := by
            intro a; rw [hPpair_re τ (extAssign (Sn ∪ SY) a)]
            have hW_eq : prefixWNorm E B X u lam r j n (extAssign (Sn ∪ SY) a) =
                prefixWNorm E B X u lam r j n (extAssign Sn (fun p => a ⟨p.1, Finset.mem_union_left SY p.2⟩)) := by
              unfold prefixWNorm; apply Finset.prod_congr rfl; intro h hh
              apply blockWNorm_congr_block; intro p hp
              have hpSn : p ∈ Sn := Finset.mem_biUnion.mpr ⟨h, hh, hp⟩
              simp [extAssign, hpSn, Finset.mem_union_left SY hpSn]
            have hS_eq : ∀ h ∈ Finset.Icc 1 n,
                blockS E B X lam j h (extAssign (Sn ∪ SY) a) =
                blockS E B X lam j h (extAssign Sn (fun p => a ⟨p.1, Finset.mem_union_left SY p.2⟩)) := by
              intro h hh; apply blockS_congr_block; intro p hp
              have hpSn : p ∈ Sn := Finset.mem_biUnion.mpr ⟨h, hh, hp⟩
              simp [extAssign, hpSn, Finset.mem_union_left SY hpSn]
            have hY_eq : Y.eval (extAssign (Sn ∪ SY) a) =
                Y.eval (extAssign SY (fun p => a ⟨p.1, Finset.mem_union_right Sn p.2⟩)) := by
              unfold CharPoly.eval; apply Finset.sum_congr rfl; intro m hm
              congr 1; apply Finset.prod_congr rfl; intro p hp
              have hpSY : p ∈ SY := hY_in m hm hp
              simp [extAssign, hpSY, Finset.mem_union_right Sn hpSY]
            rw [hW_eq, hY_eq]
            have hprod_eq : ∏ h ∈ Finset.Icc 1 n,
                taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h (extAssign (Sn ∪ SY) a) : ℂ)) =
              ∏ h ∈ Finset.Icc 1 n,
                taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) *
                  (blockS E B X lam j h (extAssign Sn (fun p => a ⟨p.1, Finset.mem_union_left SY p.2⟩)) : ℂ)) :=
              Finset.prod_congr rfl fun h hh => by rw [hS_eq h hh]
            rw [hprod_eq]; ring
          simp_rw [hsplit_ev]
          rw [indepExp_union_disjoint E r hdisj
            (f := fun a1 => prefixWNorm E B X u lam r j n (extAssign Sn a1) *
              (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                ∏ h ∈ Finset.Icc 1 n,
                  taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h (extAssign Sn a1) : ℂ))).re)
            (g := fun a2 => Y.eval (extAssign SY a2)), mul_comm]
        dsimp only; rw [hmean_eq]; unfold indepExp; rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _; ring
      · intro a _
        have hk : Continuous bumpKernel := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_bumpKernel t).continuousAt
        have hexp_c : Continuous fun τ : ℝ => Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) :=
          Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
        have hc : Continuous fun τ : ℝ =>
            Y.indepMean E r * (∏ p : Sn, probR E r p.1 (val3 (a p))) *
              (prefixWNorm E B X u lam r j n (extAssign Sn a) *
                (bumpKernel τ * (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                  ∏ h ∈ Finset.Icc 1 n,
                    taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h (extAssign Sn a) : ℂ))).re)) :=
          continuous_const.mul (continuous_const.mul (hk.mul (Complex.continuous_re.comp (hexp_c.mul
            (continuous_finsetProd _ fun h _ => by unfold taylorPolyC; fun_prop)))))
        have hfun : (fun τ : ℝ =>
            Y.indepMean E r * ((∏ p : Sn, probR E r p.1 (val3 (a p))) *
              (bumpKernel τ * (prefixWNorm E B X u lam r j n (extAssign Sn a) *
                (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                  ∏ h ∈ Finset.Icc 1 n,
                    taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h (extAssign Sn a) : ℂ))).re)))) =
          fun τ : ℝ =>
            Y.indepMean E r * (∏ p : Sn, probR E r p.1 (val3 (a p))) *
              (prefixWNorm E B X u lam r j n (extAssign Sn a) *
                (bumpKernel τ * (Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                  ∏ h ∈ Finset.Icc 1 n,
                    taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h (extAssign Sn a) : ℂ))).re)) := by
          funext τ; ring
        rw [hfun]; exact hc.intervalIntegrable (-1) 1
    rw [hind_int_eq, ← mul_sub, abs_mul, abs_of_nonneg hY_nn_m]
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hY_mean) ?_
    -- Bound |indepExp Sn (W^{[n]} * (bumpF - P_int))| using bumpF_telescope_bound + indepExp_union_disjoint!
    have hdiff_ind :
        |indepExp E r Sn (fun assign =>
            let χ := extAssign Sn assign
            prefixWNorm E B X u lam r j n χ * bumpF (prefixS E B X lam j n χ - y)) -
          indepExp E r Sn (fun assign =>
            let χ := extAssign Sn assign
            prefixWNorm E B X u lam r j n χ *
              ((2 * (Real.pi : ℂ))⁻¹ *
                ∫ τ in (-1 : ℝ)..1, bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                  ∏ h ∈ Finset.Icc 1 n,
                    taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ))).re)| ≤
        ∑ i ∈ Finset.Icc 1 n,
          3000 * indepExp E r Sn (fun assign =>
            let χ := extAssign Sn assign
            prefixWNorm E B X u lam r j n χ *
              ((polyBlockR E B hB X lam j i 3).eval χ *
                ∏ h ∈ Finset.Icc (i + 1) n, (polyBlockU E B hB X lam j h 2 3).eval χ) /
              (1 + (prefixS E B X lam j (i - 1) χ - y) ^ 2)) := by
      have hsub_ind :
          indepExp E r Sn (fun assign =>
              let χ := extAssign Sn assign
              prefixWNorm E B X u lam r j n χ * bumpF (prefixS E B X lam j n χ - y)) -
            indepExp E r Sn (fun assign =>
              let χ := extAssign Sn assign
              prefixWNorm E B X u lam r j n χ *
                ((2 * (Real.pi : ℂ))⁻¹ *
                  ∫ τ in (-1 : ℝ)..1, bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                    ∏ h ∈ Finset.Icc 1 n,
                      taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ))).re) =
          indepExp E r Sn (fun assign =>
            let χ := extAssign Sn assign
            prefixWNorm E B X u lam r j n χ *
              (bumpF (prefixS E B X lam j n χ - y) -
                ((2 * (Real.pi : ℂ))⁻¹ *
                  ∫ τ in (-1 : ℝ)..1, bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                    ∏ h ∈ Finset.Icc 1 n,
                      taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ))).re)) := by
        unfold indepExp; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a _; ring
      rw [hsub_ind]
      have habs : |indepExp E r Sn (fun assign =>
          let χ := extAssign Sn assign
          prefixWNorm E B X u lam r j n χ *
            (bumpF (prefixS E B X lam j n χ - y) -
              ((2 * (Real.pi : ℂ))⁻¹ *
                ∫ τ in (-1 : ℝ)..1, bumpHat τ * Complex.exp (-Complex.I * (τ : ℂ) * (y : ℂ)) *
                  ∏ h ∈ Finset.Icc 1 n,
                    taylorPolyC (blockM H h) (Complex.I * (τ : ℂ) * (blockS E B X lam j h χ : ℂ))).re))| ≤
          indepExp E r Sn (fun assign =>
            let χ := extAssign Sn assign
            ∑ i ∈ Finset.Icc 1 n,
              3000 * (prefixWNorm E B X u lam r j n χ *
                ((polyBlockR E B hB X lam j i 3).eval χ *
                  ∏ h ∈ Finset.Icc (i + 1) n, (polyBlockU E B hB X lam j h 2 3).eval χ) /
                (1 + (prefixS E B X lam j (i - 1) χ - y) ^ 2))) := by
        unfold indepExp
        calc |∑ a : Sn → Fin 3, _|
            ≤ ∑ a : Sn → Fin 3, |(∏ p : Sn, probR E r p.1 (val3 (a p))) * _| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a : Sn → Fin 3, (∏ p : Sn, probR E r p.1 (val3 (a p))) * _ := by
              apply Finset.sum_le_sum; intro a _
              have hpr_nn : 0 ≤ ∏ p : Sn, probR E r p.1 (val3 (a p)) :=
                Finset.prod_nonneg fun p _ => probR_nonneg E r (hSn_gd p.1 p.2).1 (hSn_gd p.1 p.2).2 _
              have hW_nn : 0 ≤ prefixWNorm E B X u lam r j n (extAssign Sn a) :=
                Finset.prod_nonneg fun k _ => div_nonneg (blockW_pos E B X u lam r j k _).le
                  (blockZ_pos E B h2B hhasse X u lam r j k).le
              rw [abs_mul, abs_of_nonneg hpr_nn, abs_mul, abs_of_nonneg hW_nn]
              apply mul_le_mul_of_nonneg_left _ hpr_nn
              refine le_trans (mul_le_mul_of_nonneg_left (bumpF_telescope_bound E B hB (by linarith) lam j n y (extAssign Sn a)) hW_nn) ?_
              rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _; apply le_of_eq; ring
      refine le_trans habs (le_of_eq ?_)
      unfold indepExp
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro a _; ring
    refine le_trans hdiff_ind ?_
    have hIcc_split : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_split, Finset.sum_insert (by simp)]
    -- Factor each term i ∈ [1, n] across S_{i-1} ∪ S_{i..n} via indepExp_union_disjoint!
    have hfac_i : ∀ i ∈ Finset.Icc 1 n,
        indepExp E r Sn (fun assign =>
          let χ := extAssign Sn assign
          prefixWNorm E B X u lam r j n χ *
            ((polyBlockR E B hB X lam j i 3).eval χ *
              ∏ h ∈ Finset.Icc (i + 1) n, (polyBlockU E B hB X lam j h 2 3).eval χ) /
            (1 + (prefixS E B X lam j (i - 1) χ - y) ^ 2)) ≤
        (C₂ ^ (n - i) * Real.exp (-(blockM H i : ℝ))) *
          indepExp E r ((Finset.Icc 1 (i - 1)).biUnion (primeBlock B X)) (fun assign =>
            let χ := extAssign ((Finset.Icc 1 (i - 1)).biUnion (primeBlock B X)) assign
            prefixWNorm E B X u lam r j (i - 1) χ / (1 + (prefixS E B X lam j (i - 1) χ - y) ^ 2)) := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
      let S1 := (Finset.Icc 1 (i - 1)).biUnion (primeBlock B X)
      let S2 := (Finset.Icc i n).biUnion (primeBlock B X)
      have hSn_eq : Sn = S1 ∪ S2 := by
        dsimp only [Sn, S1, S2]
        rw [← Finset.union_biUnion]
        congr 1; ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        obtain ⟨k1, hk1, hpk1⟩ := Finset.mem_biUnion.mp hp1
        obtain ⟨k2, hk2, hpk2⟩ := Finset.mem_biUnion.mp hp2
        have hk1_1 : 1 ≤ k1 := (Finset.mem_Icc.mp hk1).1
        have hk2_1 : 1 ≤ k2 := by have := (Finset.mem_Icc.mp hk2).1; omega
        have hne : k1 ≠ k2 := by have := (Finset.mem_Icc.mp hk1).2; have := (Finset.mem_Icc.mp hk2).1; omega
        exact Finset.disjoint_left.mp (primeBlock_disjoint B hX hk1_1 hk2_1 hne) hpk1 hpk2
      let P_tail : CharPoly B := charPolyMul hB
        (charPolyMul hB (polyBlockWNorm E B hB X u lam r j i) (polyBlockR E B hB X lam j i 3))
        (charPolyIccProd hB (i + 1) n fun h =>
          charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockU E B hB X lam j h 2 3))
      have hPt_in : P_tail.supportedIn S2 := by
        have h1 : (charPolyMul hB (polyBlockWNorm E B hB X u lam r j i) (polyBlockR E B hB X lam j i 3)).supportedIn S2 :=
          fun m hm => Finset.Subset.trans (charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
            (polyBlockR_supportedIn _ _ _ _ _ _ _ _) m hm)
            (Finset.subset_biUnion_of_mem (primeBlock B X) (Finset.mem_Icc.mpr ⟨le_rfl, hin⟩))
        have h2 : (charPolyIccProd hB (i + 1) n fun h =>
            charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockU E B hB X lam j h 2 3)).supportedIn S2 :=
          fun m hm => Finset.Subset.trans
            (charPolyIccProd_supportedIn hB (i + 1) n _ (primeBlock B X) (fun h _ =>
              charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
                (polyBlockU_supportedIn _ _ _ _ _ _ _ _ _)) m hm)
            (Finset.biUnion_subset_biUnion_of_subset_left _ fun k hk =>
              Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega, (Finset.mem_Icc.mp hk).2⟩)
        exact charPolyMul_supportedIn_same hB h1 h2
      have hPt_mean : P_tail.indepMean E r ≤ C₂ ^ (n - i) * Real.exp (-(blockM H i : ℝ)) := by
        have hdisj_i : Disjoint (primeBlock B X i) ((Finset.Icc (i + 1) n).biUnion (primeBlock B X)) := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          obtain ⟨h, hh, hph⟩ := Finset.mem_biUnion.mp hp2
          have hh1 : 1 ≤ h := by have := (Finset.mem_Icc.mp hh).1; omega
          have hne : i ≠ h := by have := (Finset.mem_Icc.mp hh).1; omega
          exact Finset.disjoint_left.mp (primeBlock_disjoint B hX (by omega) hh1 hne) hp1 hph
        rw [charPolyMul_indepMean_of_disjoint E r hB h2B hhasse
              (charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _) (polyBlockR_supportedIn _ _ _ _ _ _ _ _))
              (charPolyIccProd_supportedIn hB (i + 1) n _ (primeBlock B X) fun h _ =>
                charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _) (polyBlockU_supportedIn _ _ _ _ _ _ _ _ _))
              (fun p hp => primeBlock_mem_props hp)
              (fun p hp => by obtain ⟨h, _, hph⟩ := Finset.mem_biUnion.mp hp; exact primeBlock_mem_props hph)
              hdisj_i,
            charPolyIccProd_indepMean E r hB h2B hhasse hX hH (i + 1) n (by omega) _
              (fun h _ => charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
                (polyBlockU_supportedIn _ _ _ _ _ _ _ _ _))]
        have h1 := (hmean i hi).1
        have h2 : ∏ h ∈ Finset.Icc (i + 1) n,
            (charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockU E B hB X lam j h 2 3)).indepMean E r ≤
            C₂ ^ (n - i) := by
          have hcard : (Finset.Icc (i + 1) n).card = n - i := by rw [Nat.card_Icc]; omega
          calc _ ≤ C₂ ^ (Finset.Icc (i + 1) n).card := by
                apply prod_le_const_pow _ _ C₂ (by linarith)
                · intro h _
                  rw [charPoly_indepMean_eq_indepExp E r (fun p hp => primeBlock_good h2B hhasse hp) _
                    (charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
                      (polyBlockU_supportedIn _ _ _ _ _ _ _ _ _))]
                  have hz : indepExp E r (primeBlock B X h) (fun _ => (0 : ℝ)) = 0 := by simp [indepExp]
                  rw [← hz]; exact indepExp_mono E r _ (fun p hp => primeBlock_good h2B hhasse hp) fun assign => by
                    rw [charPolyMul_eval, polyBlockWNorm_eval]
                    exact mul_nonneg (div_nonneg (blockW_pos E B X u lam r j h _).le
                      (blockZ_pos E B h2B hhasse X u lam r j h).le)
                      (polyBlockU_nonneg E B hB X lam j h (by norm_num) (by norm_num) _ (extAssign_values _ assign))
                · intro h hh
                  exact (hmean h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)).2
                    (by have := (Finset.mem_Icc.mp hh).1; omega)
            _ = C₂ ^ (n - i) := by rw [hcard]
        have h2_nn : 0 ≤ ∏ h ∈ Finset.Icc (i + 1) n,
            (charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockU E B hB X lam j h 2 3)).indepMean E r := by
          apply Finset.prod_nonneg; intro h _
          rw [charPoly_indepMean_eq_indepExp E r (fun p hp => primeBlock_good h2B hhasse hp) _
            (charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
              (polyBlockU_supportedIn _ _ _ _ _ _ _ _ _))]
          have hz : indepExp E r (primeBlock B X h) (fun _ => (0 : ℝ)) = 0 := by simp [indepExp]
          rw [← hz]; exact indepExp_mono E r _ (fun p hp => primeBlock_good h2B hhasse hp) fun assign => by
            rw [charPolyMul_eval, polyBlockWNorm_eval]
            exact mul_nonneg (div_nonneg (blockW_pos E B X u lam r j h _).le
              (blockZ_pos E B h2B hhasse X u lam r j h).le)
              (polyBlockU_nonneg E B hB X lam j h (by norm_num) (by norm_num) _ (extAssign_values _ assign))
        calc _ ≤ Real.exp (-(blockM H i : ℝ)) * C₂ ^ (n - i) := mul_le_mul h1 h2 h2_nn (Real.exp_pos _).le
          _ = C₂ ^ (n - i) * Real.exp (-(blockM H i : ℝ)) := mul_comm _ _
      have hfactor :
          indepExp E r Sn (fun assign =>
            let χ := extAssign Sn assign
            prefixWNorm E B X u lam r j n χ *
              ((polyBlockR E B hB X lam j i 3).eval χ *
                ∏ h ∈ Finset.Icc (i + 1) n, (polyBlockU E B hB X lam j h 2 3).eval χ) /
              (1 + (prefixS E B X lam j (i - 1) χ - y) ^ 2)) =
          indepExp E r S1 (fun assign =>
            let χ := extAssign S1 assign
            prefixWNorm E B X u lam r j (i - 1) χ / (1 + (prefixS E B X lam j (i - 1) χ - y) ^ 2)) *
          P_tail.indepMean E r := by
        have hS2_gd : ∀ p ∈ S2, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp => by
          obtain ⟨k, _, hpk⟩ := Finset.mem_biUnion.mp hp; exact primeBlock_good h2B hhasse hpk
        rw [hSn_eq, charPoly_indepMean_eq_indepExp E r hS2_gd P_tail hPt_in, ← indepExp_union_disjoint E r hdisj]
        congr 1; funext assign; dsimp only
        have hW_split : prefixWNorm E B X u lam r j n (extAssign (S1 ∪ S2) assign) =
            prefixWNorm E B X u lam r j (i - 1) (extAssign S1 (fun p => assign ⟨p.1, Finset.mem_union_left S2 p.2⟩)) *
            ∏ h ∈ Finset.Icc i n, blockWNorm E B X u lam r j h
              (extAssign S2 (fun p => assign ⟨p.1, Finset.mem_union_right S1 p.2⟩)) := by
          unfold prefixWNorm
          have hd : Disjoint (Finset.Icc 1 (i - 1)) (Finset.Icc i n) := by
            rw [Finset.disjoint_left]; intro k h1 h2
            have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
          have hu : Finset.Icc 1 (i - 1) ∪ Finset.Icc i n = Finset.Icc 1 n := by
            ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
          rw [← hu, Finset.prod_union hd]
          congr 1
          · apply Finset.prod_congr rfl; intro h hh; apply blockWNorm_congr_block; intro p hp
            have hp1 : p ∈ S1 := Finset.mem_biUnion.mpr ⟨h, hh, hp⟩
            simp [extAssign, hp1, Finset.mem_union_left S2 hp1]
          · apply Finset.prod_congr rfl; intro h hh; apply blockWNorm_congr_block; intro p hp
            have hp2 : p ∈ S2 := Finset.mem_biUnion.mpr ⟨h, hh, hp⟩
            simp [extAssign, hp2, Finset.mem_union_right S1 hp2]
        have hS_prev : prefixS E B X lam j (i - 1) (extAssign (S1 ∪ S2) assign) =
            prefixS E B X lam j (i - 1) (extAssign S1 (fun p => assign ⟨p.1, Finset.mem_union_left S2 p.2⟩)) := by
          unfold prefixS; apply Finset.sum_congr rfl; intro h hh; apply blockS_congr_block; intro p hp
          have hp1 : p ∈ S1 := Finset.mem_biUnion.mpr ⟨h, hh, hp⟩
          simp [extAssign, hp1, Finset.mem_union_left S2 hp1]
        have hPt_eq : P_tail.eval (extAssign S2 (fun p => assign ⟨p.1, Finset.mem_union_right S1 p.2⟩)) =
            (∏ h ∈ Finset.Icc i n, blockWNorm E B X u lam r j h
              (extAssign S2 (fun p => assign ⟨p.1, Finset.mem_union_right S1 p.2⟩))) *
            ((polyBlockR E B hB X lam j i 3).eval (extAssign (S1 ∪ S2) assign) *
              ∏ h ∈ Finset.Icc (i + 1) n, (polyBlockU E B hB X lam j h 2 3).eval (extAssign (S1 ∪ S2) assign)) := by
          dsimp only [P_tail]
          rw [charPolyMul_eval, charPolyMul_eval, polyBlockWNorm_eval, charPolyIccProd_eval]
          have hIcc_i : Finset.Icc i n = insert i (Finset.Icc (i + 1) n) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc_i, Finset.prod_insert (by simp)]
          have hprod_U : ∏ h ∈ Finset.Icc (i + 1) n,
              (charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockU E B hB X lam j h 2 3)).eval
                (extAssign S2 (fun p => assign ⟨p.1, Finset.mem_union_right S1 p.2⟩)) =
              (∏ h ∈ Finset.Icc (i + 1) n, blockWNorm E B X u lam r j h
                (extAssign S2 (fun p => assign ⟨p.1, Finset.mem_union_right S1 p.2⟩))) *
              (∏ h ∈ Finset.Icc (i + 1) n, (polyBlockU E B hB X lam j h 2 3).eval (extAssign (S1 ∪ S2) assign)) := by
            rw [← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl; intro h hh
            rw [charPolyMul_eval, polyBlockWNorm_eval]
            congr 1; rw [polyBlockU_eval, polyBlockU_eval, polyBlockR_eval, polyBlockR_eval]
            have hSh : blockS E B X lam j h (extAssign S2 (fun p => assign ⟨p.1, Finset.mem_union_right S1 p.2⟩)) =
                blockS E B X lam j h (extAssign (S1 ∪ S2) assign) := by
              apply blockS_congr_block; intro p hp
              have hp2 : p ∈ S2 := Finset.mem_biUnion.mpr ⟨h, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩, hp⟩
              simp [extAssign, hp2, Finset.mem_union_right S1 hp2]
            rw [hSh]
          have hRi : (polyBlockR E B hB X lam j i 3).eval (extAssign S2 (fun p => assign ⟨p.1, Finset.mem_union_right S1 p.2⟩)) =
              (polyBlockR E B hB X lam j i 3).eval (extAssign (S1 ∪ S2) assign) := by
            rw [polyBlockR_eval, polyBlockR_eval]
            have hSi : blockS E B X lam j i (extAssign S2 (fun p => assign ⟨p.1, Finset.mem_union_right S1 p.2⟩)) =
                blockS E B X lam j i (extAssign (S1 ∪ S2) assign) := by
              apply blockS_congr_block; intro p hp
              have hp2 : p ∈ S2 := Finset.mem_biUnion.mpr ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hin⟩, hp⟩
              simp [extAssign, hp2, Finset.mem_union_right S1 hp2]
            rw [hSi]
          rw [hprod_U, hRi]; ring
        rw [hW_split, hS_prev, hPt_eq]; ring
      rw [hfactor, mul_comm]
      have hS1_gd : ∀ p ∈ S1, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp => by
        obtain ⟨k, _, hpk⟩ := Finset.mem_biUnion.mp hp; exact primeBlock_good h2B hhasse hpk
      have hS1_nn : 0 ≤ indepExp E r S1 (fun assign =>
          let χ := extAssign S1 assign
          prefixWNorm E B X u lam r j (i - 1) χ / (1 + (prefixS E B X lam j (i - 1) χ - y) ^ 2)) := by
        have hz : indepExp E r S1 (fun _ => (0 : ℝ)) = 0 := by simp [indepExp]
        rw [← hz]; exact indepExp_mono E r S1 hS1_gd fun a => div_nonneg
          (Finset.prod_nonneg fun k _ => div_nonneg (blockW_pos E B X u lam r j k _).le
            (blockZ_pos E B h2B hhasse X u lam r j k).le) (by positivity)
      exact mul_le_mul_of_nonneg_right hPt_mean hS1_nn
    refine add_le_add ?_ ?_
    · -- i = 1 on indepExp side: S_0 = ∅, so indepExp S_0 (1 / (1 + y²)) ≤ 1!
      have h1 := hfac_i 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
      have hS0 : (Finset.Icc 1 (1 - 1)).biUnion (primeBlock B X) = ∅ := by simp
      have hW0 : ∀ χ : ℕ → ℤ, prefixWNorm E B X u lam r j 0 χ = 1 := fun χ => by
        unfold prefixWNorm; simp [Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0))]
      have hind0 : indepExp E r ∅ (fun assign =>
          let χ := extAssign ∅ assign
          prefixWNorm E B X u lam r j 0 χ / (1 + (prefixS E B X lam j 0 χ - y) ^ 2)) ≤ 1 := by
        have h1_eq : indepExp E r ∅ (fun _ => (1 : ℝ)) = 1 := indepExp_one E r ∅ (by simp)
        rw [← h1_eq]
        exact indepExp_mono E r ∅ (by simp) fun a => by
          dsimp only; rw [hW0]; exact div_le_self zero_le_one (by linarith [sq_nonneg (prefixS E B X lam j 0 (extAssign ∅ a) - y)])
      rw [hS0, Nat.sub_self] at h1
      calc 3000 * _ ≤ 3000 * (C₂ ^ (n - 1) * Real.exp (-(blockM H 1 : ℝ)) * 1) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hind0 (by positivity))) (by norm_num)
        _ = 3000 * C₂ ^ (n - 1) * Real.exp (-(blockM H 1 : ℝ)) := by ring
    · -- i ∈ [2, n] on indepExp side: unit-interval cover + hunit_indep (i - 1)!
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro i hi
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
      have h1 := hfac_i i (Finset.mem_Icc.mpr ⟨by omega, hin⟩)
      let Sm := (Finset.Icc 1 (i - 1)).biUnion (primeBlock B X)
      have hSm_gd : ∀ p ∈ Sm, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp => by
        obtain ⟨k, _, hpk⟩ := Finset.mem_biUnion.mp hp; exact primeBlock_good h2B hhasse hpk
      let K_max : ℤ := ⌈∑ a : Sm → Fin 3, |prefixS E B X lam j (i - 1) (extAssign Sm a) - y|⌉ + 1
      have hcov_ind : indepExp E r Sm (fun assign =>
          let χ := extAssign Sm assign
          prefixWNorm E B X u lam r j (i - 1) χ / (1 + (prefixS E B X lam j (i - 1) χ - y) ^ 2)) ≤
          10 * (CU / Real.sqrt H) := by
        have hpt : ∀ assign : Sm → Fin 3,
            let χ := extAssign Sm assign
            prefixWNorm E B X u lam r j (i - 1) χ / (1 + (prefixS E B X lam j (i - 1) χ - y) ^ 2) ≤
            ∑ k ∈ Finset.Icc (-K_max) K_max,
              (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
                (if |prefixS E B X lam j (i - 1) χ - (y + (k : ℝ))| ≤ 1 then
                  prefixWNorm E B X u lam r j (i - 1) χ else 0) := by
          intro assign; dsimp only
          have hW_nn : 0 ≤ prefixWNorm E B X u lam r j (i - 1) (extAssign Sm assign) :=
            Finset.prod_nonneg fun k _ => div_nonneg (blockW_pos E B X u lam r j k _).le
              (blockZ_pos E B h2B hhasse X u lam r j k).le
          have hbd_K : |prefixS E B X lam j (i - 1) (extAssign Sm assign) - y| ≤ (K_max : ℝ) := by
            have h1 := Finset.single_le_sum (f := fun a : Sm → Fin 3 =>
              |prefixS E B X lam j (i - 1) (extAssign Sm a) - y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ assign)
            have h2 := Int.le_ceil (∑ a : Sm → Fin 3, |prefixS E B X lam j (i - 1) (extAssign Sm a) - y|)
            dsimp only [K_max]; push_cast; linarith
          rw [div_eq_mul_one_div]
          calc _ ≤ prefixWNorm E B X u lam r j (i - 1) (extAssign Sm assign) *
                ∑ k ∈ Finset.Icc (-K_max) K_max, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
                  (if |prefixS E B X lam j (i - 1) (extAssign Sm assign) - (y + (k : ℝ))| ≤ 1 then (1 : ℝ) else 0) :=
                mul_le_mul_of_nonneg_left (inv_one_add_sq_le_unit_sum hbd_K) hW_nn
            _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; split_ifs <;> ring
        have hswap_sum :
            indepExp E r Sm (fun assign => ∑ k ∈ Finset.Icc (-K_max) K_max,
              (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
                (if |prefixS E B X lam j (i - 1) (extAssign Sm assign) - (y + (k : ℝ))| ≤ 1 then
                  prefixWNorm E B X u lam r j (i - 1) (extAssign Sm assign) else 0)) =
            ∑ k ∈ Finset.Icc (-K_max) K_max, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
              indepExp E r Sm (fun assign =>
                if |prefixS E B X lam j (i - 1) (extAssign Sm assign) - (y + (k : ℝ))| ≤ 1 then
                  prefixWNorm E B X u lam r j (i - 1) (extAssign Sm assign) else 0) := by
          unfold indepExp; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro a _; ring
        calc _ ≤ _ := indepExp_mono E r Sm hSm_gd hpt
          _ = _ := hswap_sum
          _ ≤ ∑ k ∈ Finset.Icc (-K_max) K_max, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
                (CU / Real.sqrt H) := by
                apply Finset.sum_le_sum; intro k _
                exact mul_le_mul_of_nonneg_left (hunit_indep (i - 1) (by omega) (by omega) (y + (k : ℝ))) (by positivity)
          _ = (∑ k ∈ Finset.Icc (-K_max) K_max, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2)) * (CU / Real.sqrt H) :=
                (Finset.sum_mul _ _ _).symm
          _ ≤ 10 * (CU / Real.sqrt H) := mul_le_mul_of_nonneg_right (sum_inv_one_add_sq_int_le K_max) (by positivity)
      calc 3000 * _ ≤ 3000 * (C₂ ^ (n - i) * Real.exp (-(blockM H i : ℝ)) * (10 * (CU / Real.sqrt H))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hcov_ind (by positivity))) (by norm_num)
        _ = 30000 * CU / Real.sqrt H * (C₂ ^ (n - i) * Real.exp (-(blockM H i : ℝ))) := by ring
  -- Combine Steps A, C, D by triangle inequality!
  set A_val := progAvg N₀ κ a Φ M_r X Lval r (fun d =>
    prefixWNorm E B X u lam r j n (chiQuad d) * Y.eval (chiQuad d) *
      bumpF (prefixS E B X lam j n (chiQuad d) - y))
  set B_val := progAvg N₀ κ a Φ M_r X Lval r (fun d => 4 * ∫ τ in (-1 : ℝ)..1, bumpKernel τ * (Ppair τ).eval (chiQuad d))
  set C_val := 4 * ∫ τ in (-1 : ℝ)..1, bumpKernel τ * (Ppair τ).indepMean E r
  set D_val := Y.indepMean E r * indepExp E r Sn (fun assign =>
    let χ := extAssign Sn assign
    prefixWNorm E B X u lam r j n χ * bumpF (prefixS E B X lam j n χ - y))
  have htri : |A_val - D_val| ≤ |A_val - B_val| + |B_val - C_val| + |D_val - C_val| := by
    have heq : A_val - D_val = (A_val - B_val) + (B_val - C_val) - (D_val - C_val) := by ring
    rw [heq]
    linarith [abs_sub ((A_val - B_val) + (B_val - C_val)) (D_val - C_val), abs_add_le (A_val - B_val) (B_val - C_val)]
  have hcomb :
      3000 * (1 + C_tr) * C₂ ^ (n - 1) * Real.exp (-(blockM H 1 : ℝ)) +
        3000 * C₂ ^ (n - 1) * Real.exp (-(blockM H 1 : ℝ)) =
      3000 * (2 + C_tr) * C₂ ^ (n - 1) * Real.exp (-(blockM H 1 : ℝ)) := by ring
  have hcomb2 :
      30000 * M_prev / Real.sqrt H * ∑ i ∈ Finset.Icc 2 n, C₂ ^ (n - i) * Real.exp (-(blockM H i : ℝ)) +
      30000 * CU / Real.sqrt H * ∑ i ∈ Finset.Icc 2 n, C₂ ^ (n - i) * Real.exp (-(blockM H i : ℝ)) =
      30000 * (M_prev + CU) / Real.sqrt H * ∑ i ∈ Finset.Icc 2 n, C₂ ^ (n - i) * Real.exp (-(blockM H i : ℝ)) := by ring
  linarith

/-! ## 4. Full proof of Lemma 5.1 (`lem:local`, Localized transfer) -/

set_option maxHeartbeats 3200000 in
/-- Full proof of **Lemma 5.1 (`lem:local`, Localized transfer)**. -/
theorem lem_5_1_localized_transfer_proof (E : ShortEllipticCurve) (B : Finset ℕ)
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
  have hB := rs.hB_prime
  have h2B := rs.h2B
  obtain ⟨δ_41, cZ, CZ, CU, hδ41_pos, hcZ_pos, hcZ_le, hCU_pos, h41_13, _, h41_clt⟩ :=
    lem_4_1_independent_proof E B hB h2B hhasse hcp primes hK
  obtain ⟨C_tr0, hCtr0_pos, htr0⟩ := charPoly_transfer E B h2B hhasse N₀ κ a Φ Lval rs 0
  obtain ⟨C_tr1, hCtr1_pos, htr1⟩ := charPoly_transfer E B h2B hhasse N₀ κ a Φ Lval rs 1
  let C_tr : ℝ := max C_tr0 C_tr1
  have hCtr_pos : 0 < C_tr := lt_of_lt_of_le hCtr0_pos (le_max_left _ _)
  have htr : ∀ (r : Fin 2) (X : ℝ), 2 ≤ X → ∀ P : CharPoly B, (P.length : ℝ) ≤ X ^ (1 / 100 : ℝ) →
      let M_r := (if r = 0 then rs.c0 else rs.c1) * X
      |progAvg N₀ κ a Φ M_r X Lval r (fun d => P.eval (chiQuad d)) - P.indepMean E r| ≤
        C_tr * X ^ (-(1 / 11 : ℝ)) * P.coeffNorm := by
    intro r X hX P hlen
    have hPnn : 0 ≤ P.coeffNorm := Finset.sum_nonneg fun _ _ => abs_nonneg _
    fin_cases r
    · exact le_trans (htr0 X hX P hlen)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)) hPnn)
    · exact le_trans (htr1 X hX P hlen)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)) hPnn)
  let C₀ : ℝ := 2 * (K + 1) * Real.exp 2
  have hC0_ge1 : 1 ≤ C₀ := by
    dsimp only [C₀]; have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num); nlinarith
  obtain ⟨δ_m, C₂, C₅, hδm_pos, hδm_le14, hC2_ge1, hC5_ge1, hmean_all⟩ :=
    polyBlock_mean_bounds E B hB h2B hhasse hcp primes hK (C_R := 3) (C_U := 2) (C₀ := C₀)
      (by norm_num) (by norm_num) hC0_ge1
  obtain ⟨δ_sz, hδsz_pos, hδsz_le14, hsz_all⟩ :=
    polyBlock_size_bounds E B hB h2B hhasse hcp primes hK (C_R := 3) (C_U := 2) (C₀ := C₀)
      (by norm_num) (by norm_num) hC0_ge1
  let C₃ : ℝ := 40
  let C_unit : ℝ := 2 * (50000 * CU + CU + 2) + 2
  have hCunit_pos : 0 < C_unit := by dsimp only [C_unit]; positivity
  -- Choose δ₀ small enough that:
  -- 1. δ₀ ≤ min δ_41 (min δ_m δ_sz) (hence ≤ 1/4)
  -- 2. 40 * 12 * δ₀^(1/4) ≤ 9 / 1000 (so b_0 ≤ 1/100!)
  -- 3. δ₀^(-3/4) ≥ max (2 * (log (max C₂ (2 * C₅)) + 1)) (log (240000) + 1)
  let M_req : ℝ := max (2 * (Real.log (max C₂ (2 * C₅)) + 1)) (Real.log 240000 + 4)
  have hMreq_pos : 0 < M_req := by
    have : 0 ≤ Real.log (max C₂ (2 * C₅)) := Real.log_nonneg (le_trans hC2_ge1 (le_max_left _ _))
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let δ₀ : ℝ := min (min δ_41 (min δ_m δ_sz)) (min ((9 / 480000 : ℝ) ^ 4) (M_req ^ (-(4 / 3 : ℝ))))
  have hδ0_pos : 0 < δ₀ := by
    refine lt_min (lt_min hδ41_pos (lt_min hδm_pos hδsz_pos))
      (lt_min (by positivity) (Real.rpow_pos_of_pos hMreq_pos _))
  have hδ0_le14 : δ₀ ≤ 1 / 4 := le_trans (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))) hδm_le14
  -- Helper: for any 0 < δ ≤ δ₀, b_0 ≤ 1/100 and geometric sums are small!
  have hδ_b0 : ∀ (δ H : ℝ), 0 < δ → δ ≤ δ₀ → 240 ≤ H →
      (1 / 1000 : ℝ) + 40 * ∑ i ∈ Finset.Icc 1 (blockJ H δ), blockTheta H i * (blockM H i : ℝ) ≤ 1 / 100 := by
    intro δ H hδ_pos hδ_le hH
    by_cases hHδ : H ^ (-(4 : ℤ)) ≤ δ
    · have hsum := sum_blockTheta_mul_blockM_le (by linarith) hδ_pos (le_trans hδ_le (le_trans hδ0_le14 (by norm_num))) hHδ
      have hδ14 : δ ^ (1 / 4 : ℝ) ≤ 9 / 480000 := by
        have hle : δ ≤ (9 / 480000 : ℝ) ^ 4 := le_trans hδ_le (le_trans (min_le_right _ _) (min_le_left _ _))
        have h1 := Real.rpow_le_rpow hδ_pos.le hle (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)] at h1
        norm_num at h1; linarith
      linarith
    · have hJ0 : blockJ H δ = 0 := by unfold blockJ; rw [if_neg hHδ]
      rw [hJ0, Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0)), Finset.sum_empty]; norm_num
  have hδ_Mreq : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → M_req ≤ δ ^ (-(3 / 4 : ℝ)) := by
    intro δ hδ_pos hδ_le
    have hle : δ ≤ M_req ^ (-(4 / 3 : ℝ)) := le_trans hδ_le (le_trans (min_le_right _ _) (min_le_right _ _))
    have h1 := Real.rpow_le_rpow_of_nonpos hδ_pos hle (by norm_num : (-(3 / 4 : ℝ)) ≤ 0)
    rw [← Real.rpow_mul hMreq_pos.le] at h1
    have : (-(4 / 3 : ℝ)) * (-(3 / 4 : ℝ)) = 1 := by norm_num
    rw [this, Real.rpow_one] at h1; exact h1
  -- Prove Part 1 first (as a reusable `have hPart1` so Part 2 can call it directly!)
  have hPart1 :
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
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
                  else 0) ≤ C_unit / Real.sqrt H := by
    intro δ hδ_pos hδ_le
    obtain ⟨X₁, hX1_16, h41_X⟩ := h41_13 δ hδ_pos (le_trans hδ_le (le_trans (min_le_left _ _) (min_le_left _ _)))
    obtain ⟨X₂, hX2_16, hm_X⟩ := hmean_all δ hδ_pos (le_trans hδ_le (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    obtain ⟨X₃, hX3_16, hsz_X⟩ := hsz_all δ hδ_pos (le_trans hδ_le (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
    -- Choose X₀ large enough that:
    -- 1. H ≥ 240
    -- 2. 2 * 2^J * X^(1/100) ≤ X^(1/50) (since J ≤ 1 + 6 log H, 2^{J+1} ≤ X^{1/100})
    -- 3. 16 * C_tr * X^(-1/15) + 3000 * (2 + C_tr) * C₂^J * exp(-H^3) ≤ 1 / √H
    let H_req : ℝ := max 240 (max (Real.log (1 + 3000 * (2 + C_tr)) + 10 * Real.log C₂ + 20)
      (Real.log (1 + 32 * C_tr) + 20))
    let X₀ : ℝ := max (max X₁ (max X₂ X₃)) (Real.exp (Real.exp H_req))
    refine ⟨X₀, le_trans hX1_16 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
    intro X hX u lam hu0 huK hlam0 hlam1 r H J M_r j
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX2 : X₂ ≤ X := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hX
    have hX3 : X₃ ≤ X := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hX
    have hX16 : 16 ≤ X := le_trans hX1_16 hX1
    have hX_pos : 0 < X := by linarith
    have hH_ge : H_req ≤ H := by
      have h1 : Real.exp (Real.exp H_req) ≤ X := le_trans (le_max_right _ _) hX
      have h2 : Real.exp H_req ≤ Real.log X := by have := Real.log_le_log (Real.exp_pos _) h1; simpa using this
      have := Real.log_le_log (Real.exp_pos _) h2; simpa [H, logLog] using this
    have hH240 : 240 ≤ H := le_trans (le_max_left _ _) hH_ge
    have hH_pos : 0 < H := by linarith
    have hsqH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
    have hMr_pos : 0 < M_r := by dsimp only [M_r]; split_ifs <;> [exact mul_pos rs.hc0 hX_pos; exact mul_pos rs.hc1 hX_pos]
    have hL_nn : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 → 0 ≤ Lval d := hL_nonneg X (by linarith)
    have hJ_le : (J : ℝ) ≤ 1 + 6 * Real.log H := blockJ_le_log hH240 hδ_pos (le_trans hδ_le hδ0_le14)
    have hlogX_eq : Real.log X = Real.exp H := by
      dsimp only [H]; unfold logLog; exact (Real.exp_log (Real.log_pos (by linarith))).symm
    -- Verify h2J: 2 * 2^J * X^(1/100) ≤ X^(1/50) (i.e. (J + 1) log 2 ≤ (1/100) log X)
    have h2J : 2 * (2 : ℝ) ^ J * X ^ (1 / 100 : ℝ) ≤ X ^ (1 / 50 : ℝ) := by
      have h1 : 2 * (2 : ℝ) ^ J ≤ X ^ (1 / 100 : ℝ) := by
        rw [show (2 : ℝ) * (2 : ℝ) ^ J = (2 : ℝ) ^ (J + 1) by rw [pow_succ']]
        rw [← Real.rpow_natCast (2 : ℝ) (J + 1), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.rpow_def_of_pos hX_pos]
        apply Real.exp_le_exp.mpr
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlogH : Real.log H ≤ H := by linarith [Real.log_le_sub_one_of_pos hH_pos]
        have hH_exp : 800 * H ≤ Real.log X := by rw [hlogX_eq]; exact exp_ge_800_mul hH240
        have hJ1 : ((J + 1 : ℕ) : ℝ) ≤ 2 + 6 * H := by push_cast; linarith
        have h1' : Real.log 2 * ((J + 1 : ℕ) : ℝ) ≤ 1 * (2 + 6 * H) :=
          mul_le_mul hlog2 hJ1 (Nat.cast_nonneg _) (by norm_num)
        linarith
      calc _ ≤ X ^ (1 / 100 : ℝ) * X ^ (1 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hX_pos.le _)
        _ = X ^ (1 / 50 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
    -- Verify small errors: 16 C_tr X^(-1/15) + 3000 (2 + C_tr) C₂^J exp(-H^3) ≤ 1 / √H
    have hsmall_err :
        16 * C_tr * X ^ (-(1 / 15 : ℝ)) + 3000 * (2 + C_tr) * C₂ ^ J * Real.exp (-(blockM H 1 : ℝ)) ≤
        1 / Real.sqrt H := by
      have hsqH_le_H : Real.sqrt H ≤ H := sqrt_le_self_of_ge_one (by linarith)
      have ht1 : 16 * C_tr * X ^ (-(1 / 15 : ℝ)) ≤ 1 / (2 * Real.sqrt H) := by
        rw [Real.rpow_neg hX_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hX_pos _) (by positivity)]
        have h1 : 32 * C_tr * Real.sqrt H ≤ Real.exp (2 * H) := by
          have hlogC : Real.log (1 + 32 * C_tr) ≤ H :=
            le_trans (by linarith) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hH_ge))
          have h32 : 32 * C_tr ≤ Real.exp H := by
            calc 32 * C_tr ≤ 1 + 32 * C_tr := by linarith
              _ = Real.exp (Real.log (1 + 32 * C_tr)) := (Real.exp_log (by positivity)).symm
              _ ≤ Real.exp H := Real.exp_le_exp.mpr hlogC
          have hsq : Real.sqrt H ≤ Real.exp H := by linarith [Real.add_one_le_exp H]
          calc 32 * C_tr * Real.sqrt H ≤ Real.exp H * Real.exp H := mul_le_mul h32 hsq hsqH_pos.le (Real.exp_pos _).le
            _ = Real.exp (2 * H) := by rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (2 * H) ≤ X ^ (1 / 15 : ℝ) := by
          rw [Real.rpow_def_of_pos hX_pos]
          apply Real.exp_le_exp.mpr
          rw [hlogX_eq]
          have := exp_ge_30_mul hH240; linarith
        linarith
      have ht2 : 3000 * (2 + C_tr) * C₂ ^ J * Real.exp (-(blockM H 1 : ℝ)) ≤ 1 / (2 * Real.sqrt H) := by
        have hm1 : H ^ 3 ≤ (blockM H 1 : ℝ) := blockM_one_ge (by linarith)
        have hH_big : Real.log (1 + 3000 * (2 + C_tr)) + 10 * Real.log C₂ + 20 ≤ H :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hH_ge)
        have h1 : 6000 * (2 + C_tr) * C₂ ^ J * Real.sqrt H ≤ Real.exp (H ^ 3) := by
          have ha : 3000 * (2 + C_tr) ≤ Real.exp H := by
            have hlog : Real.log (1 + 3000 * (2 + C_tr)) ≤ H := by
              linarith [Real.log_nonneg hC2_ge1]
            calc 3000 * (2 + C_tr) ≤ 1 + 3000 * (2 + C_tr) := by linarith
              _ = Real.exp (Real.log (1 + 3000 * (2 + C_tr))) := (Real.exp_log (by positivity)).symm
              _ ≤ Real.exp H := Real.exp_le_exp.mpr hlog
          have hb : C₂ ^ J ≤ Real.exp (H ^ 2) := by
            rw [← Real.rpow_natCast C₂ J, Real.rpow_def_of_pos (by linarith)]
            apply Real.exp_le_exp.mpr
            have hlogH : Real.log H ≤ H := by linarith [Real.log_le_sub_one_of_pos hH_pos]
            have hJ_le' : (J : ℝ) ≤ 7 * H := by linarith
            have hlogC : 10 * Real.log C₂ ≤ H := by
              have : 0 ≤ Real.log (1 + 3000 * (2 + C_tr)) := Real.log_nonneg (by linarith [hCtr_pos])
              linarith
            have hmul : Real.log C₂ * (J : ℝ) ≤ (H / 10) * (7 * H) :=
              mul_le_mul (by linarith) hJ_le' (Nat.cast_nonneg _) (by linarith)
            have hH2_nn : 0 ≤ H ^ 2 := sq_nonneg H
            linarith
          have hc : 2 * Real.sqrt H ≤ Real.exp H := by
            have := exp_ge_30_mul hH240; linarith
          calc 6000 * (2 + C_tr) * C₂ ^ J * Real.sqrt H
              = (3000 * (2 + C_tr)) * C₂ ^ J * (2 * Real.sqrt H) := by ring
            _ ≤ Real.exp H * Real.exp (H ^ 2) * Real.exp H :=
                mul_le_mul (mul_le_mul ha hb (by positivity) (Real.exp_pos _).le) hc (by positivity) (by positivity)
            _ = Real.exp (H ^ 2 + 2 * H) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (H ^ 3) := Real.exp_le_exp.mpr (sq_add_two_le_cube hH240)
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        have h2 : Real.exp (H ^ 3) ≤ Real.exp (blockM H 1 : ℝ) := Real.exp_le_exp.mpr hm1
        linarith
      have hadd : 1 / (2 * Real.sqrt H) + 1 / (2 * Real.sqrt H) = 1 / Real.sqrt H := by
        field_simp [hsqH_pos.ne']; ring
      linarith
    -- Strong induction on n!
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hnj hjJ b_n Y hY_supp hY_nn hY_mean hY_len hY_cn y
      have hmean_n : ∀ i ∈ Finset.Icc 1 n,
          (charPolyMul hB (polyBlockWNorm E B hB X u lam r j i) (polyBlockR E B hB X lam j i 3)).indepMean E r ≤
            Real.exp (-(blockM H i : ℝ)) ∧
          (1 < i → (charPolyMul hB (polyBlockWNorm E B hB X u lam r j i) (polyBlockU E B hB X lam j i 2 3)).indepMean E r ≤ C₂) := by
        intro i hi
        have h := hm_X X hX2 u lam hu0 huK hlam0 hlam1 r j i (Finset.mem_Icc.mp hi).1 (le_trans (Finset.mem_Icc.mp hi).2 hnj) hjJ
        exact ⟨h.1, fun hgt => (h.2.2 hgt).1⟩
      have hsz_n : ∀ i ∈ Finset.Icc 1 n,
          let lim : ℝ := X ^ (40 * (blockM H i : ℝ) * blockTheta H i)
          let Wp := polyBlockWNorm E B hB X u lam r j i
          let Rp := polyBlockR E B hB X lam j i 3
          let Up := polyBlockU E B hB X lam j i 2 3
          let em : ℝ := Real.exp (blockM H i : ℝ)
          (∀ τ : ℝ, |τ| ≤ 1 →
            ((charPolyMul hB Wp (polyBlockB_re E B hB X lam j i τ)).length : ℝ) ≤ lim ∧
            (charPolyMul hB Wp (polyBlockB_re E B hB X lam j i τ)).coeffNorm ≤ lim ∧
            ((charPolyMul hB Wp (polyBlockB_im E B hB X lam j i τ)).length : ℝ) ≤ lim ∧
            (charPolyMul hB Wp (polyBlockB_im E B hB X lam j i τ)).coeffNorm ≤ lim) ∧
          (((charPolySmul em (charPolyMul hB Wp Rp)).length : ℝ) ≤ lim ∧
            (charPolySmul em (charPolyMul hB Wp Rp)).coeffNorm ≤ lim) ∧
          (((charPolyMul hB Wp Up).length : ℝ) ≤ lim ∧
            (charPolyMul hB Wp Up).coeffNorm ≤ lim) := by
        intro i hi
        have h := hsz_X X hX3 u lam hu0 huK hlam0 hlam1 r j i (Finset.mem_Icc.mp hi).1 (le_trans (Finset.mem_Icc.mp hi).2 hnj) hjJ
        exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
      have hcomp := progAvg_bumpF_sub_indep_le E B hB h2B hhasse hcp N₀ κ a Φ Lval hL_nonneg rs
        hCtr_pos hC2_ge1 hCU_pos hCunit_pos.le hX16 hH240 hδ_pos (le_trans hδ_le hδ0_le14) r
        (fun P hlen => htr r X (by linarith) P hlen) (hδ_b0 δ H hδ_pos hδ_le hH240) h2J
        hn hnj hjJ hmean_n hsz_n
        (fun m hm1 hmn y' => (h41_X X hX1 u lam hu0 huK hlam0 hlam1 r j m hm1 (by omega) hjJ).2 y')
        (fun m hm1 hmn Y' hYs hYn hYm hYl hYc y' => ih m hmn hm1 (by omega) hjJ Y' hYs hYn hYm hYl hYc y')
        Y hY_supp hY_nn hY_mean hY_len hY_cn y
      -- Step 1: Dominate indicator by bumpF
      have hdom : progAvg N₀ κ a Φ M_r X Lval r (fun d =>
          if |prefixS E B X lam j n (chiQuad d) - y| ≤ 1 then
            prefixWNorm E B X u lam r j n (chiQuad d) * Y.eval (chiQuad d) else 0) ≤
          progAvg N₀ κ a Φ M_r X Lval r (fun d =>
            prefixWNorm E B X u lam r j n (chiQuad d) * Y.eval (chiQuad d) *
              bumpF (prefixS E B X lam j n (chiQuad d) - y)) := by
        apply progAvg_mono N₀ κ a Φ hMr_pos Lval r hL_nn; intro d _ _
        have hχ : ∀ p : ℕ, chiQuad d p = 0 ∨ chiQuad d p = 1 ∨ chiQuad d p = -1 := fun p => by
          unfold chiQuad; rcases jacobiSym.trichotomy d p with h | h | h <;> simp [h]
        have hWY_nn : 0 ≤ prefixWNorm E B X u lam r j n (chiQuad d) * Y.eval (chiQuad d) :=
          mul_nonneg (Finset.prod_nonneg fun k _ => div_nonneg (blockW_pos E B X u lam r j k _).le
            (blockZ_pos E B h2B hhasse X u lam r j k).le) (hY_nn (chiQuad d) hχ)
        split_ifs with hle
        · have h1 := one_le_bumpF_of_abs_le_one hle; nlinarith
        · exact mul_nonneg hWY_nn (bumpF_nonneg _)
      -- Step 2: Bound indepExp Sn (W^{[n]} * bumpF(S^{[n]} - y)) ≤ 50000 * CU / √H via bumpF_le_inv_one_add_sq!
      let Sn := (Finset.Icc 1 n).biUnion (primeBlock B X)
      have hSn_gd : ∀ p ∈ Sn, 3 ≤ p ∧ |E.ap p| ≤ 2 := fun p hp => by
        obtain ⟨k, _, hpk⟩ := Finset.mem_biUnion.mp hp; exact primeBlock_good h2B hhasse hpk
      have hind_bump : indepExp E r Sn (fun assign =>
          let χ := extAssign Sn assign
          prefixWNorm E B X u lam r j n χ * bumpF (prefixS E B X lam j n χ - y)) ≤ 50000 * CU / Real.sqrt H := by
        let K_max : ℤ := ⌈∑ a : Sn → Fin 3, |prefixS E B X lam j n (extAssign Sn a) - y|⌉ + 1
        have hpt : ∀ assign : Sn → Fin 3,
            let χ := extAssign Sn assign
            prefixWNorm E B X u lam r j n χ * bumpF (prefixS E B X lam j n χ - y) ≤
            5000 * ∑ k ∈ Finset.Icc (-K_max) K_max,
              (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
                (if |prefixS E B X lam j n χ - (y + (k : ℝ))| ≤ 1 then prefixWNorm E B X u lam r j n χ else 0) := by
          intro assign; dsimp only
          have hW_nn : 0 ≤ prefixWNorm E B X u lam r j n (extAssign Sn assign) :=
            Finset.prod_nonneg fun k _ => div_nonneg (blockW_pos E B X u lam r j k _).le
              (blockZ_pos E B h2B hhasse X u lam r j k).le
          have hbd_K : |prefixS E B X lam j n (extAssign Sn assign) - y| ≤ (K_max : ℝ) := by
            have h1 := Finset.single_le_sum (f := fun a : Sn → Fin 3 =>
              |prefixS E B X lam j n (extAssign Sn a) - y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ assign)
            have h2 := Int.le_ceil (∑ a : Sn → Fin 3, |prefixS E B X lam j n (extAssign Sn a) - y|)
            dsimp only [K_max]; push_cast; linarith
          calc _ ≤ prefixWNorm E B X u lam r j n (extAssign Sn assign) *
                (5000 * (1 / (1 + (prefixS E B X lam j n (extAssign Sn assign) - y) ^ 2))) := by
                have hb := bumpF_le_inv_one_add_sq (prefixS E B X lam j n (extAssign Sn assign) - y)
                rw [show 5000 * (1 / (1 + (prefixS E B X lam j n (extAssign Sn assign) - y) ^ 2)) =
                    5000 / (1 + (prefixS E B X lam j n (extAssign Sn assign) - y) ^ 2) by ring]
                exact mul_le_mul_of_nonneg_left hb hW_nn
            _ ≤ prefixWNorm E B X u lam r j n (extAssign Sn assign) *
                (5000 * ∑ k ∈ Finset.Icc (-K_max) K_max, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
                  (if |prefixS E B X lam j n (extAssign Sn assign) - (y + (k : ℝ))| ≤ 1 then (1 : ℝ) else 0)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inv_one_add_sq_le_unit_sum hbd_K) (by norm_num)) hW_nn
            _ = _ := by rw [← mul_assoc, mul_comm _ 5000, mul_assoc, Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro k _; split_ifs <;> ring
        have hswap_sum :
            indepExp E r Sn (fun assign => ∑ k ∈ Finset.Icc (-K_max) K_max,
              (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
                (if |prefixS E B X lam j n (extAssign Sn assign) - (y + (k : ℝ))| ≤ 1 then
                  prefixWNorm E B X u lam r j n (extAssign Sn assign) else 0)) =
            ∑ k ∈ Finset.Icc (-K_max) K_max, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
              indepExp E r Sn (fun assign =>
                if |prefixS E B X lam j n (extAssign Sn assign) - (y + (k : ℝ))| ≤ 1 then
                  prefixWNorm E B X u lam r j n (extAssign Sn assign) else 0) := by
          unfold indepExp; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro a _; ring
        have hstep1 := indepExp_mono E r Sn hSn_gd hpt
        rw [indepExp_const_mul] at hstep1
        calc _ ≤ 5000 * indepExp E r Sn (fun assign => ∑ k ∈ Finset.Icc (-K_max) K_max,
              (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
                (if |prefixS E B X lam j n (extAssign Sn assign) - (y + (k : ℝ))| ≤ 1 then
                  prefixWNorm E B X u lam r j n (extAssign Sn assign) else 0)) := hstep1
          _ = 5000 * ∑ k ∈ Finset.Icc (-K_max) K_max, _ := by rw [hswap_sum]
          _ ≤ 5000 * ∑ k ∈ Finset.Icc (-K_max) K_max, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
                (CU / Real.sqrt H) := by
                apply mul_le_mul_of_nonneg_left _ (by norm_num)
                apply Finset.sum_le_sum; intro k _
                exact mul_le_mul_of_nonneg_left ((h41_X X hX1 u lam hu0 huK hlam0 hlam1 r j n hn hnj hjJ).2 (y + (k : ℝ))) (by positivity)
          _ = 5000 * ((∑ k ∈ Finset.Icc (-K_max) K_max, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2)) * (CU / Real.sqrt H)) := by
                rw [Finset.sum_mul]
          _ ≤ 5000 * (10 * (CU / Real.sqrt H)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sum_inv_one_add_sq_int_le K_max) (by positivity)) (by norm_num)
          _ = 50000 * CU / Real.sqrt H := by ring
      -- Step 3: Geometric sum ≤ 2 exp(-δ^(-3/4)) ≤ 1 / 120000 so 30000 * (...) ≤ (C_unit + CU) / (4 √H)!
      have hgeom : ∑ i ∈ Finset.Icc 2 n, C₂ ^ (n - i) * Real.exp (-(blockM H i : ℝ)) ≤ 1 / 120000 := by
        have hM1 := hδ_Mreq δ hδ_pos hδ_le
        have hδC : 2 * (Real.log C₂ + 1) ≤ δ ^ (-(3 / 4 : ℝ)) := by
          have hlog_le : Real.log C₂ ≤ Real.log (max C₂ (2 * C₅)) := Real.log_le_log (by linarith) (le_max_left _ _)
          have h1 : 2 * (Real.log (max C₂ (2 * C₅)) + 1) ≤ M_req := le_max_left _ _
          linarith
        have hs := sum_C_pow_exp_neg_blockM_le hC2_ge1 (by linarith) hδ_pos hδC (le_trans hnj hjJ)
        have hexp_le : Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) ≤ 1 / 240000 := by
          have hlog240 : Real.log 240000 ≤ δ ^ (-(3 / 4 : ℝ)) := by
            have := le_trans (le_max_right _ _) hM1; linarith
          rw [Real.exp_neg, one_div]
          calc (Real.exp (δ ^ (-(3 / 4 : ℝ))))⁻¹ ≤ (Real.exp (Real.log 240000))⁻¹ :=
                inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hlog240)
            _ = (240000 : ℝ)⁻¹ := by rw [Real.exp_log (by norm_num)]
        linarith
      have hC2_pow : C₂ ^ (n - 1) ≤ C₂ ^ J := pow_le_pow_right₀ hC2_ge1 (by omega)
      have herr_1 : 16 * C_tr * X ^ (-(1 / 15 : ℝ)) + 3000 * (2 + C_tr) * C₂ ^ (n - 1) * Real.exp (-(blockM H 1 : ℝ)) ≤
          1 / Real.sqrt H := by
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC2_pow (by positivity : 0 ≤ 3000 * (2 + C_tr)))
          (Real.exp_pos (-(blockM H 1 : ℝ))).le
        linarith
      have herr_2 : 30000 * (C_unit + CU) / Real.sqrt H *
          ∑ i ∈ Finset.Icc 2 n, C₂ ^ (n - i) * Real.exp (-(blockM H i : ℝ)) ≤ (C_unit + CU) / (4 * Real.sqrt H) := by
        calc _ ≤ 30000 * (C_unit + CU) / Real.sqrt H * (1 / 120000) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = (C_unit + CU) / (4 * Real.sqrt H) := by ring
      have hind_nn : 0 ≤ indepExp E r Sn (fun assign =>
          let χ := extAssign Sn assign
          prefixWNorm E B X u lam r j n χ * bumpF (prefixS E B X lam j n χ - y)) := by
        have hz : indepExp E r Sn (fun _ => (0 : ℝ)) = 0 := by simp [indepExp]
        rw [← hz]; exact indepExp_mono E r Sn hSn_gd fun a => mul_nonneg
          (Finset.prod_nonneg fun k _ => div_nonneg (blockW_pos E B X u lam r j k _).le
            (blockZ_pos E B h2B hhasse X u lam r j k).le) (bumpF_nonneg _)
      have hY_mul : Y.indepMean E r * indepExp E r Sn (fun assign =>
          let χ := extAssign Sn assign
          prefixWNorm E B X u lam r j n χ * bumpF (prefixS E B X lam j n χ - y)) ≤ 50000 * CU / Real.sqrt H :=
        le_trans (mul_le_of_le_one_left hind_nn hY_mean) hind_bump
      have hup := (abs_le.mp hcomp).2
      have hboot : 50000 * CU / Real.sqrt H + 1 / Real.sqrt H + (C_unit + CU) / (4 * Real.sqrt H) ≤
          C_unit / Real.sqrt H := by
        have heq : 50000 * CU / Real.sqrt H + 1 / Real.sqrt H + (C_unit + CU) / (4 * Real.sqrt H) =
            (50000 * CU + 1 + (C_unit + CU) / 4) / Real.sqrt H := by ring
        rw [heq]; apply div_le_div_of_nonneg_right _ hsqH_pos.le
        dsimp only [C_unit]; linarith
      linarith
  -- Now prove Part 2 (\eqref{eq:lowerwindow}) using hPart1 + Local CLT + tail & V_i pruning!
  refine ⟨C_unit, C₀, C₃, δ₀, hCunit_pos, le_rfl, by norm_num, hδ0_pos, hPart1, ?_⟩
  intro C₁ hC1_pos
  -- Lower bound constant c₁ for independent expectation of bumpF under Local CLT
  let c₁ : ℝ := (8 * Real.pi / Real.sqrt (10 * Real.pi)) * Real.exp (-(C₁ ^ 2 / 2)) / 2
  have hc1_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  -- Choose δ₁ ≤ δ₀ small enough that:
  -- 1. 60000 * (C_unit + CU) * exp(-δ₁^(-3/4)) ≤ c₁ / 8
  -- 2. 400000 * C_unit * exp(-δ₁^(-3/4)) ≤ c₁ / 8
  -- 3. 6 * exp(-δ₁^(-3/4)) ≤ 1
  let M_low : ℝ := max 10 (Real.log (1 + 4000000 * (C_unit + CU) / c₁) + 4)
  have hMlow_pos : 0 < M_low := by positivity
  let δ₁ : ℝ := min δ₀ (M_low ^ (-(4 / 3 : ℝ)))
  have hδ1_pos : 0 < δ₁ := lt_min hδ0_pos (Real.rpow_pos_of_pos hMlow_pos _)
  refine ⟨δ₁, hδ1_pos, min_le_left _ _, ?_⟩
  intro δ hδ_pos hδ_le1
  have hδ_le0 : δ ≤ δ₀ := le_trans hδ_le1 (min_le_left _ _)
  let W : ℝ := max 4 (400000 * C_unit / c₁)
  let c_low : ℝ := cZ * c₁ / 60000
  obtain ⟨X₁, hX1_16, h41_X⟩ := h41_13 δ hδ_pos (le_trans hδ_le0 (le_trans (min_le_left _ _) (min_le_left _ _)))
  obtain ⟨X₂, hX2_16, hm_X⟩ := hmean_all δ hδ_pos (le_trans hδ_le0 (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  obtain ⟨X₃, hX3_16, hsz_X⟩ := hsz_all δ hδ_pos (le_trans hδ_le0 (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  obtain ⟨X₄, hX4_16, hp1_X⟩ := hPart1 δ hδ_pos hδ_le0
  have hbh_cont : Continuous bumpHat := by
    unfold bumpHat
    exact Complex.continuous_ofReal.comp (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_bumpKernel t).continuousAt))
  obtain ⟨X₅, hX5_16, hclt_X⟩ := h41_clt 1 C₁ (c₁ / 2) bumpF bumpHat (by norm_num) hC1_pos (by positivity)
    hbh_cont.continuousOn bumpF_fourier δ hδ_pos (le_trans hδ_le0 (le_trans (min_le_left _ _) (min_le_left _ _)))
  let H_req : ℝ := max 240 (max (Real.log (1 + 200000 * (2 + C_tr) / c₁) + 10 * Real.log (max C₂ (2 * C₅)) + 20)
    (Real.log (1 + 200000 * C_tr / c₁) + 20))
  let X₀ : ℝ := max (max (max X₁ X₂) (max X₃ (max X₄ X₅))) (Real.exp (Real.exp H_req))
  refine ⟨W, c_low, X₀, le_trans (by norm_num) (le_max_left _ _), by positivity,
    le_trans hX1_16 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)), ?_⟩
  intro X hX u lam hu0 huK hlam0 hlam1 r H J M_r j hj hjJ y hy
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hX
  have hX2 : X₂ ≤ X := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hX
  have hX3 : X₃ ≤ X := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hX
  have hX4 : X₄ ≤ X := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_left _ _)) hX
  have hX5 : X₅ ≤ X := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_left _ _)) hX
  have hX16 : 16 ≤ X := le_trans hX1_16 hX1
  have hX_pos : 0 < X := by linarith
  have hH_ge : H_req ≤ H := by
    have h1 : Real.exp (Real.exp H_req) ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp H_req ≤ Real.log X := by have := Real.log_le_log (Real.exp_pos _) h1; simpa using this
    have := Real.log_le_log (Real.exp_pos _) h2; simpa [H, logLog] using this
  have hH240 : 240 ≤ H := le_trans (le_max_left _ _) hH_ge
  have hH_pos : 0 < H := by linarith
  have hsqH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
  have hMr_pos : 0 < M_r := by dsimp only [M_r]; split_ifs <;> [exact mul_pos rs.hc0 hX_pos; exact mul_pos rs.hc1 hX_pos]
  have hL_nn : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 → 0 ≤ Lval d := hL_nonneg X (by linarith)
  have hJ_le : (J : ℝ) ≤ 1 + 6 * Real.log H := blockJ_le_log hH240 hδ_pos (le_trans hδ_le0 hδ0_le14)
  have hlogX_eq : Real.log X = Real.exp H := by
    dsimp only [H]; unfold logLog; exact (Real.exp_log (Real.log_pos (by linarith))).symm
  -- Step 1: Independent expectation of W^{[j]} * bumpF(S^{[j]} - y) ≥ (3 / 2) * c₁ / √H (wait: ≥ c₁ / √H!)
  -- Wait: c₁ = (8 π / √(10 π)) * exp(-C₁² / 2) / 2, and Local CLT gives ≥ 2 c₁ / √H - (c₁ / 2) / √H = (3 / 2) c₁ / √H ≥ c₁ / √H!
  let Sj := (Finset.Icc 1 j).biUnion (primeBlock B X)
  have hind_lo : 3 / 2 * c₁ / Real.sqrt H ≤
      indepExp E r Sj (fun assign =>
        let χ := extAssign Sj assign
        prefixWNorm E B X u lam r j j χ * bumpF (prefixS E B X lam j j χ - y)) := by
    have hclt := (abs_le.mp (hclt_X X hX5 u lam hu0 huK hlam0 hlam1 r j j hj le_rfl hjJ y hy)).1
    have hbh0 : (bumpHat 0).re = 8 * Real.pi := by simp [bumpHat, bumpKernel_zero]
    have hPsiD2_ge1 : 1 ≤ PsiDeriv2 E lam u := (psi_calculus_proof E hlam0 hlam1).2.2.2.2.2.1 u
    have hPsiD2_le5 : PsiDeriv2 E lam u ≤ 5 := by
      obtain ⟨hd1, hd2, hd4, hdsum⟩ := galoisDensity_props_proof E
      unfold PsiDeriv2
      have hc : ∀ c : ℝ, 1 ≤ c → c ≤ 4 → (lam * Real.log c) ^ 2 * c ^ (-lam * u) ≤ 4 := by
        intro c hc1 hc4
        have hlog_nn : 0 ≤ Real.log c := Real.log_nonneg hc1
        have hlog_le : Real.log c ≤ 2 := by
          have h4 : (4 : ℝ) ≤ Real.exp 2 := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
          simpa using Real.log_le_log (by linarith) (le_trans hc4 h4)
        have hc_le1 : c ^ (-lam * u) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 (by
          have : 0 ≤ lam * u := mul_nonneg hlam0 hu0; linarith)
        have hlm : lam * Real.log c ≤ 2 := le_trans (mul_le_of_le_one_left hlog_nn hlam1) hlog_le
        have hlm_sq : (lam * Real.log c) ^ 2 ≤ 4 := by
          have h := pow_le_pow_left₀ (mul_nonneg hlam0 hlog_nn) hlm 2; linarith
        exact le_trans (mul_le_of_le_one_right (sq_nonneg _) hc_le1) hlm_sq
      linarith [mul_le_mul_of_nonneg_left (hc 1 le_rfl (by norm_num)) hd1,
        mul_le_mul_of_nonneg_left (hc 2 (by norm_num) (by norm_num)) hd2,
        mul_le_mul_of_nonneg_left (hc 4 (by norm_num) le_rfl) hd4.le]
    have hden_le : Real.sqrt (2 * Real.pi * H * PsiDeriv2 E lam u) ≤ Real.sqrt (10 * Real.pi) * Real.sqrt H := by
      rw [← Real.sqrt_mul (by positivity)]
      have hmul : 2 * Real.pi * H * PsiDeriv2 E lam u ≤ 2 * Real.pi * H * 5 :=
        mul_le_mul_of_nonneg_left hPsiD2_le5 (by positivity)
      exact Real.sqrt_le_sqrt (by linarith)
    have hexp_ge : Real.exp (-(C₁ ^ 2 / 2)) ≤
        Real.exp (-((y - blockH X j * PsiDeriv E lam u) ^ 2) / (2 * H * PsiDeriv2 E lam u)) := by
      apply Real.exp_le_exp.mpr
      have hsq : (y - blockH X j * PsiDeriv E lam u) ^ 2 ≤ C₁ ^ 2 * H := by
        rw [← sq_abs]
        calc |y - blockH X j * PsiDeriv E lam u| ^ 2 ≤ (C₁ * Real.sqrt H) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hy 2
          _ = C₁ ^ 2 * H := by rw [mul_pow, Real.sq_sqrt hH_pos.le]
      have hdiv : (y - blockH X j * PsiDeriv E lam u) ^ 2 / (2 * H * PsiDeriv2 E lam u) ≤ C₁ ^ 2 / 2 := by
        calc _ ≤ (C₁ ^ 2 * H) / (2 * H * 1) := div_le_div₀ (by positivity) hsq (by positivity) (by nlinarith)
          _ = C₁ ^ 2 / 2 := by field_simp [hH_pos.ne']
      rw [neg_div]; linarith
    have hmain_ge : 2 * c₁ / Real.sqrt H ≤
        ((bumpHat 0).re / Real.sqrt (2 * Real.pi * H * PsiDeriv2 E lam u)) *
          Real.exp (-((y - blockH X j * PsiDeriv E lam u) ^ 2) / (2 * H * PsiDeriv2 E lam u)) := by
      rw [hbh0]
      calc 2 * c₁ / Real.sqrt H
          = (8 * Real.pi / (Real.sqrt (10 * Real.pi) * Real.sqrt H)) * Real.exp (-(C₁ ^ 2 / 2)) := by
            dsimp only [c₁]; ring
        _ ≤ (8 * Real.pi / Real.sqrt (2 * Real.pi * H * PsiDeriv2 E lam u)) *
              Real.exp (-((y - blockH X j * PsiDeriv E lam u) ^ 2) / (2 * H * PsiDeriv2 E lam u)) :=
            mul_le_mul (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) hden_le)
              hexp_ge (Real.exp_pos _).le (by positivity)
    have hsub_eq : 2 * c₁ / Real.sqrt H - c₁ / 2 / Real.sqrt H = 3 / 2 * c₁ / Real.sqrt H := by ring
    linarith
  -- Step 2: Transfer progAvg(W^{[j]} bumpF) vs indepExp(W^{[j]} bumpF) with error ≤ c₁ / 4 / √H
  have h2J : 2 * (2 : ℝ) ^ J * X ^ (1 / 100 : ℝ) ≤ X ^ (1 / 50 : ℝ) := by
    have h1 : 2 * (2 : ℝ) ^ J ≤ X ^ (1 / 100 : ℝ) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ J = (2 : ℝ) ^ (J + 1) by rw [pow_succ']]
      rw [← Real.rpow_natCast (2 : ℝ) (J + 1), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos hX_pos]
      apply Real.exp_le_exp.mpr
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlogH : Real.log H ≤ H := by linarith [Real.log_le_sub_one_of_pos hH_pos]
      have hH_exp : 800 * H ≤ Real.log X := by rw [hlogX_eq]; exact exp_ge_800_mul hH240
      have hJ1 : ((J + 1 : ℕ) : ℝ) ≤ 2 + 6 * H := by push_cast; linarith
      have h1' : Real.log 2 * ((J + 1 : ℕ) : ℝ) ≤ 1 * (2 + 6 * H) :=
        mul_le_mul hlog2 hJ1 (Nat.cast_nonneg _) (by norm_num)
      linarith
    calc _ ≤ X ^ (1 / 100 : ℝ) * X ^ (1 / 100 : ℝ) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hX_pos.le _)
      _ = X ^ (1 / 50 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
  have hδ_Mlow : M_low ≤ δ ^ (-(3 / 4 : ℝ)) := by
    have hle : δ ≤ M_low ^ (-(4 / 3 : ℝ)) := le_trans hδ_le1 (min_le_right _ _)
    have h1 := Real.rpow_le_rpow_of_nonpos hδ_pos hle (by norm_num : (-(3 / 4 : ℝ)) ≤ 0)
    rw [← Real.rpow_mul hMlow_pos.le] at h1
    have : (-(4 / 3 : ℝ)) * (-(3 / 4 : ℝ)) = 1 := by norm_num
    rw [this, Real.rpow_one] at h1; exact h1
  have hexp_δ_low : Real.exp (-(δ ^ (-(3 / 4 : ℝ)))) ≤ c₁ / (4000000 * (C_unit + CU)) := by
    have hlog : Real.log (1 + 4000000 * (C_unit + CU) / c₁) ≤ δ ^ (-(3 / 4 : ℝ)) := by
      have := le_trans (le_max_right _ _) hδ_Mlow; linarith
    rw [Real.exp_neg]
    calc (Real.exp (δ ^ (-(3 / 4 : ℝ))))⁻¹ ≤ (Real.exp (Real.log (1 + 4000000 * (C_unit + CU) / c₁)))⁻¹ :=
          inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hlog)
      _ = (1 + 4000000 * (C_unit + CU) / c₁)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ ≤ (4000000 * (C_unit + CU) / c₁)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = c₁ / (4000000 * (C_unit + CU)) := by rw [inv_div]
  have hprog_bump_ge : 5 / 4 * c₁ / Real.sqrt H ≤
      progAvg N₀ κ a Φ M_r X Lval r (fun d =>
        prefixWNorm E B X u lam r j j (chiQuad d) * bumpF (prefixS E B X lam j j (chiQuad d) - y)) := by
    have h1_len : ((charPolyOne hB).length : ℝ) ≤ X ^ ((1 / 1000 : ℝ) +
        40 * ∑ i ∈ Finset.Ioc j J, blockTheta H i * (blockM H i : ℝ)) := by
      rw [charPolyOne_length]; simp only [Nat.cast_one]
      exact Real.one_le_rpow (by linarith) (add_nonneg (by norm_num) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ => mul_nonneg (blockTheta_pos hH_pos i).le (Nat.cast_nonneg _))))
    have h1_cn : (charPolyOne hB).coeffNorm ≤ X ^ ((1 / 1000 : ℝ) +
        40 * ∑ i ∈ Finset.Ioc j J, blockTheta H i * (blockM H i : ℝ)) := by
      rw [charPolyOne_coeffNorm]
      exact Real.one_le_rpow (by linarith) (add_nonneg (by norm_num) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ => mul_nonneg (blockTheta_pos hH_pos i).le (Nat.cast_nonneg _))))
    have h1_mean : (charPolyOne hB).indepMean E r = 1 := by simp [CharPoly.indepMean, charPolyOne, indepMonomialExp]
    have hcomp := progAvg_bumpF_sub_indep_le E B hB h2B hhasse hcp N₀ κ a Φ Lval hL_nonneg rs
      hCtr_pos hC2_ge1 hCU_pos hCunit_pos.le hX16 hH240 hδ_pos (le_trans hδ_le0 hδ0_le14) r
      (fun P hlen => htr r X (by linarith) P hlen) (hδ_b0 δ H hδ_pos hδ_le0 hH240) h2J
      hj le_rfl hjJ
      (fun i hi => let h := hm_X X hX2 u lam hu0 huK hlam0 hlam1 r j i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 hjJ; ⟨h.1, fun hg => (h.2.2 hg).1⟩)
      (fun i hi => let h := hsz_X X hX3 u lam hu0 huK hlam0 hlam1 r j i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 hjJ; ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩)
      (fun m hm1 hmj y' => (h41_X X hX1 u lam hu0 huK hlam0 hlam1 r j m hm1 (by omega) hjJ).2 y')
      (fun m hm1 hmj Y' hYs hYn hYm hYl hYc y' => hp1_X X hX4 u lam hu0 huK hlam0 hlam1 r j m hm1 (by omega) hjJ Y' hYs hYn hYm hYl hYc y')
      (charPolyOne hB) (charPolyOne_supportedAbove hB _) (fun χ _ => by rw [charPolyOne_eval]; norm_num)
      (by rw [h1_mean]) h1_len h1_cn y
    simp only [charPolyOne_eval, mul_one, h1_mean, one_mul] at hcomp
    -- Bound each of the 3 error terms ≤ c₁ / (12 √H)!
    have hM1 := hδ_Mreq δ hδ_pos hδ_le0
    have hδC2 : 2 * (Real.log C₂ + 1) ≤ δ ^ (-(3 / 4 : ℝ)) := by
      have hlog_le : Real.log C₂ ≤ Real.log (max C₂ (2 * C₅)) := Real.log_le_log (by linarith) (le_max_left _ _)
      linarith [le_trans (le_max_left _ _) hM1]
    have hgeom := sum_C_pow_exp_neg_blockM_le hC2_ge1 (by linarith) hδ_pos hδC2 hjJ
    have he3 : 30000 * (C_unit + CU) / Real.sqrt H * ∑ i ∈ Finset.Icc 2 j, C₂ ^ (j - i) * Real.exp (-(blockM H i : ℝ)) ≤
        c₁ / 8 / Real.sqrt H := by
      calc _ ≤ 30000 * (C_unit + CU) / Real.sqrt H * (2 * (c₁ / (4000000 * (C_unit + CU)))) :=
            mul_le_mul_of_nonneg_left (hgeom.trans (mul_le_mul_of_nonneg_left hexp_δ_low (by norm_num))) (by positivity)
        _ = 60000 / 4000000 * c₁ / Real.sqrt H := by
            have hne : C_unit + CU ≠ 0 := by positivity
            field_simp [hne]; ring
        _ ≤ c₁ / 8 / Real.sqrt H := div_le_div_of_nonneg_right (by linarith) hsqH_pos.le
    have hsqH_le_H : Real.sqrt H ≤ H := sqrt_le_self_of_ge_one (by linarith)
    have he1 : 16 * C_tr * X ^ (-(1 / 15 : ℝ)) ≤ c₁ / 16 / Real.sqrt H := by
      rw [Real.rpow_neg hX_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hX_pos _) hsqH_pos]
      have hlog : Real.log (1 + 200000 * C_tr / c₁) ≤ H :=
        le_trans (by linarith) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hH_ge))
      have ha : 256 * C_tr / c₁ ≤ Real.exp H := by
        calc 256 * C_tr / c₁ ≤ 1 + 200000 * C_tr / c₁ := by
              have hdiv : 256 * C_tr / c₁ ≤ 200000 * C_tr / c₁ :=
                div_le_div_of_nonneg_right (by linarith) hc1_pos.le
              linarith
          _ = Real.exp (Real.log (1 + 200000 * C_tr / c₁)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp H := Real.exp_le_exp.mpr hlog
      have hsq : Real.sqrt H ≤ Real.exp H := by linarith [Real.add_one_le_exp H]
      have h2 : Real.exp (2 * H) ≤ X ^ (1 / 15 : ℝ) := by
        rw [Real.rpow_def_of_pos hX_pos]; apply Real.exp_le_exp.mpr; rw [hlogX_eq]
        have := exp_ge_30_mul hH240; linarith
      have hmul : (256 * C_tr / c₁) * Real.sqrt H ≤ X ^ (1 / 15 : ℝ) := by
        calc _ ≤ Real.exp H * Real.exp H := mul_le_mul ha hsq hsqH_pos.le (Real.exp_pos _).le
          _ = Real.exp (2 * H) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ X ^ (1 / 15 : ℝ) := h2
      have hmul2 := mul_le_mul_of_nonneg_left hmul hc1_pos.le
      have hsimp : c₁ * (256 * C_tr / c₁ * Real.sqrt H) = 256 * C_tr * Real.sqrt H := by field_simp [hc1_pos.ne']
      linarith
    have he2 : 3000 * (2 + C_tr) * C₂ ^ (j - 1) * Real.exp (-(blockM H 1 : ℝ)) ≤ c₁ / 16 / Real.sqrt H := by
      have hm1 : H ^ 3 ≤ (blockM H 1 : ℝ) := blockM_one_ge (by linarith)
      have hC2_pow : C₂ ^ (j - 1) ≤ C₂ ^ J := pow_le_pow_right₀ hC2_ge1 (by omega)
      have hH_big : Real.log (1 + 200000 * (2 + C_tr) / c₁) + 10 * Real.log (max C₂ (2 * C₅)) + 20 ≤ H :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hH_ge)
      have ha : 48000 * (2 + C_tr) / c₁ ≤ Real.exp H := by
        have hlog : Real.log (1 + 200000 * (2 + C_tr) / c₁) ≤ H := by
          linarith [Real.log_nonneg (le_trans hC2_ge1 (le_max_left C₂ (2 * C₅)))]
        calc 48000 * (2 + C_tr) / c₁ ≤ 1 + 200000 * (2 + C_tr) / c₁ := by
              have hdiv : 48000 * (2 + C_tr) / c₁ ≤ 200000 * (2 + C_tr) / c₁ :=
                div_le_div_of_nonneg_right (by linarith) hc1_pos.le
              linarith
          _ = Real.exp (Real.log (1 + 200000 * (2 + C_tr) / c₁)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp H := Real.exp_le_exp.mpr hlog
      have hb : C₂ ^ J ≤ Real.exp (H ^ 2) := by
        rw [← Real.rpow_natCast C₂ J, Real.rpow_def_of_pos (by linarith)]
        apply Real.exp_le_exp.mpr
        have hlogH : Real.log H ≤ H := by linarith [Real.log_le_sub_one_of_pos hH_pos]
        have hJ_le' : (J : ℝ) ≤ 7 * H := by linarith
        have hlogC : 10 * Real.log C₂ ≤ H := by
          have h1 : Real.log C₂ ≤ Real.log (max C₂ (2 * C₅)) := Real.log_le_log (by linarith) (le_max_left _ _)
          have h2 : 0 ≤ Real.log (1 + 200000 * (2 + C_tr) / c₁) := Real.log_nonneg (by
            have : 0 ≤ 200000 * (2 + C_tr) / c₁ := by positivity
            linarith)
          linarith
        have hmul : Real.log C₂ * (J : ℝ) ≤ (H / 10) * (7 * H) :=
          mul_le_mul (by linarith) hJ_le' (Nat.cast_nonneg _) (by linarith)
        have hH2_nn : 0 ≤ H ^ 2 := sq_nonneg H
        linarith
      have hc : Real.sqrt H ≤ Real.exp H := by linarith [Real.add_one_le_exp H]
      have hprod : (48000 * (2 + C_tr) / c₁) * C₂ ^ J * Real.sqrt H ≤ Real.exp (blockM H 1 : ℝ) := by
        calc _ ≤ Real.exp H * Real.exp (H ^ 2) * Real.exp H :=
              mul_le_mul (mul_le_mul ha hb (by positivity) (Real.exp_pos _).le) hc hsqH_pos.le (by positivity)
          _ = Real.exp (H ^ 2 + 2 * H) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (H ^ 3) := Real.exp_le_exp.mpr (sq_add_two_le_cube hH240)
          _ ≤ Real.exp (blockM H 1 : ℝ) := Real.exp_le_exp.mpr hm1
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hsqH_pos]
      have hmul := mul_le_mul_of_nonneg_left hprod hc1_pos.le
      have hsimp : c₁ * (48000 * (2 + C_tr) / c₁ * C₂ ^ J * Real.sqrt H) =
          48000 * (2 + C_tr) * C₂ ^ J * Real.sqrt H := by field_simp [hc1_pos.ne']
      have hle_j : 3000 * (2 + C_tr) * C₂ ^ (j - 1) * Real.sqrt H ≤ 3000 * (2 + C_tr) * C₂ ^ J * Real.sqrt H :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC2_pow (by positivity)) hsqH_pos.le
      linarith
    have hlo := (abs_le.mp hcomp).1
    have hcomb : 3 / 2 * c₁ / Real.sqrt H - (c₁ / 16 / Real.sqrt H + c₁ / 16 / Real.sqrt H + c₁ / 8 / Real.sqrt H) =
        5 / 4 * c₁ / Real.sqrt H := by ring
    linarith
  -- Step 3: Prune outer window |S^{[j]} - y| > W (cost ≤ c₁ / 4 / √H)
  have htail_prune :
      progAvg N₀ κ a Φ M_r X Lval r (fun d =>
        if W < |prefixS E B X lam j j (chiQuad d) - y| then
          prefixWNorm E B X u lam r j j (chiQuad d) * bumpF (prefixS E B X lam j j (chiQuad d) - y)
        else 0) ≤ c₁ / 4 / Real.sqrt H := by
    let K_max : ℤ := ⌈∑ d ∈ coprimeProgFinset N₀ κ a X, |prefixS E B X lam j j (chiQuad d) - y|⌉ + 1
    have hW4 : 4 ≤ W := le_max_left _ _
    have h1_len : ((charPolyOne hB).length : ℝ) ≤ X ^ ((1 / 1000 : ℝ) +
        40 * ∑ i ∈ Finset.Ioc j J, blockTheta H i * (blockM H i : ℝ)) := by
      rw [charPolyOne_length]; simp only [Nat.cast_one]
      exact Real.one_le_rpow (by linarith) (add_nonneg (by norm_num) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ => mul_nonneg (blockTheta_pos hH_pos i).le (Nat.cast_nonneg _))))
    have h1_cn : (charPolyOne hB).coeffNorm ≤ X ^ ((1 / 1000 : ℝ) +
        40 * ∑ i ∈ Finset.Ioc j J, blockTheta H i * (blockM H i : ℝ)) := by
      rw [charPolyOne_coeffNorm]
      exact Real.one_le_rpow (by linarith) (add_nonneg (by norm_num) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ => mul_nonneg (blockTheta_pos hH_pos i).le (Nat.cast_nonneg _))))
    have h1_mean : (charPolyOne hB).indepMean E r = 1 := by simp [CharPoly.indepMean, charPolyOne, indepMonomialExp]
    have hpt : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
        (if W < |prefixS E B X lam j j (chiQuad d) - y| then
          prefixWNorm E B X u lam r j j (chiQuad d) * bumpF (prefixS E B X lam j j (chiQuad d) - y) else 0) ≤
        5000 * ∑ k ∈ (Finset.Icc (-K_max) K_max).filter (fun k => (⌊W⌋₊ - 1 : ℤ) ≤ |k|),
          (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
            (if |prefixS E B X lam j j (chiQuad d) - (y + (k : ℝ))| ≤ 1 then
              prefixWNorm E B X u lam r j j (chiQuad d) * (charPolyOne hB).eval (chiQuad d) else 0) := by
      intro d hd _
      have hW_nn : 0 ≤ prefixWNorm E B X u lam r j j (chiQuad d) :=
        Finset.prod_nonneg fun k _ => div_nonneg (blockW_pos E B X u lam r j k _).le
          (blockZ_pos E B h2B hhasse X u lam r j k).le
      split_ifs with hgt
      · have hbd_K : |prefixS E B X lam j j (chiQuad d) - y| ≤ (K_max : ℝ) := by
          have h1 := Finset.single_le_sum (f := fun d' => |prefixS E B X lam j j (chiQuad d') - y|)
            (fun _ _ => abs_nonneg _) hd
          have h2 := Int.le_ceil (∑ d' ∈ coprimeProgFinset N₀ κ a X, |prefixS E B X lam j j (chiQuad d') - y|)
          dsimp only [K_max]; push_cast; linarith
        calc _ ≤ prefixWNorm E B X u lam r j j (chiQuad d) *
              (5000 * (1 / (1 + (prefixS E B X lam j j (chiQuad d) - y) ^ 2))) := by
              rw [show 5000 * (1 / (1 + (prefixS E B X lam j j (chiQuad d) - y) ^ 2)) =
                  5000 / (1 + (prefixS E B X lam j j (chiQuad d) - y) ^ 2) by ring]
              exact mul_le_mul_of_nonneg_left (bumpF_le_inv_one_add_sq _) hW_nn
          _ ≤ prefixWNorm E B X u lam r j j (chiQuad d) *
              (5000 * ∑ k ∈ (Finset.Icc (-K_max) K_max).filter (fun k => (⌊W⌋₊ - 1 : ℤ) ≤ |k|),
                (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
                  (if |prefixS E B X lam j j (chiQuad d) - (y + (k : ℝ))| ≤ 1 then (1 : ℝ) else 0)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (tail_inv_one_add_sq_le_unit_sum hW4 hgt hbd_K) (by norm_num)) hW_nn
          _ = _ := by
              rw [← mul_assoc, mul_comm _ 5000, mul_assoc, Finset.mul_sum]; congr 1
              apply Finset.sum_congr rfl; intro k _; rw [charPolyOne_eval, mul_one]; split_ifs <;> ring
      · apply mul_nonneg (by norm_num); apply Finset.sum_nonneg; intro k _
        rw [charPolyOne_eval, mul_one]; split_ifs <;> positivity
    calc _ ≤ 5000 * ∑ k ∈ (Finset.Icc (-K_max) K_max).filter (fun k => (⌊W⌋₊ - 1 : ℤ) ≤ |k|),
          (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) * (C_unit / Real.sqrt H) := by
          refine le_trans (progAvg_mono N₀ κ a Φ hMr_pos Lval r hL_nn hpt) ?_
          rw [progAvg_const_mul, progAvg_sum]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum; intro k _
          rw [progAvg_const_mul]
          exact mul_le_mul_of_nonneg_left
            (hp1_X X hX4 u lam hu0 huK hlam0 hlam1 r j j hj le_rfl hjJ (charPolyOne hB)
              (charPolyOne_supportedAbove hB _) (fun χ _ => by rw [charPolyOne_eval]; norm_num)
              (by rw [h1_mean]) h1_len h1_cn (y + (k : ℝ))) (by positivity)
      _ = 5000 * ((∑ k ∈ (Finset.Icc (-K_max) K_max).filter (fun k => (⌊W⌋₊ - 1 : ℤ) ≤ |k|),
            (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2)) * (C_unit / Real.sqrt H)) := by rw [Finset.sum_mul]
      _ ≤ 5000 * ((16 / W) * (C_unit / Real.sqrt H)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (tail_inv_one_add_sq_sum_le hW4 K_max) (by positivity)) (by norm_num)
      _ = (80000 * C_unit / W) / Real.sqrt H := by ring
      _ ≤ c₁ / 4 / Real.sqrt H := by
            apply div_le_div_of_nonneg_right _ hsqH_pos.le
            have hW_big : 400000 * C_unit / c₁ ≤ W := le_max_right _ _
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            have := (div_le_iff₀ hc1_pos).mp hW_big
            linarith
  -- Step 4: Prune bad blocks ¬ G_j (cost ≤ c₁ / 4 / √H) using polyBlockV!
  have hbad_prune :
      progAvg N₀ κ a Φ M_r X Lval r (fun d =>
        if ¬ (∀ i ∈ Finset.Icc 1 j,
              |blockP E B X j i (chiQuad d)| ≤ (blockM H i : ℝ) / C₀ ∧
              blockD E B X i (chiQuad d) ≤ (blockM H i : ℝ) / C₀) then
          prefixWNorm E B X u lam r j j (chiQuad d) * bumpF (prefixS E B X lam j j (chiQuad d) - y)
        else 0) ≤ c₁ / 4 / Real.sqrt H := by
    -- Build normalized bad-block trailing polynomial Ybad i for i ∈ [1, j]
    let Ybad : ℕ → CharPoly B := fun i =>
      let Wp_i := polyBlockWNorm E B hB X u lam r j i
      let Vp_i := polyBlockV E B hB X j i C₀
      let Sq_i := polyBlockOneAddSq E B hB X lam j i
      let em_i := Real.exp (blockM H i : ℝ)
      charPolySmul (C₅ ^ (j - i))⁻¹
        (charPolyMul hB
          (charPolySmul em_i (charPolyMul hB (charPolyMul hB Wp_i Vp_i) Sq_i))
          (charPolyIccProd hB (i + 1) j fun h =>
            charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockOneAddSq E B hB X lam j h)))
    have hYbad_eval : ∀ i ∈ Finset.Icc 1 j, ∀ χ : ℕ → ℤ,
        (Ybad i).eval χ =
          (Real.exp (blockM H i : ℝ) / C₅ ^ (j - i)) *
            ((∏ h ∈ Finset.Icc i j, blockWNorm E B X u lam r j h χ) *
              (polyBlockV E B hB X j i C₀).eval χ *
              ∏ h ∈ Finset.Icc i j, (1 + (blockS E B X lam j h χ) ^ 2)) := by
      intro i hi χ
      have hij : i ≤ j := (Finset.mem_Icc.mp hi).2
      dsimp only [Ybad]
      rw [charPolySmul_eval, charPolyMul_eval, charPolySmul_eval, charPolyMul_eval, charPolyMul_eval,
        polyBlockWNorm_eval, polyBlockOneAddSq_eval, charPolyIccProd_eval]
      have hIcc : Finset.Icc i j = insert i (Finset.Icc (i + 1) j) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
      have hprod : ∏ h ∈ Finset.Icc (i + 1) j,
          (charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockOneAddSq E B hB X lam j h)).eval χ =
          (∏ h ∈ Finset.Icc (i + 1) j, blockWNorm E B X u lam r j h χ) *
          (∏ h ∈ Finset.Icc (i + 1) j, (1 + (blockS E B X lam j h χ) ^ 2)) := by
        rw [← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl; intro h _
        rw [charPolyMul_eval, polyBlockWNorm_eval, polyBlockOneAddSq_eval]
      rw [hprod]; ring
    -- Pointwise domination of 1_{¬ G_j} * W^{[j]} * bumpF(S^{[j]} - y) by ∑_{i=1}^j bad_i!
    have hpt_bad : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
        (if ¬ (∀ i ∈ Finset.Icc 1 j,
              |blockP E B X j i (chiQuad d)| ≤ (blockM H i : ℝ) / C₀ ∧
              blockD E B X i (chiQuad d) ≤ (blockM H i : ℝ) / C₀) then
          prefixWNorm E B X u lam r j j (chiQuad d) * bumpF (prefixS E B X lam j j (chiQuad d) - y) else 0) ≤
        5000 * (C₅ ^ (j - 1) * Real.exp (-(blockM H 1 : ℝ))) * (Ybad 1).eval (chiQuad d) +
        ∑ i ∈ Finset.Icc 2 j,
          10000 * (2 * (2 * C₅) ^ (j - i) * Real.exp (-(blockM H i : ℝ))) *
            (prefixWNorm E B X u lam r j (i - 1) (chiQuad d) * (Ybad i).eval (chiQuad d) /
              (1 + (prefixS E B X lam j (i - 1) (chiQuad d) - y) ^ 2)) := by
      intro d _ _
      set χ := chiQuad d
      have hχ : ∀ p : ℕ, χ p = 0 ∨ χ p = 1 ∨ χ p = -1 := fun p => by
        dsimp only [χ, chiQuad]; rcases jacobiSym.trichotomy d p with h | h | h <;> simp [h]
      have hW_nn : ∀ m : ℕ, 0 ≤ prefixWNorm E B X u lam r j m χ := fun m =>
        Finset.prod_nonneg fun k _ => div_nonneg (blockW_pos E B X u lam r j k χ).le
          (blockZ_pos E B h2B hhasse X u lam r j k).le
      have hYb_nn : ∀ i ∈ Finset.Icc 1 j, 0 ≤ (Ybad i).eval χ := fun i hi => by
        rw [hYbad_eval i hi χ]
        have h1 : 0 ≤ ∏ h ∈ Finset.Icc i j, blockWNorm E B X u lam r j h χ :=
          Finset.prod_nonneg fun k _ => div_nonneg (blockW_pos E B X u lam r j k χ).le
            (blockZ_pos E B h2B hhasse X u lam r j k).le
        have h2 : 0 ≤ (polyBlockV E B hB X j i C₀).eval χ := polyBlockV_nonneg E B hB X j i C₀ χ hχ
        have h3 : 0 ≤ ∏ h ∈ Finset.Icc i j, (1 + (blockS E B X lam j h χ) ^ 2) :=
          Finset.prod_nonneg fun k _ => by positivity
        exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg h1 h2) h3)
      by_cases hnot : ¬ (∀ i ∈ Finset.Icc 1 j,
          |blockP E B X j i χ| ≤ (blockM H i : ℝ) / C₀ ∧
          blockD E B X i χ ≤ (blockM H i : ℝ) / C₀)
      · rw [if_pos hnot]
        rw [not_forall] at hnot
        obtain ⟨i0, hi0_imp⟩ := hnot
        rw [not_imp] at hi0_imp
        obtain ⟨hi0, hbad0⟩ := hi0_imp
        rw [not_and_or, not_le, not_le] at hbad0
        have hbad_or : (blockM H i0 : ℝ) / C₀ < |blockP E B X j i0 χ| ∨
            (blockM H i0 : ℝ) / C₀ < blockD E B X i0 χ := hbad0
        have hV_ge1 : 1 ≤ (polyBlockV E B hB X j i0 C₀).eval χ :=
          polyBlockV_ge_one_of_bad E B hB (X := X) (by linarith) j i0 (by linarith) χ hbad_or
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 2 j,
            10000 * (2 * (2 * C₅) ^ (j - i) * Real.exp (-(blockM H i : ℝ))) *
              (prefixWNorm E B X u lam r j (i - 1) χ * (Ybad i).eval χ /
                (1 + (prefixS E B X lam j (i - 1) χ - y) ^ 2)) :=
          Finset.sum_nonneg fun i hi => mul_nonneg (by positivity)
            (div_nonneg (mul_nonneg (hW_nn _) (hYb_nn i (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega, (Finset.mem_Icc.mp hi).2⟩)))
              (by positivity))
        by_cases hi1 : i0 = 1
        · subst hi1
          have hbf5000 : bumpF (prefixS E B X lam j j χ - y) ≤ 5000 :=
            le_trans (bumpF_le_inv_one_add_sq _) (div_le_self (by norm_num) (by linarith [sq_nonneg (prefixS E B X lam j j χ - y)]))
          have hprod_ge1 : 1 ≤ ∏ h ∈ Finset.Icc 1 j, (1 + (blockS E B X lam j h χ) ^ 2) := by
            calc (1 : ℝ) = ∏ _h ∈ Finset.Icc 1 j, (1 : ℝ) := by simp
              _ ≤ _ := prod_le_prod_of_nonneg _ (fun _ _ => by norm_num) fun h _ => by
                  linarith [sq_nonneg (blockS E B X lam j h χ)]
          have h1_le : prefixWNorm E B X u lam r j j χ ≤
              (C₅ ^ (j - 1) * Real.exp (-(blockM H 1 : ℝ))) * (Ybad 1).eval χ := by
            rw [hYbad_eval 1 hi0 χ]
            have hexp : Real.exp (-(blockM H 1 : ℝ)) * Real.exp (blockM H 1 : ℝ) = 1 := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            have hC5ne : C₅ ^ (j - 1) ≠ 0 := by positivity
            have hrew : (C₅ ^ (j - 1) * Real.exp (-(blockM H 1 : ℝ))) *
                (Real.exp (blockM H 1 : ℝ) / C₅ ^ (j - 1) *
                  ((∏ h ∈ Finset.Icc 1 j, blockWNorm E B X u lam r j h χ) * (polyBlockV E B hB X j 1 C₀).eval χ *
                    ∏ h ∈ Finset.Icc 1 j, (1 + (blockS E B X lam j h χ) ^ 2))) =
                prefixWNorm E B X u lam r j j χ * ((polyBlockV E B hB X j 1 C₀).eval χ *
                  ∏ h ∈ Finset.Icc 1 j, (1 + (blockS E B X lam j h χ) ^ 2)) := by
              unfold prefixWNorm
              have hcancel : (C₅ ^ (j - 1) * Real.exp (-(blockM H 1 : ℝ))) * (Real.exp (blockM H 1 : ℝ) / C₅ ^ (j - 1)) = 1 := by
                field_simp [hC5ne]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
              calc _ = ((C₅ ^ (j - 1) * Real.exp (-(blockM H 1 : ℝ))) * (Real.exp (blockM H 1 : ℝ) / C₅ ^ (j - 1))) *
                    ((∏ h ∈ Finset.Icc 1 j, blockWNorm E B X u lam r j h χ) * ((polyBlockV E B hB X j 1 C₀).eval χ *
                      ∏ h ∈ Finset.Icc 1 j, (1 + (blockS E B X lam j h χ) ^ 2))) := by ring
                _ = _ := by rw [hcancel, one_mul]
            rw [hrew]
            exact le_mul_of_one_le_right (hW_nn j) (by nlinarith)
          have hstep : prefixWNorm E B X u lam r j j χ * bumpF (prefixS E B X lam j j χ - y) ≤
              5000 * (C₅ ^ (j - 1) * Real.exp (-(blockM H 1 : ℝ))) * (Ybad 1).eval χ := by
            calc _ ≤ prefixWNorm E B X u lam r j j χ * 5000 := mul_le_mul_of_nonneg_left hbf5000 (hW_nn j)
              _ = 5000 * prefixWNorm E B X u lam r j j χ := mul_comm _ _
              _ ≤ 5000 * ((C₅ ^ (j - 1) * Real.exp (-(blockM H 1 : ℝ))) * (Ybad 1).eval χ) :=
                  mul_le_mul_of_nonneg_left h1_le (by norm_num)
              _ = _ := by ring
          linarith
        · have hi02 : 2 ≤ i0 := by have := (Finset.mem_Icc.mp hi0).1; omega
          have hi0j : i0 ≤ j := (Finset.mem_Icc.mp hi0).2
          have hi0_mem2 : i0 ∈ Finset.Icc 2 j := Finset.mem_Icc.mpr ⟨hi02, hi0j⟩
          -- Use 1 / (1 + (S^{[j]} - y)²) ≤ 2 * (1 + (∑_{h=i0}^j S_h)²) / (1 + (S^{[i0-1]} - y)²)
          have hS_split : prefixS E B X lam j j χ - y =
              (prefixS E B X lam j (i0 - 1) χ - y) + ∑ h ∈ Finset.Icc i0 j, blockS E B X lam j h χ := by
            unfold prefixS
            have hd : Disjoint (Finset.Icc 1 (i0 - 1)) (Finset.Icc i0 j) := by
              rw [Finset.disjoint_left]; intro k h1 h2
              have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
            have hu : Finset.Icc 1 (i0 - 1) ∪ Finset.Icc i0 j = Finset.Icc 1 j := by
              ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
            rw [← hu, Finset.sum_union hd]; ring
          have hshift : 1 / (1 + (prefixS E B X lam j j χ - y) ^ 2) ≤
              2 * (1 + (∑ h ∈ Finset.Icc i0 j, blockS E B X lam j h χ) ^ 2) /
                (1 + (prefixS E B X lam j (i0 - 1) χ - y) ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            set A_s := prefixS E B X lam j (i0 - 1) χ - y
            set B_s := ∑ h ∈ Finset.Icc i0 j, blockS E B X lam j h χ
            rw [hS_split]
            nlinarith [sq_nonneg (A_s + 2 * B_s), sq_nonneg (A_s + B_s), sq_nonneg B_s]
          have hprod_S := one_add_sum_sq_le_prod i0 j (fun h => blockS E B X lam j h χ)
          have hcard_eq : (Finset.Icc i0 j).card = j - i0 + 1 := by rw [Nat.card_Icc]; omega
          rw [hcard_eq, show (2 : ℝ) ^ (j - i0 + 1) = 2 * (2 : ℝ) ^ (j - i0) by rw [pow_succ']] at hprod_S
          have hW_split : prefixWNorm E B X u lam r j j χ =
              prefixWNorm E B X u lam r j (i0 - 1) χ * ∏ h ∈ Finset.Icc i0 j, blockWNorm E B X u lam r j h χ := by
            unfold prefixWNorm
            have hd : Disjoint (Finset.Icc 1 (i0 - 1)) (Finset.Icc i0 j) := by
              rw [Finset.disjoint_left]; intro k h1 h2
              have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
            have hu : Finset.Icc 1 (i0 - 1) ∪ Finset.Icc i0 j = Finset.Icc 1 j := by
              ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
            rw [← hu, Finset.prod_union hd]
          have hterm_le : prefixWNorm E B X u lam r j j χ * bumpF (prefixS E B X lam j j χ - y) ≤
              10000 * (2 * (2 * C₅) ^ (j - i0) * Real.exp (-(blockM H i0 : ℝ))) *
                (prefixWNorm E B X u lam r j (i0 - 1) χ * (Ybad i0).eval χ /
                  (1 + (prefixS E B X lam j (i0 - 1) χ - y) ^ 2)) := by
            have hbf := bumpF_le_inv_one_add_sq (prefixS E B X lam j j χ - y)
            have hexp : Real.exp (-(blockM H i0 : ℝ)) * Real.exp (blockM H i0 : ℝ) = 1 := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            have hC5ne : C₅ ^ (j - i0) ≠ 0 := by positivity
            have hRHS_eq :
                10000 * (2 * (2 * C₅) ^ (j - i0) * Real.exp (-(blockM H i0 : ℝ))) *
                  (prefixWNorm E B X u lam r j (i0 - 1) χ * (Ybad i0).eval χ /
                    (1 + (prefixS E B X lam j (i0 - 1) χ - y) ^ 2)) =
                prefixWNorm E B X u lam r j j χ *
                  (5000 * (2 * (2 * (2 : ℝ) ^ (j - i0) * ∏ h ∈ Finset.Icc i0 j, (1 + (blockS E B X lam j h χ) ^ 2)) /
                    (1 + (prefixS E B X lam j (i0 - 1) χ - y) ^ 2))) *
                  (polyBlockV E B hB X j i0 C₀).eval χ := by
              rw [hYbad_eval i0 hi0 χ, hW_split, mul_pow]
              have hcancel : (C₅ ^ (j - i0) * Real.exp (-(blockM H i0 : ℝ))) * (Real.exp (blockM H i0 : ℝ) / C₅ ^ (j - i0)) = 1 := by
                field_simp [hC5ne]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
              calc _ = ((C₅ ^ (j - i0) * Real.exp (-(blockM H i0 : ℝ))) * (Real.exp (blockM H i0 : ℝ) / C₅ ^ (j - i0))) *
                    (prefixWNorm E B X u lam r j (i0 - 1) χ * (∏ h ∈ Finset.Icc i0 j, blockWNorm E B X u lam r j h χ) *
                      (5000 * (2 * (2 * (2 : ℝ) ^ (j - i0) * ∏ h ∈ Finset.Icc i0 j, (1 + (blockS E B X lam j h χ) ^ 2)) /
                        (1 + (prefixS E B X lam j (i0 - 1) χ - y) ^ 2))) *
                      (polyBlockV E B hB X j i0 C₀).eval χ) := by ring
                _ = _ := by rw [hcancel, one_mul]
            rw [hRHS_eq]
            have h1 : bumpF (prefixS E B X lam j j χ - y) ≤
                5000 * (2 * (2 * (2 : ℝ) ^ (j - i0) * ∏ h ∈ Finset.Icc i0 j, (1 + (blockS E B X lam j h χ) ^ 2)) /
                  (1 + (prefixS E B X lam j (i0 - 1) χ - y) ^ 2)) := by
              calc _ ≤ 5000 * (1 / (1 + (prefixS E B X lam j j χ - y) ^ 2)) := by
                    rw [show 5000 * (1 / (1 + (prefixS E B X lam j j χ - y) ^ 2)) =
                      5000 / (1 + (prefixS E B X lam j j χ - y) ^ 2) by ring]; exact hbf
                _ ≤ 5000 * (2 * (1 + (∑ h ∈ Finset.Icc i0 j, blockS E B X lam j h χ) ^ 2) /
                      (1 + (prefixS E B X lam j (i0 - 1) χ - y) ^ 2)) :=
                    mul_le_mul_of_nonneg_left hshift (by norm_num)
                _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hprod_S (by norm_num)) (by positivity)) (by norm_num)
            exact le_trans (mul_le_mul_of_nonneg_left h1 (hW_nn j)) (le_mul_of_one_le_right (mul_nonneg (hW_nn j) (by positivity)) hV_ge1)
          have hsingle := Finset.single_le_sum
            (f := fun i => 10000 * (2 * (2 * C₅) ^ (j - i) * Real.exp (-(blockM H i : ℝ))) *
              (prefixWNorm E B X u lam r j (i - 1) χ * (Ybad i).eval χ /
                (1 + (prefixS E B X lam j (i - 1) χ - y) ^ 2)))
            (fun i hi => mul_nonneg (by positivity) (div_nonneg (mul_nonneg (hW_nn _)
              (hYb_nn i (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega, (Finset.mem_Icc.mp hi).2⟩)))
              (by positivity))) hi0_mem2
          have h1_nn : 0 ≤ 5000 * (C₅ ^ (j - 1) * Real.exp (-(blockM H 1 : ℝ))) * (Ybad 1).eval χ :=
            mul_nonneg (by positivity) (hYb_nn 1 (Finset.mem_Icc.mpr ⟨le_rfl, hj⟩))
          linarith
      · rw [if_neg hnot]
        have h1_nn : 0 ≤ 5000 * (C₅ ^ (j - 1) * Real.exp (-(blockM H 1 : ℝ))) * (Ybad 1).eval χ :=
          mul_nonneg (by positivity) (hYb_nn 1 (Finset.mem_Icc.mpr ⟨le_rfl, hj⟩))
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 2 j,
            10000 * (2 * (2 * C₅) ^ (j - i) * Real.exp (-(blockM H i : ℝ))) *
              (prefixWNorm E B X u lam r j (i - 1) χ * (Ybad i).eval χ /
                (1 + (prefixS E B X lam j (i - 1) χ - y) ^ 2)) :=
          Finset.sum_nonneg fun i hi => mul_nonneg (by positivity) (div_nonneg (mul_nonneg (hW_nn _)
            (hYb_nn i (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega, (Finset.mem_Icc.mp hi).2⟩)))
            (by positivity))
        exact add_nonneg h1_nn hsum_nn
    -- Verify permitted properties of Ybad i for every i ∈ [1, j]
    have hYbad_props : ∀ i ∈ Finset.Icc 1 j,
        (Ybad i).nonnegOnAssign ∧
        (Ybad i).indepMean E r ≤ 1 ∧
        ((Ybad i).length : ℝ) ≤ X ^ ((1 / 1000 : ℝ) +
          40 * ∑ h ∈ Finset.Ioc (i - 1) J, blockTheta H h * (blockM H h : ℝ)) ∧
        (Ybad i).coeffNorm ≤ X ^ ((1 / 1000 : ℝ) +
          40 * ∑ h ∈ Finset.Ioc (i - 1) J, blockTheta H h * (blockM H h : ℝ)) ∧
        (2 ≤ i → (Ybad i).supportedAbove (blockX X (i - 1))) := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hij : i ≤ j := (Finset.mem_Icc.mp hi).2
      have hnn : (Ybad i).nonnegOnAssign := fun χ hχ => by
        rw [hYbad_eval i hi χ]
        exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg
          (Finset.prod_nonneg fun k _ => div_nonneg (blockW_pos E B X u lam r j k χ).le (blockZ_pos E B h2B hhasse X u lam r j k).le)
          (polyBlockV_nonneg E B hB X j i C₀ χ hχ))
          (Finset.prod_nonneg fun k _ => by positivity))
      have hmean_i : (Ybad i).indepMean E r ≤ 1 := by
        dsimp only [Ybad]
        rw [charPolySmul_indepMean]
        have hdisj_i : Disjoint (primeBlock B X i) ((Finset.Icc (i + 1) j).biUnion (primeBlock B X)) := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          obtain ⟨h, hh, hph⟩ := Finset.mem_biUnion.mp hp2
          have hh1 : 1 ≤ h := by have := (Finset.mem_Icc.mp hh).1; omega
          have hne : i ≠ h := by have := (Finset.mem_Icc.mp hh).1; omega
          exact Finset.disjoint_left.mp (primeBlock_disjoint B hX16 (by omega) hh1 hne) hp1 hph
        rw [charPolyMul_indepMean_of_disjoint E r hB h2B hhasse
              (charPolySmul_supportedIn (charPolyMul_supportedIn_same hB
                (charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _) (polyBlockV_supportedIn _ _ _ _ _ _ _))
                (polyBlockOneAddSq_supportedIn _ _ _ _ _ _ _)))
              (charPolyIccProd_supportedIn hB (i + 1) j _ (primeBlock B X) fun h _ =>
                charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
                  (polyBlockOneAddSq_supportedIn _ _ _ _ _ _ _))
              (fun p hp => primeBlock_mem_props hp)
              (fun p hp => by obtain ⟨h, _, hph⟩ := Finset.mem_biUnion.mp hp; exact primeBlock_mem_props hph)
              hdisj_i,
            charPolySmul_indepMean,
            charPolyIccProd_indepMean E r hB h2B hhasse hX16 hH240 (i + 1) j (by omega) _
              (fun h _ => charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
                (polyBlockOneAddSq_supportedIn _ _ _ _ _ _ _))]
        have hm_i := (hm_X X hX2 u lam hu0 huK hlam0 hlam1 r j i hi1 hij hjJ).2.1
        have h1 : Real.exp (blockM H i : ℝ) * (charPolyMul hB (charPolyMul hB (polyBlockWNorm E B hB X u lam r j i)
            (polyBlockV E B hB X j i C₀)) (polyBlockOneAddSq E B hB X lam j i)).indepMean E r ≤ 1 := by
          calc _ ≤ Real.exp (blockM H i : ℝ) * Real.exp (-(blockM H i : ℝ)) := mul_le_mul_of_nonneg_left hm_i (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have h2 : ∏ h ∈ Finset.Icc (i + 1) j,
            (charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockOneAddSq E B hB X lam j h)).indepMean E r ≤
            C₅ ^ (j - i) := by
          have hcard : (Finset.Icc (i + 1) j).card = j - i := by rw [Nat.card_Icc]; omega
          calc _ ≤ C₅ ^ (Finset.Icc (i + 1) j).card := by
                apply prod_le_const_pow _ _ C₅ (by linarith)
                · intro h _
                  rw [charPoly_indepMean_eq_indepExp E r (fun p hp => primeBlock_good h2B hhasse hp) _
                    (charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
                      (polyBlockOneAddSq_supportedIn _ _ _ _ _ _ _))]
                  have hz : indepExp E r (primeBlock B X h) (fun _ => (0 : ℝ)) = 0 := by simp [indepExp]
                  rw [← hz]; exact indepExp_mono E r _ (fun p hp => primeBlock_good h2B hhasse hp) fun assign => by
                    rw [charPolyMul_eval, polyBlockWNorm_eval, polyBlockOneAddSq_eval]
                    exact mul_nonneg (div_nonneg (blockW_pos E B X u lam r j h _).le
                      (blockZ_pos E B h2B hhasse X u lam r j h).le) (by positivity)
                · intro h hh
                  exact ((hm_X X hX2 u lam hu0 huK hlam0 hlam1 r j h (by have := (Finset.mem_Icc.mp hh).1; omega)
                    (Finset.mem_Icc.mp hh).2 hjJ).2.2 (by have := (Finset.mem_Icc.mp hh).1; omega)).2
            _ = C₅ ^ (j - i) := by rw [hcard]
        have h2_nn : 0 ≤ ∏ h ∈ Finset.Icc (i + 1) j,
            (charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockOneAddSq E B hB X lam j h)).indepMean E r := by
          apply Finset.prod_nonneg; intro h _
          rw [charPoly_indepMean_eq_indepExp E r (fun p hp => primeBlock_good h2B hhasse hp) _
            (charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
              (polyBlockOneAddSq_supportedIn _ _ _ _ _ _ _))]
          have hz : indepExp E r (primeBlock B X h) (fun _ => (0 : ℝ)) = 0 := by simp [indepExp]
          rw [← hz]; exact indepExp_mono E r _ (fun p hp => primeBlock_good h2B hhasse hp) fun assign => by
            rw [charPolyMul_eval, polyBlockWNorm_eval, polyBlockOneAddSq_eval]
            exact mul_nonneg (div_nonneg (blockW_pos E B X u lam r j h _).le
              (blockZ_pos E B h2B hhasse X u lam r j h).le) (by positivity)
        calc _ ≤ (C₅ ^ (j - i))⁻¹ * (1 * C₅ ^ (j - i)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h2_nn (by norm_num)) (by positivity)
          _ = 1 := by rw [one_mul]; exact inv_mul_cancel₀ (by positivity)
      let L : ℕ → ℝ := fun h => X ^ (40 * (blockM H h : ℝ) * blockTheta H h)
      have hprod_eq : L i * (∏ h ∈ Finset.Icc (i + 1) j, L h) ≤
          X ^ ((1 / 1000 : ℝ) + 40 * ∑ h ∈ Finset.Ioc (i - 1) J, blockTheta H h * (blockM H h : ℝ)) := by
        have hIcc : Finset.Icc i j = insert i (Finset.Icc (i + 1) j) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [← Finset.prod_insert (by simp : i ∉ Finset.Icc (i + 1) j), ← hIcc]
        dsimp only [L]; rw [← Real.rpow_sum_of_pos hX_pos]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        have hsub : Finset.Icc i j ⊆ Finset.Ioc (i - 1) J := fun k hk =>
          Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega, le_trans (Finset.mem_Icc.mp hk).2 hjJ⟩
        have h1 : ∑ h ∈ Finset.Icc i j, 40 * (blockM H h : ℝ) * blockTheta H h =
            40 * ∑ h ∈ Finset.Icc i j, blockTheta H h * (blockM H h : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _; ring
        rw [h1]
        have h2 : ∑ h ∈ Finset.Icc i j, blockTheta H h * (blockM H h : ℝ) ≤
            ∑ h ∈ Finset.Ioc (i - 1) J, blockTheta H h * (blockM H h : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => mul_nonneg (blockTheta_pos hH_pos h).le (Nat.cast_nonneg _)
        linarith
      have hlen_i : ((Ybad i).length : ℝ) ≤ X ^ ((1 / 1000 : ℝ) +
          40 * ∑ h ∈ Finset.Ioc (i - 1) J, blockTheta H h * (blockM H h : ℝ)) := by
        dsimp only [Ybad]; rw [charPolySmul_length]
        have h1 : ((charPolySmul (Real.exp (blockM H i : ℝ)) (charPolyMul hB
            (charPolyMul hB (polyBlockWNorm E B hB X u lam r j i) (polyBlockV E B hB X j i C₀))
            (polyBlockOneAddSq E B hB X lam j i))).length : ℝ) ≤ L i :=
          (hsz_X X hX3 u lam hu0 huK hlam0 hlam1 r j i hi1 hij hjJ).2.2.2.2.2.1
        have h2 : ((charPolyIccProd hB (i + 1) j fun h =>
            charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockOneAddSq E B hB X lam j h)).length : ℝ) ≤
            ∏ h ∈ Finset.Icc (i + 1) j, L h :=
          charPolyIccProd_length hB (i + 1) j _ L fun h hh =>
            (hsz_X X hX3 u lam hu0 huK hlam0 hlam1 r j h (by have := (Finset.mem_Icc.mp hh).1; omega)
              (Finset.mem_Icc.mp hh).2 hjJ).2.2.2.2.1.1
        calc _ ≤ _ * _ := by exact_mod_cast charPolyMul_length hB _ _
          _ ≤ L i * ∏ h ∈ Finset.Icc (i + 1) j, L h :=
              mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.rpow_nonneg hX_pos.le _)
          _ ≤ _ := hprod_eq
      have hcn_i : (Ybad i).coeffNorm ≤ X ^ ((1 / 1000 : ℝ) +
          40 * ∑ h ∈ Finset.Ioc (i - 1) J, blockTheta H h * (blockM H h : ℝ)) := by
        dsimp only [Ybad]; rw [charPolySmul_coeffNorm, abs_of_pos (by positivity : 0 < (C₅ ^ (j - i))⁻¹)]
        have hinv1 : (C₅ ^ (j - i))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hC5_ge1)
        have h1 : (charPolySmul (Real.exp (blockM H i : ℝ)) (charPolyMul hB
            (charPolyMul hB (polyBlockWNorm E B hB X u lam r j i) (polyBlockV E B hB X j i C₀))
            (polyBlockOneAddSq E B hB X lam j i))).coeffNorm ≤ L i :=
          (hsz_X X hX3 u lam hu0 huK hlam0 hlam1 r j i hi1 hij hjJ).2.2.2.2.2.2
        have h2 : (charPolyIccProd hB (i + 1) j fun h =>
            charPolyMul hB (polyBlockWNorm E B hB X u lam r j h) (polyBlockOneAddSq E B hB X lam j h)).coeffNorm ≤
            ∏ h ∈ Finset.Icc (i + 1) j, L h :=
          charPolyIccProd_coeffNorm hB (i + 1) j _ L fun h hh =>
            (hsz_X X hX3 u lam hu0 huK hlam0 hlam1 r j h (by have := (Finset.mem_Icc.mp hh).1; omega)
              (Finset.mem_Icc.mp hh).2 hjJ).2.2.2.2.1.2
        calc _ ≤ 1 * (L i * ∏ h ∈ Finset.Icc (i + 1) j, L h) :=
              mul_le_mul hinv1 ((charPolyMul_coeffNorm hB _ _).trans (mul_le_mul h1 h2
                (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Real.rpow_nonneg hX_pos.le _)))
                (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
          _ = L i * ∏ h ∈ Finset.Icc (i + 1) j, L h := one_mul _
          _ ≤ _ := hprod_eq
      refine ⟨hnn, hmean_i, hlen_i, hcn_i, fun hi2 => ?_⟩
      dsimp only [Ybad]
      apply charPolySmul_supportedAbove
      apply charPolyMul_supportedAbove hB
      · apply charPoly_supportedAbove_of_supportedIn (charPolySmul_supportedIn (charPolyMul_supportedIn_same hB
          (charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _) (polyBlockV_supportedIn _ _ _ _ _ _ _))
          (polyBlockOneAddSq_supportedIn _ _ _ _ _ _ _)))
        intro p hp; exact (primeBlock_range_bounds hX16 hH240 hp).2 hi2
      · apply charPoly_supportedAbove_of_supportedIn (charPolyIccProd_supportedIn hB (i + 1) j _ (primeBlock B X) fun h _ =>
          charPolyMul_supportedIn_same hB (polyBlockWNorm_supportedIn _ _ _ _ _ _ _ _ _)
            (polyBlockOneAddSq_supportedIn _ _ _ _ _ _ _))
        intro p hp; obtain ⟨h, hh, hph⟩ := Finset.mem_biUnion.mp hp
        have hh2 : 2 ≤ h := by have := (Finset.mem_Icc.mp hh).1; omega
        exact lt_of_le_of_lt (blockX_mono hX16 (by have := (Finset.mem_Icc.mp hh).1; omega))
          ((primeBlock_range_bounds hX16 hH240 hph).2 hh2)
    -- Bound progAvg of hpt_bad!
    have hmono_bad : progAvg N₀ κ a Φ M_r X Lval r (fun d =>
        if ¬ (∀ i ∈ Finset.Icc 1 j,
              |blockP E B X j i (chiQuad d)| ≤ (blockM H i : ℝ) / C₀ ∧
              blockD E B X i (chiQuad d) ≤ (blockM H i : ℝ) / C₀) then
          prefixWNorm E B X u lam r j j (chiQuad d) * bumpF (prefixS E B X lam j j (chiQuad d) - y)
        else 0) ≤
        progAvg N₀ κ a Φ M_r X Lval r (fun d =>
          5000 * (C₅ ^ (j - 1) * Real.exp (-(blockM H 1 : ℝ))) * (Ybad 1).eval (chiQuad d) +
          ∑ i ∈ Finset.Icc 2 j,
            10000 * (2 * (2 * C₅) ^ (j - i) * Real.exp (-(blockM H i : ℝ))) *
              (prefixWNorm E B X u lam r j (i - 1) (chiQuad d) * (Ybad i).eval (chiQuad d) /
                (1 + (prefixS E B X lam j (i - 1) (chiQuad d) - y) ^ 2))) := by
      refine progAvg_mono N₀ κ a Φ hMr_pos Lval r hL_nn (fun d hd hΦ => ?_)
      have h := hpt_bad d hd hΦ
      convert h
    refine le_trans hmono_bad ?_
    rw [progAvg_add, progAvg_const_mul, progAvg_sum]
    have hbad1 : 5000 * (C₅ ^ (j - 1) * Real.exp (-(blockM H 1 : ℝ))) *
        progAvg N₀ κ a Φ M_r X Lval r (fun d => (Ybad 1).eval (chiQuad d)) ≤ c₁ / 8 / Real.sqrt H := by
      obtain ⟨_, hm1, hl1, hc1, _⟩ := hYbad_props 1 (Finset.mem_Icc.mpr ⟨le_rfl, hj⟩)
      have hIoc0 : Finset.Ioc 0 J = Finset.Icc 1 J := by ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [Nat.sub_self, hIoc0] at hl1 hc1
      have htr1 := (abs_le.mp (htr r X (by linarith) (Ybad 1)
        (hl1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (hδ_b0 δ H hδ_pos hδ_le0 hH240))))).2
      have hpow1 : X ^ (-(1 / 11 : ℝ)) * (Ybad 1).coeffNorm ≤ 1 := by
        calc _ ≤ X ^ (-(1 / 11 : ℝ)) * X ^ (1 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_left (hc1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith)
                (hδ_b0 δ H hδ_pos hδ_le0 hH240))) (Real.rpow_nonneg hX_pos.le _)
          _ = X ^ (-(1 / 11 : ℝ) + 1 / 100) := (Real.rpow_add hX_pos _ _).symm
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have havg1 : progAvg N₀ κ a Φ M_r X Lval r (fun d => (Ybad 1).eval (chiQuad d)) ≤ 1 + C_tr := by
        have := mul_le_mul_of_nonneg_left hpow1 hCtr_pos.le; linarith
      have hm1_cube : H ^ 3 ≤ (blockM H 1 : ℝ) := blockM_one_ge (by linarith)
      have hC5_pow : C₅ ^ (j - 1) ≤ (max C₂ (2 * C₅)) ^ J :=
        le_trans (pow_le_pow_left₀ (by linarith) (le_trans (by linarith) (le_max_right C₂ (2 * C₅))) _)
          (pow_le_pow_right₀ (le_trans hC2_ge1 (le_max_left _ _)) (by omega))
      have hH_big : Real.log (1 + 200000 * (2 + C_tr) / c₁) + 10 * Real.log (max C₂ (2 * C₅)) + 20 ≤ H :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hH_ge)
      have ha : 40000 * (2 + C_tr) / c₁ ≤ Real.exp H := by
        have hlog : Real.log (1 + 200000 * (2 + C_tr) / c₁) ≤ H := by
          linarith [Real.log_nonneg (le_trans hC2_ge1 (le_max_left C₂ (2 * C₅)))]
        calc 40000 * (2 + C_tr) / c₁ ≤ 1 + 200000 * (2 + C_tr) / c₁ := by
              have hdiv : 40000 * (2 + C_tr) / c₁ ≤ 200000 * (2 + C_tr) / c₁ :=
                div_le_div_of_nonneg_right (by linarith) hc1_pos.le
              linarith
          _ = Real.exp (Real.log (1 + 200000 * (2 + C_tr) / c₁)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp H := Real.exp_le_exp.mpr hlog
      have hb : (max C₂ (2 * C₅)) ^ J ≤ Real.exp (H ^ 2) := by
        rw [← Real.rpow_natCast _ J, Real.rpow_def_of_pos (by linarith [le_max_left C₂ (2 * C₅)])]
        apply Real.exp_le_exp.mpr
        have hlogH : Real.log H ≤ H := by linarith [Real.log_le_sub_one_of_pos hH_pos]
        have hJ_le' : (J : ℝ) ≤ 7 * H := by linarith
        have hlogM : 10 * Real.log (max C₂ (2 * C₅)) ≤ H := by
          have : 0 ≤ Real.log (1 + 200000 * (2 + C_tr) / c₁) := Real.log_nonneg (by
            have : 0 ≤ 200000 * (2 + C_tr) / c₁ := by positivity
            linarith)
          linarith
        have hmul : Real.log (max C₂ (2 * C₅)) * (J : ℝ) ≤ (H / 10) * (7 * H) :=
          mul_le_mul (by linarith) hJ_le' (Nat.cast_nonneg _) (by linarith)
        have hH2_nn : 0 ≤ H ^ 2 := sq_nonneg H
        linarith
      have hc : Real.sqrt H ≤ Real.exp H := by
        have hsq_H := sqrt_le_self_of_ge_one (by linarith : 1 ≤ H)
        linarith [Real.add_one_le_exp H]
      have hprod : (40000 * (2 + C_tr) / c₁) * (max C₂ (2 * C₅)) ^ J * Real.sqrt H ≤ Real.exp (blockM H 1 : ℝ) := by
        calc _ ≤ Real.exp H * Real.exp (H ^ 2) * Real.exp H :=
              mul_le_mul (mul_le_mul ha hb (by positivity) (Real.exp_pos _).le) hc hsqH_pos.le (by positivity)
          _ = Real.exp (H ^ 2 + 2 * H) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (H ^ 3) := Real.exp_le_exp.mpr (sq_add_two_le_cube hH240)
          _ ≤ Real.exp (blockM H 1 : ℝ) := Real.exp_le_exp.mpr hm1_cube
      calc 5000 * (C₅ ^ (j - 1) * Real.exp (-(blockM H 1 : ℝ))) * _
          ≤ 5000 * ((max C₂ (2 * C₅)) ^ J * Real.exp (-(blockM H 1 : ℝ))) * (2 + C_tr) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC5_pow (Real.exp_pos _).le) (by norm_num))
              (by linarith) (by
                have hz : progAvg N₀ κ a Φ M_r X Lval r (fun _ => (0 : ℝ)) = 0 := by simp [progAvg]
                rw [← hz]; exact progAvg_mono N₀ κ a Φ hMr_pos Lval r hL_nn fun d _ _ =>
                  (hYbad_props 1 (Finset.mem_Icc.mpr ⟨le_rfl, hj⟩)).1 (chiQuad d) (fun p => by
                    unfold chiQuad; rcases jacobiSym.trichotomy d p with h | h | h <;> simp [h])) (by positivity)
        _ ≤ c₁ / 8 / Real.sqrt H := by
            rw [Real.exp_neg, show 5000 * ((max C₂ (2 * C₅)) ^ J * (Real.exp (blockM H 1 : ℝ))⁻¹) * (2 + C_tr) =
                (5000 * (2 + C_tr) * (max C₂ (2 * C₅)) ^ J) / Real.exp (blockM H 1 : ℝ) by ring,
              div_le_div_iff₀ (Real.exp_pos _) hsqH_pos]
            have hmul := mul_le_mul_of_nonneg_left hprod hc1_pos.le
            have hsimp : c₁ * (40000 * (2 + C_tr) / c₁ * (max C₂ (2 * C₅)) ^ J * Real.sqrt H) =
                40000 * (2 + C_tr) * (max C₂ (2 * C₅)) ^ J * Real.sqrt H := by field_simp [hc1_pos.ne']
            linarith
    have hbad_ge2 :
        ∑ i ∈ Finset.Icc 2 j,
          progAvg N₀ κ a Φ M_r X Lval r (fun d =>
            10000 * (2 * (2 * C₅) ^ (j - i) * Real.exp (-(blockM H i : ℝ))) *
              (prefixWNorm E B X u lam r j (i - 1) (chiQuad d) * (Ybad i).eval (chiQuad d) /
                (1 + (prefixS E B X lam j (i - 1) (chiQuad d) - y) ^ 2))) ≤ c₁ / 8 / Real.sqrt H := by
      have hterm : ∀ i ∈ Finset.Icc 2 j,
          progAvg N₀ κ a Φ M_r X Lval r (fun d =>
            10000 * (2 * (2 * C₅) ^ (j - i) * Real.exp (-(blockM H i : ℝ))) *
              (prefixWNorm E B X u lam r j (i - 1) (chiQuad d) * (Ybad i).eval (chiQuad d) /
                (1 + (prefixS E B X lam j (i - 1) (chiQuad d) - y) ^ 2))) ≤
          200000 * C_unit / Real.sqrt H * ((2 * C₅) ^ (j - i) * Real.exp (-(blockM H i : ℝ))) := by
        intro i hi
        have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
        have hij : i ≤ j := (Finset.mem_Icc.mp hi).2
        obtain ⟨hnn_i, hmean_i, hlen_i, hcn_i, hsupp_i⟩ := hYbad_props i (Finset.mem_Icc.mpr ⟨by omega, hij⟩)
        rw [progAvg_const_mul]
        let K_max : ℤ := ⌈∑ d ∈ coprimeProgFinset N₀ κ a X, |prefixS E B X lam j (i - 1) (chiQuad d) - y|⌉ + 1
        have hcov : progAvg N₀ κ a Φ M_r X Lval r (fun d =>
            prefixWNorm E B X u lam r j (i - 1) (chiQuad d) * (Ybad i).eval (chiQuad d) /
              (1 + (prefixS E B X lam j (i - 1) (chiQuad d) - y) ^ 2)) ≤ 10 * (C_unit / Real.sqrt H) := by
          have hpt_cov : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
              prefixWNorm E B X u lam r j (i - 1) (chiQuad d) * (Ybad i).eval (chiQuad d) /
                (1 + (prefixS E B X lam j (i - 1) (chiQuad d) - y) ^ 2) ≤
              ∑ k ∈ Finset.Icc (-K_max) K_max,
                (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
                  (if |prefixS E B X lam j (i - 1) (chiQuad d) - (y + (k : ℝ))| ≤ 1 then
                    prefixWNorm E B X u lam r j (i - 1) (chiQuad d) * (Ybad i).eval (chiQuad d) else 0) := by
            intro d hd _
            have hχ : ∀ p : ℕ, chiQuad d p = 0 ∨ chiQuad d p = 1 ∨ chiQuad d p = -1 := fun p => by
              unfold chiQuad; rcases jacobiSym.trichotomy d p with h | h | h <;> simp [h]
            have hWY_nn : 0 ≤ prefixWNorm E B X u lam r j (i - 1) (chiQuad d) * (Ybad i).eval (chiQuad d) :=
              mul_nonneg (Finset.prod_nonneg fun k _ => div_nonneg (blockW_pos E B X u lam r j k _).le
                (blockZ_pos E B h2B hhasse X u lam r j k).le) (hnn_i (chiQuad d) hχ)
            have hbd_K : |prefixS E B X lam j (i - 1) (chiQuad d) - y| ≤ (K_max : ℝ) := by
              have h1 := Finset.single_le_sum (f := fun d' => |prefixS E B X lam j (i - 1) (chiQuad d') - y|)
                (fun _ _ => abs_nonneg _) hd
              have h2 := Int.le_ceil (∑ d' ∈ coprimeProgFinset N₀ κ a X, |prefixS E B X lam j (i - 1) (chiQuad d') - y|)
              dsimp only [K_max]; push_cast; linarith
            rw [div_eq_mul_one_div]
            calc _ ≤ (prefixWNorm E B X u lam r j (i - 1) (chiQuad d) * (Ybad i).eval (chiQuad d)) *
                  ∑ k ∈ Finset.Icc (-K_max) K_max, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
                    (if |prefixS E B X lam j (i - 1) (chiQuad d) - (y + (k : ℝ))| ≤ 1 then (1 : ℝ) else 0) :=
                  mul_le_mul_of_nonneg_left (inv_one_add_sq_le_unit_sum hbd_K) hWY_nn
              _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; split_ifs <;> ring
          calc _ ≤ ∑ k ∈ Finset.Icc (-K_max) K_max, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2) *
                (C_unit / Real.sqrt H) := by
                refine le_trans (progAvg_mono N₀ κ a Φ hMr_pos Lval r hL_nn hpt_cov) ?_
                rw [progAvg_sum]; apply Finset.sum_le_sum; intro k _
                rw [progAvg_const_mul]
                exact mul_le_mul_of_nonneg_left
                  (hp1_X X hX4 u lam hu0 huK hlam0 hlam1 r j (i - 1) (by omega) (by omega) hjJ (Ybad i)
                    (hsupp_i hi2) hnn_i hmean_i hlen_i hcn_i (y + (k : ℝ))) (by positivity)
            _ = (∑ k ∈ Finset.Icc (-K_max) K_max, (1 : ℝ) / (1 + (((|k| - 1).toNat : ℕ) : ℝ) ^ 2)) * (C_unit / Real.sqrt H) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ 10 * (C_unit / Real.sqrt H) := mul_le_mul_of_nonneg_right (sum_inv_one_add_sq_int_le K_max) (by positivity)
        calc _ ≤ 10000 * (2 * (2 * C₅) ^ (j - i) * Real.exp (-(blockM H i : ℝ))) * (10 * (C_unit / Real.sqrt H)) :=
              mul_le_mul_of_nonneg_left hcov (by positivity)
          _ = 200000 * C_unit / Real.sqrt H * ((2 * C₅) ^ (j - i) * Real.exp (-(blockM H i : ℝ))) := by ring
      have hM1 := hδ_Mreq δ hδ_pos hδ_le0
      have hδC5 : 2 * (Real.log (2 * C₅) + 1) ≤ δ ^ (-(3 / 4 : ℝ)) := by
        have hlog_le : Real.log (2 * C₅) ≤ Real.log (max C₂ (2 * C₅)) := Real.log_le_log (by linarith) (le_max_right _ _)
        linarith [le_trans (le_max_left _ _) hM1]
      have hgeom := sum_C_pow_exp_neg_blockM_le (by linarith : 1 ≤ 2 * C₅) (by linarith) hδ_pos hδC5 hjJ
      calc _ ≤ ∑ i ∈ Finset.Icc 2 j, 200000 * C_unit / Real.sqrt H * ((2 * C₅) ^ (j - i) * Real.exp (-(blockM H i : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = 200000 * C_unit / Real.sqrt H * ∑ i ∈ Finset.Icc 2 j, (2 * C₅) ^ (j - i) * Real.exp (-(blockM H i : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 200000 * C_unit / Real.sqrt H * (2 * (c₁ / (4000000 * (C_unit + CU)))) :=
            mul_le_mul_of_nonneg_left (hgeom.trans (mul_le_mul_of_nonneg_left hexp_δ_low (by norm_num))) (by positivity)
        _ ≤ 200000 * (C_unit + CU) / Real.sqrt H * (2 * (c₁ / (4000000 * (C_unit + CU)))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact div_le_div_of_nonneg_right (by linarith) hsqH_pos.le
        _ = 400000 / 4000000 * c₁ / Real.sqrt H := by
            have hne : C_unit + CU ≠ 0 := by positivity
            field_simp [hne]; ring
        _ ≤ c₁ / 8 / Real.sqrt H := div_le_div_of_nonneg_right (by linarith) hsqH_pos.le
    have hadd : c₁ / 8 / Real.sqrt H + c₁ / 8 / Real.sqrt H = c₁ / 4 / Real.sqrt H := by ring
    linarith
  -- Step 5: Combine Steps 2, 3, 4 on the retained good set G_j ∩ {|S^{[j]} - y| ≤ W}!
  have hgood_bump_ge : 3 / 4 * c₁ / Real.sqrt H ≤
      progAvg N₀ κ a Φ M_r X Lval r (fun d =>
        if (∀ i ∈ Finset.Icc 1 j,
              |blockP E B X j i (chiQuad d)| ≤ (blockM H i : ℝ) / C₀ ∧
              blockD E B X i (chiQuad d) ≤ (blockM H i : ℝ) / C₀) ∧
            |prefixS E B X lam j j (chiQuad d) - y| ≤ W then
          prefixWNorm E B X u lam r j j (chiQuad d) * bumpF (prefixS E B X lam j j (chiQuad d) - y)
        else 0) := by
    have hsplit_pt : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
        prefixWNorm E B X u lam r j j (chiQuad d) * bumpF (prefixS E B X lam j j (chiQuad d) - y) ≤
        (if (∀ i ∈ Finset.Icc 1 j,
              |blockP E B X j i (chiQuad d)| ≤ (blockM H i : ℝ) / C₀ ∧
              blockD E B X i (chiQuad d) ≤ (blockM H i : ℝ) / C₀) ∧
            |prefixS E B X lam j j (chiQuad d) - y| ≤ W then
          prefixWNorm E B X u lam r j j (chiQuad d) * bumpF (prefixS E B X lam j j (chiQuad d) - y) else 0) +
        (if W < |prefixS E B X lam j j (chiQuad d) - y| then
          prefixWNorm E B X u lam r j j (chiQuad d) * bumpF (prefixS E B X lam j j (chiQuad d) - y) else 0) +
        (if ¬ (∀ i ∈ Finset.Icc 1 j,
              |blockP E B X j i (chiQuad d)| ≤ (blockM H i : ℝ) / C₀ ∧
              blockD E B X i (chiQuad d) ≤ (blockM H i : ℝ) / C₀) then
          prefixWNorm E B X u lam r j j (chiQuad d) * bumpF (prefixS E B X lam j j (chiQuad d) - y) else 0) := by
      intro d _ _
      have hnn : 0 ≤ prefixWNorm E B X u lam r j j (chiQuad d) * bumpF (prefixS E B X lam j j (chiQuad d) - y) :=
        mul_nonneg (Finset.prod_nonneg fun k _ => div_nonneg (blockW_pos E B X u lam r j k _).le
          (blockZ_pos E B h2B hhasse X u lam r j k).le) (bumpF_nonneg _)
      by_cases hG : ∀ i ∈ Finset.Icc 1 j,
          |blockP E B X j i (chiQuad d)| ≤ (blockM H i : ℝ) / C₀ ∧
          blockD E B X i (chiQuad d) ≤ (blockM H i : ℝ) / C₀
      · by_cases hW : |prefixS E B X lam j j (chiQuad d) - y| ≤ W
        · rw [if_pos ⟨hG, hW⟩, if_neg (by linarith), if_neg (not_not.mpr hG)]; linarith
        · push Not at hW; rw [if_neg (by intro h; linarith [h.2]), if_pos hW, if_neg (not_not.mpr hG)]; linarith
      · rw [if_neg (by intro h; exact hG h.1), if_pos hG]; split_ifs <;> linarith
    have hmono := progAvg_mono N₀ κ a Φ hMr_pos Lval r hL_nn hsplit_pt
    rw [progAvg_add, progAvg_add] at hmono
    have htail_eq : progAvg N₀ κ a Φ M_r X Lval r (fun d =>
        if W < |prefixS E B X lam j j (chiQuad d) - y| then
          prefixWNorm E B X u lam r j j (chiQuad d) * bumpF (prefixS E B X lam j j (chiQuad d) - y)
        else 0) ≤ c₁ / 4 / Real.sqrt H := by
      convert htail_prune
    have hbad_eq : progAvg N₀ κ a Φ M_r X Lval r (fun d =>
        if ¬ (∀ i ∈ Finset.Icc 1 j,
              |blockP E B X j i (chiQuad d)| ≤ (blockM H i : ℝ) / C₀ ∧
              blockD E B X i (chiQuad d) ≤ (blockM H i : ℝ) / C₀) then
          prefixWNorm E B X u lam r j j (chiQuad d) * bumpF (prefixS E B X lam j j (chiQuad d) - y)
        else 0) ≤ c₁ / 4 / Real.sqrt H := by
      convert hbad_prune
    have hmono' : progAvg N₀ κ a Φ M_r X Lval r (fun d =>
        prefixWNorm E B X u lam r j j (chiQuad d) * bumpF (prefixS E B X lam j j (chiQuad d) - y)) ≤
        progAvg N₀ κ a Φ M_r X Lval r (fun d =>
          if (∀ i ∈ Finset.Icc 1 j,
                |blockP E B X j i (chiQuad d)| ≤ (blockM H i : ℝ) / C₀ ∧
                blockD E B X i (chiQuad d) ≤ (blockM H i : ℝ) / C₀) ∧
              |prefixS E B X lam j j (chiQuad d) - y| ≤ W then
            prefixWNorm E B X u lam r j j (chiQuad d) * bumpF (prefixS E B X lam j j (chiQuad d) - y)
          else 0) +
        progAvg N₀ κ a Φ M_r X Lval r (fun d =>
          if W < |prefixS E B X lam j j (chiQuad d) - y| then
            prefixWNorm E B X u lam r j j (chiQuad d) * bumpF (prefixS E B X lam j j (chiQuad d) - y)
          else 0) +
        progAvg N₀ κ a Φ M_r X Lval r (fun d =>
          if ¬ (∀ i ∈ Finset.Icc 1 j,
                |blockP E B X j i (chiQuad d)| ≤ (blockM H i : ℝ) / C₀ ∧
                blockD E B X i (chiQuad d) ≤ (blockM H i : ℝ) / C₀) then
            prefixWNorm E B X u lam r j j (chiQuad d) * bumpF (prefixS E B X lam j j (chiQuad d) - y)
          else 0) := by
      convert hmono
    have hcomb : 5 / 4 * c₁ / Real.sqrt H - c₁ / 4 / Real.sqrt H - c₁ / 4 / Real.sqrt H =
        3 / 4 * c₁ / Real.sqrt H := by ring
    linarith [hmono', hprog_bump_ge, htail_eq, hbad_eq, hcomb]
  -- Step 6: On G_j ∩ {|S^{[j]} - y| ≤ W}, compare W^{[j]} * bumpF ≤ (15000 / ∏ Z_i) * exp(u S^{[j]} - r ∑ P_i)!
  have hprodZ_ge := (h41_X X hX1 u lam hu0 huK hlam0 hlam1 r j j hj le_rfl hjJ).1.1
  have hprodZ_pos : 0 < ∏ i ∈ Finset.Icc 1 j, blockZ E B X u lam r j i :=
    Finset.prod_pos fun i _ => blockZ_pos E B h2B hhasse X u lam r j i
  have hpt_final : ∀ d ∈ coprimeProgFinset N₀ κ a X, Φ.Φ ((κ : ℝ) * (d : ℝ) / X) ≠ 0 →
      (if (∀ i ∈ Finset.Icc 1 j,
            |blockP E B X j i (chiQuad d)| ≤ (blockM H i : ℝ) / C₀ ∧
            blockD E B X i (chiQuad d) ≤ (blockM H i : ℝ) / C₀) ∧
          |prefixS E B X lam j j (chiQuad d) - y| ≤ W then
        prefixWNorm E B X u lam r j j (chiQuad d) * bumpF (prefixS E B X lam j j (chiQuad d) - y) else 0) ≤
      (15000 / (cZ * Real.exp (blockH X j * Psi E lam u))) *
        (if (∀ i ∈ Finset.Icc 1 j,
              |blockP E B X j i (chiQuad d)| ≤ (blockM H i : ℝ) / C₀ ∧
              blockD E B X i (chiQuad d) ≤ (blockM H i : ℝ) / C₀) ∧
            |prefixS E B X lam j j (chiQuad d) - y| ≤ W then
          Real.exp (u * prefixS E B X lam j j (chiQuad d) -
            (r.1 : ℝ) * ∑ i ∈ Finset.Icc 1 j, blockP E B X j i (chiQuad d)) else 0) := by
    intro d _ _
    split_ifs with hcond
    · obtain ⟨hG, _⟩ := hcond
      have hχ : ∀ p : ℕ, chiQuad d p = 0 ∨ chiQuad d p = 1 ∨ chiQuad d p = -1 := fun p => by
        unfold chiQuad; rcases jacobiSym.trichotomy d p with h | h | h <;> simp [h]
      have hbf5000 : bumpF (prefixS E B X lam j j (chiQuad d) - y) ≤ 5000 :=
        le_trans (bumpF_le_inv_one_add_sq _) (div_le_self (by norm_num) (by linarith [sq_nonneg (prefixS E B X lam j j (chiQuad d) - y)]))
      -- On G_j: ∏ W_i ≤ 3 * exp(u S^{[j]} - r ∑ P_i)
      have hprodW_le : ∏ i ∈ Finset.Icc 1 j, blockW E B X u lam r j i (chiQuad d) ≤
          3 * Real.exp (u * prefixS E B X lam j j (chiQuad d) -
            (r.1 : ℝ) * ∑ i ∈ Finset.Icc 1 j, blockP E B X j i (chiQuad d)) := by
        have hpt_i : ∀ i ∈ Finset.Icc 1 j,
            blockW E B X u lam r j i (chiQuad d) ≤
              Real.exp (3 * Real.exp (-(blockM H i : ℝ))) *
                Real.exp (u * blockS E B X lam j i (chiQuad d) - (r.1 : ℝ) * blockP E B X j i (chiQuad d)) := by
          intro i hi
          have h1 := (abs_le.mp (abs_blockW_sub_exp_of_good E B hcp (by linarith : 0 < logLog X) hK hu0 huK hlam0 hlam1 r j i (chiQuad d) hχ
            (hG i hi).1 (hG i hi).2)).2
          have h2 : 1 + 3 * Real.exp (-(blockM H i : ℝ)) ≤ Real.exp (3 * Real.exp (-(blockM H i : ℝ))) := by
            linarith [Real.add_one_le_exp (3 * Real.exp (-(blockM H i : ℝ)))]
          calc blockW E B X u lam r j i (chiQuad d)
              ≤ (1 + 3 * Real.exp (-(blockM H i : ℝ))) *
                  Real.exp (u * blockS E B X lam j i (chiQuad d) - (r.1 : ℝ) * blockP E B X j i (chiQuad d)) := by linarith
            _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        calc ∏ i ∈ Finset.Icc 1 j, blockW E B X u lam r j i (chiQuad d)
            ≤ ∏ i ∈ Finset.Icc 1 j, (Real.exp (3 * Real.exp (-(blockM H i : ℝ))) *
                Real.exp (u * blockS E B X lam j i (chiQuad d) - (r.1 : ℝ) * blockP E B X j i (chiQuad d))) :=
              prod_le_prod_of_nonneg _ (fun i _ => (blockW_pos E B X u lam r j i _).le) hpt_i
          _ = (Real.exp (3 * ∑ i ∈ Finset.Icc 1 j, Real.exp (-(blockM H i : ℝ)))) *
              Real.exp (u * prefixS E B X lam j j (chiQuad d) -
                (r.1 : ℝ) * ∑ i ∈ Finset.Icc 1 j, blockP E B X j i (chiQuad d)) := by
              rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, ← Finset.mul_sum]
              congr 2; unfold prefixS
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          _ ≤ 3 * Real.exp (u * prefixS E B X lam j j (chiQuad d) -
                (r.1 : ℝ) * ∑ i ∈ Finset.Icc 1 j, blockP E B X j i (chiQuad d)) := by
              apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
              have hs := sum_exp_neg_blockM_le (by linarith) hδ_pos (le_trans hδ_le0 hδ0_le14) hjJ
              have h6_le1 : 3 * (2 * Real.exp (-(δ ^ (-(3 / 4 : ℝ))))) ≤ 1 := by
                have h10 : 10 ≤ δ ^ (-(3 / 4 : ℝ)) := le_trans (le_max_left _ _) hδ_Mlow
                have h6e : (6 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
                rw [Real.exp_neg]
                have hinv : (Real.exp (δ ^ (-(3 / 4 : ℝ))))⁻¹ ≤ 1 / 6 := by
                  rw [one_div]; exact inv_anti₀ (by norm_num) (le_trans h6e (Real.exp_le_exp.mpr h10))
                linarith
              calc Real.exp (3 * ∑ i ∈ Finset.Icc 1 j, Real.exp (-(blockM H i : ℝ)))
                  ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
                _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hWN_eq : prefixWNorm E B X u lam r j j (chiQuad d) =
          (∏ i ∈ Finset.Icc 1 j, blockW E B X u lam r j i (chiQuad d)) /
            (∏ i ∈ Finset.Icc 1 j, blockZ E B X u lam r j i) := by
        unfold prefixWNorm blockWNorm; exact Finset.prod_div_distrib _ _
      rw [hWN_eq]
      calc (∏ i ∈ Finset.Icc 1 j, blockW E B X u lam r j i (chiQuad d)) /
            (∏ i ∈ Finset.Icc 1 j, blockZ E B X u lam r j i) * bumpF (prefixS E B X lam j j (chiQuad d) - y)
          ≤ (3 * Real.exp (u * prefixS E B X lam j j (chiQuad d) -
              (r.1 : ℝ) * ∑ i ∈ Finset.Icc 1 j, blockP E B X j i (chiQuad d))) /
            (cZ * Real.exp (blockH X j * Psi E lam u)) * 5000 :=
            mul_le_mul (div_le_div₀ (by positivity) hprodW_le (by positivity) hprodZ_ge) hbf5000 (bumpF_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [mul_zero]
  have hmono_final := progAvg_mono N₀ κ a Φ hMr_pos Lval r hL_nn hpt_final
  rw [progAvg_const_mul] at hmono_final
  have hstep : 3 / 4 * c₁ / Real.sqrt H ≤ (15000 / (cZ * Real.exp (blockH X j * Psi E lam u))) *
      progAvg N₀ κ a Φ M_r X Lval r (fun d =>
        if (∀ i ∈ Finset.Icc 1 j,
              |blockP E B X j i (chiQuad d)| ≤ (blockM H i : ℝ) / C₀ ∧
              blockD E B X i (chiQuad d) ≤ (blockM H i : ℝ) / C₀) ∧
            |prefixS E B X lam j j (chiQuad d) - y| ≤ W then
          Real.exp (u * prefixS E B X lam j j (chiQuad d) -
            (r.1 : ℝ) * ∑ i ∈ Finset.Icc 1 j, blockP E B X j i (chiQuad d)) else 0) := by
    exact le_trans hgood_bump_ge (by convert hmono_final)
  have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ cZ * Real.exp (blockH X j * Psi E lam u) / 15000 by positivity)
  have hcancel : (cZ * Real.exp (blockH X j * Psi E lam u) / 15000) *
      (15000 / (cZ * Real.exp (blockH X j * Psi E lam u))) = 1 := by
    have hne : cZ * Real.exp (blockH X j * Psi E lam u) ≠ 0 := by positivity
    field_simp [hne]
  rw [← mul_assoc, hcancel, one_mul] at hmul
  have hLHS_ge : c_low * Real.exp (blockH X j * Psi E lam u) / Real.sqrt H ≤
      (cZ * Real.exp (blockH X j * Psi E lam u) / 15000) * (3 / 4 * c₁ / Real.sqrt H) := by
    dsimp only [c_low]
    have heq : (cZ * Real.exp (blockH X j * Psi E lam u) / 15000) * (3 / 4 * c₁ / Real.sqrt H) =
        3 * (cZ * c₁ / 60000 * Real.exp (blockH X j * Psi E lam u) / Real.sqrt H) := by ring
    rw [heq]; linarith [show 0 ≤ cZ * c₁ / 60000 * Real.exp (blockH X j * Psi E lam u) / Real.sqrt H by positivity]
  exact le_trans hLHS_ge hmul

end ShaTwistTails.Proofs
