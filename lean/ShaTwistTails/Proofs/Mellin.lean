-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ShaTwistTails.Defs

@[expose] public section

namespace ShaTwistTails

/-- Real part of the unintegrated identity in Chandee (arXiv:0906.4177, Lemma 2.4),
specialized to the two gamma shifts of the normalized elliptic curve L-function.
The ordinates `γ` include multiplicities. The point `s = 1` is excluded. -/
def MellinExplicitIdentity (α β : ℕ → ℂ) (D_L D_L' : ℝ → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x → ∀ s : ℝ, 1 / 2 < s → s ≠ 1 →
    D_L s =
      (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        satakeCoeff α β n * (n : ℝ) ^ (-s) * Real.log (x / (n : ℝ))) / Real.log x +
      (-D_L' s) / Real.log x +
      (∑' k : ℕ, (mellinZeroTerm x s (γ k)).re) / Real.log x +
      ((∑' n : ℕ, mellinTrivialTerm x s (1 / 2) n) +
       (∑' n : ℕ, mellinTrivialTerm x s (3 / 2) n)) / Real.log x

/-! ## Absolute convergence and estimates -/

/-- The entire oscillation of the complex power disappears in the norm. -/
theorem norm_mellinZeroTerm {x : ℝ} (hx : 0 < x) (s t : ℝ) :
    ‖mellinZeroTerm x s t‖ = x ^ (1 / 2 - s) * (1 / ((s - 1 / 2) ^ 2 + t ^ 2)) := by
  let z : ℂ := (1 / 2 : ℝ) + t * Complex.I - s
  have hre : z.re = 1 / 2 - s := by simp [z]
  have him : z.im = t := by simp [z]
  change ‖(x : ℂ) ^ z / z ^ 2‖ = _
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_pow,
    Complex.sq_norm, Complex.normSq_apply, hre, him, mul_one_div]
  congr 1
  ring

/-- The sum of the norms is exactly the completed-zero majorant. -/
theorem hasSum_norm_mellinZeroTerm {x s : ℝ} {γ : ℕ → ℝ} (hx : 0 < x)
    (hγ : Summable (fun k : ℕ => 1 / ((s - 1 / 2) ^ 2 + (γ k) ^ 2))) :
    HasSum (fun k : ℕ => ‖mellinZeroTerm x s (γ k)‖)
      (x ^ (1 / 2 - s) * ∑' k : ℕ, 1 / ((s - 1 / 2) ^ 2 + (γ k) ^ 2)) := by
  simp_rw [norm_mellinZeroTerm hx]
  exact hγ.hasSum.mul_left _

/-- To pass from a complex explicit formula to the real sum in the input. -/
theorem re_tsum_mellinZeroTerm {x s : ℝ} {γ : ℕ → ℝ} (hx : 0 < x)
    (hγ : Summable (fun k : ℕ => 1 / ((s - 1 / 2) ^ 2 + (γ k) ^ 2))) :
    (∑' k : ℕ, mellinZeroTerm x s (γ k)).re =
      ∑' k : ℕ, (mellinZeroTerm x s (γ k)).re :=
  Complex.re_tsum (hasSum_norm_mellinZeroTerm hx hγ).summable.of_norm

private theorem mellin_comparison {f g : ℕ → ℝ} {a : ℝ} (hg : HasSum g a)
    (hf : ∀ i, |f i| ≤ g i) : Summable f ∧ |∑' i, f i| ≤ a := by
  have hfg : ∀ i, ‖f i‖ ≤ g i := by simpa only [Real.norm_eq_abs] using hf
  have hs : Summable f := hg.summable.of_norm_bounded hfg
  exact ⟨hs, by simpa only [Real.norm_eq_abs] using hs.hasSum.norm_le_of_bounded hg hfg⟩

/-- The sum of the real parts converges and has the same majorant. -/
theorem mellinZeroTerm_re_bound {x s : ℝ} {γ : ℕ → ℝ} (hx : 0 < x)
    (hγ : Summable (fun k : ℕ => 1 / ((s - 1 / 2) ^ 2 + (γ k) ^ 2))) :
    Summable (fun k : ℕ => (mellinZeroTerm x s (γ k)).re) ∧
    |∑' k : ℕ, (mellinZeroTerm x s (γ k)).re| ≤
      x ^ (1 / 2 - s) * ∑' k : ℕ, 1 / ((s - 1 / 2) ^ 2 + (γ k) ^ 2) :=
  mellin_comparison (hasSum_norm_mellinZeroTerm hx hγ) (fun _ => Complex.abs_re_le_norm _)

/-- For either gamma shift the denominator is at least one, and after factoring
out `x ^ (1 / 2 - s)` the numerator is at most `1 / 2 / 2 ^ n`. -/
theorem abs_mellinTrivialTerm_le {x s a : ℝ} (hx : 2 ≤ x) (hs : 1 / 2 < s)
    (ha : 1 / 2 ≤ a) (n : ℕ) :
    |mellinTrivialTerm x s a n| ≤ x ^ (1 / 2 - s) / 2 / 2 ^ n := by
  have hx0 : 0 < x := by linarith
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : 1 ≤ 2 * (n : ℝ) + a + s := by linarith
  unfold mellinTrivialTerm
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ x ^ (-(2 * (n : ℝ) + a) - s) := div_le_self (by positivity) (one_le_pow₀ hd)
    _ ≤ x ^ (1 / 2 - s - 1 - (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = x ^ (1 / 2 - s) / x / x ^ n := by
      rw [Real.rpow_sub hx0 _ (n : ℝ), Real.rpow_natCast, Real.rpow_sub_one hx0.ne']
    _ ≤ _ := by gcongr

/-- Each trivial-zero series is dominated by a geometric series. -/
theorem mellinTrivialTerm_bound {x s a : ℝ} (hx : 2 ≤ x) (hs : 1 / 2 < s)
    (ha : 1 / 2 ≤ a) :
    Summable (mellinTrivialTerm x s a) ∧
    |∑' n : ℕ, mellinTrivialTerm x s a n| ≤ x ^ (1 / 2 - s) :=
  mellin_comparison (hasSum_geometric_two' _) (abs_mellinTrivialTerm_le hx hs ha)

/-! ## The estimate used in the real integral -/

private theorem mellin_residual {w d d' z t₁ t₂ l : ℝ} (hl : l ≠ 0)
    (h : d = w / l + (-d') / l + z / l + (t₁ + t₂) / l) :
    |w - (d * l + d')| ≤ |z| + (|t₁| + |t₂|) := by
  rw [← add_div, ← add_div, ← add_div, eq_div_iff hl] at h
  have heq : w - (d * l + d') = -(z + (t₁ + t₂)) := by
    rw [h]
    ring
  rw [heq, abs_neg]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))

/-- Nonnegativity of the uniform trivial-zero constant. -/
theorem mellinCM_nonneg : 0 ≤ 2 / Real.log 2 :=
  div_nonneg (by norm_num) (Real.log_pos (by norm_num)).le

/-- The final estimate of `EllipticRHExplicitInput.analytic_data` off `s = 1`,
with the uniform constant `C_M = 2 / log 2`. -/
theorem MellinExplicitIdentity.bound {α β : ℕ → ℂ} {D_L D_L' : ℝ → ℝ} {γ : ℕ → ℝ}
    (hM : MellinExplicitIdentity α β D_L D_L' γ)
    (hγ : ∀ s : ℝ, 1 / 2 < s → Summable (fun k : ℕ => 1 / ((s - 1 / 2) ^ 2 + (γ k) ^ 2)))
    (x : ℝ) (hx : 2 ≤ x) (s : ℝ) (hs : 1 / 2 < s) (hs1 : s ≠ 1) :
    |(∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        satakeCoeff α β n * (n : ℝ) ^ (-s) * Real.log (x / (n : ℝ))) -
      (D_L s * Real.log x + D_L' s)| ≤
      x ^ (1 / 2 - s) * (∑' k : ℕ, 1 / ((s - 1 / 2) ^ 2 + (γ k) ^ 2)) +
      2 / Real.log 2 * x ^ (1 / 2 - s) * Real.log x := by
  have hx0 : 0 < x := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hz := (mellinZeroTerm_re_bound hx0 (hγ s hs)).2
  have ht₁ := (mellinTrivialTerm_bound hx hs (le_refl (1 / 2 : ℝ))).2
  have ht₂ := (mellinTrivialTerm_bound hx hs (show (1 / 2 : ℝ) ≤ 3 / 2 by norm_num)).2
  refine (mellin_residual (h2.trans_le hlog).ne' (hM x hx s hs hs1)).trans (add_le_add hz ?_)
  refine (add_le_add ht₁ ht₂).trans ?_
  rw [← two_mul]
  calc
    _ = 2 / Real.log 2 * x ^ (1 / 2 - s) * Real.log 2 := by
      rw [mul_right_comm, div_mul_cancel₀ _ h2.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

end ShaTwistTails
