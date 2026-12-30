import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorConjugation

/-!
# Uniform amplitude rate on a positive fractional count window
-/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The squared normalization of the shifted transform is
`exp(O(t⁻¹))` on any fixed positive fraction of a peak of size `t³`. -/
theorem gammaConjugationAmplitude_sq_le_at_scale {a d α t γ : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hα : 0 < α) (ht : 1 ≤ t)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hγ : γ ≤ 2 * α / (a * t ^ 2))
    {k y : ℕ} (hky : 2 * k ≤ y) (hk : (k : ℝ) ≤ α * t)
    (hy : d * t ^ 3 ≤ (y : ℝ)) (hy₄ : (y : ℝ) ≤ 4 * t ^ 3) :
    gammaConjugationAmplitude γ k y ^ 2 ≤
      Real.exp (2 * (((3 * α + α ^ 2) / d + 16 * α ^ 2 / a ^ 2) + α ^ 2 / a) / t) := by
  have ht₀ : 0 < t := by linarith
  have hy₀ : (0 : ℝ) < y := (show 0 < d * t ^ 3 by positivity).trans_le hy
  have hy_nat : 0 < y := by exact_mod_cast hy₀
  let b := 2 * (k : ℝ) / (2 * ((y - k : ℕ) : ℝ) + 1)
  let e := b / 4 + (k : ℝ) ^ 2 / (2 * ((y - k : ℕ) : ℝ)) +
    ((k : ℝ) * γ + (y : ℝ) * γ ^ 2) / 2
  obtain ⟨hAmp₀, hAmp⟩ := gammaConjugationAmplitude_bounds hγ₀ hγ₁ hky hy_nat
  have hAmp_nonneg : 0 ≤ gammaConjugationAmplitude γ k y := (Real.exp_pos _).le.trans hAmp₀
  have hbase := gammaOutputWeight_error_le_inv_scale ha hd hα ht hγ₀ hγ hky hk hy hy₄
  have hden : (y : ℝ) ≤ 2 * ((y - k : ℕ) : ℝ) := by
    exact_mod_cast (show y ≤ 2 * (y - k) by omega)
  have hcount : (k : ℝ) ^ 2 / (2 * ((y - k : ℕ) : ℝ)) ≤
      ((k : ℝ) + (k : ℝ) ^ 2) / (y : ℝ) := by
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hy₀ hden).trans
      (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) hy₀.le)
  have hscale : (k : ℝ) * γ / 2 ≤ (α ^ 2 / a) / t := by
    calc
      _ ≤ (α * t) * (2 * α / (a * t ^ 2)) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul hk hγ hγ₀ (by positivity)) (by norm_num)
      _ = _ := by field_simp [ha.ne', ht₀.ne']
  have hb₀ : 0 ≤ b := by dsimp [b]; positivity
  have hs₀ : 0 ≤ (y : ℝ) * γ ^ 2 := by positivity
  have he : e ≤ (((3 * α + α ^ 2) / d + 16 * α ^ 2 / a ^ 2) + α ^ 2 / a) / t := by
    change b + ((k : ℝ) + (k : ℝ) ^ 2) / y + y * γ ^ 2 ≤ _ at hbase
    dsimp only [e]
    rw [add_div, add_div (((3 * α + α ^ 2) / d + 16 * α ^ 2 / a ^ 2)) (α ^ 2 / a)]
    linarith only [hcount, hscale, hb₀, hs₀, hbase]
  calc
    _ ≤ (Real.exp e) ^ 2 := pow_le_pow_left₀ hAmp_nonneg hAmp 2
    _ = Real.exp (2 * e) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [mul_div_assoc]; linarith only [he])

run_cmd do
  let result := ``gammaConjugationAmplitude_sq_le_at_scale
  let extra := (← Lean.collectAxioms result).filter
    (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
