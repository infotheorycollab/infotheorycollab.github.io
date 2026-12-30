import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessRatios
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.ExpFlatnessInteriorRatios

/-!
# Relative bounds for matched Poisson output weights

These estimates retain the gamma order, scale, and count as independent
parameters. The normalization constant cancels in the weight ratio.
-/

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Relative input-to-output gamma-weight error in logarithmic scale. -/
theorem gammaOutputWeight_exp_bounds {C γ : ℝ} (hC : 0 < C) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {k y : ℕ} (hky : 2 * k ≤ y) (hy : 0 < y) :
    let err := (2 * (k : ℝ)) / (2 * ((y - k : ℕ) : ℝ) + 1)
      + ((k : ℝ) + (k : ℝ) ^ 2) / (y : ℝ) + (y : ℝ) * γ ^ 2
    Real.exp (-err) * gammaInputWeight C γ k y ≤ gammaOutputWeight C γ k y ∧
      gammaOutputWeight C γ k y ≤ Real.exp err * gammaInputWeight C γ k y := by
  intro err
  let d := (2 * (k : ℝ)) / (2 * ((y - k : ℕ) : ℝ) + 1)
  let e := ((k : ℝ) + (k : ℝ) ^ 2) / (y : ℝ)
  let g := (y : ℝ) * γ ^ 2
  let w := Real.sqrt (centralBinomWeight (y - k) / centralBinomWeight (y + k))
  let f := ((y + k).factorial : ℝ) / (((y - k).factorial : ℝ) * (y : ℝ) ^ (2 * k))
  let s := (1 - γ / 2) ^ (y - k) / (1 + γ / 2) ^ (y + k) * Real.exp (γ * (y : ℝ))
  have hy₀ : (0 : ℝ) < y := by exact_mod_cast hy
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hW : Real.exp (-d) ≤ w ∧ w ≤ Real.exp d := by
    have hu := (centralBinomWeight_window_ratio hky hy).2
    have hmp := centralBinomWeight_pos (y - k)
    have hpp := centralBinomWeight_pos (y + k)
    have hl : Real.exp (-d) ≤ centralBinomWeight (y - k) / centralBinomWeight (y + k) := by
      rw [Real.exp_neg, ← inv_div]
      exact (inv_le_inv₀ (Real.exp_pos _) (div_pos hpp hmp)).mpr hu
    have hs : Real.exp (-d) ≤ Real.sqrt (Real.exp (-d)) := by
      rw [Real.le_sqrt (Real.exp_pos _).le (Real.exp_pos _).le]
      have hp : Real.exp (-d) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hp (Real.exp_pos (-d)).le]
    refine ⟨hs.trans (Real.sqrt_le_sqrt hl), ?_⟩
    have hw₁ : w ≤ 1 := by
      dsimp [w]
      rw [Real.sqrt_le_one, div_le_one hpp]
      exact centralBinomWeight_mono (by omega)
    exact hw₁.trans (Real.one_le_exp hd)
  have hF : Real.exp (-e) ≤ f ∧ f ≤ Real.exp e := by
    obtain ⟨hl, hu⟩ := factorial_output_ratio_bounds hky hy
    refine ⟨(Real.exp_le_exp.mpr ?_).trans hl, hu⟩
    dsimp [e]
    exact neg_le_neg (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) hy₀.le)
  have hS : Real.exp (-g) ≤ s ∧ s ≤ Real.exp g := gammaScale_factor_bounds hγ₀ hγ₁ (by omega)
  have hfactor : gammaOutputWeight C γ k y = (w * f * s) * gammaInputWeight C γ k y := by
    unfold gammaOutputWeight gammaInputWeight
    dsimp only [w, f, s]
    rw [neg_mul, Real.exp_neg]
    have hp : 0 < 1 + γ / 2 := by linarith
    have hfact : ((y - k).factorial : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.factorial_pos (y - k))).ne'
    field_simp [hy₀.ne', hp.ne', Real.exp_ne_zero, hfact]
  have hw : 0 ≤ w := (Real.exp_pos _).le.trans hW.1
  have hf : 0 ≤ f := (Real.exp_pos _).le.trans hF.1
  have hs : 0 ≤ s := (Real.exp_pos _).le.trans hS.1
  have hgam := gammaInputWeight_nonneg (γ_θ := γ) hC.le hy₀.le k
  rw [hfactor]
  refine ⟨mul_le_mul_of_nonneg_right ?_ hgam, mul_le_mul_of_nonneg_right ?_ hgam⟩
  · have h := mul_le_mul (mul_le_mul hW.1 hF.1 (Real.exp_pos _).le hw)
      hS.1 (Real.exp_pos _).le (mul_nonneg hw hf)
    have heq : -d + -e + -g = -err := by
      change -d + -e + -g = -(d + e + g)
      ring
    simpa only [← Real.exp_add, heq] using h
  · have h := mul_le_mul (mul_le_mul hW.2 hF.2 hf (Real.exp_pos _).le)
      hS.2 hs (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    simpa only [← Real.exp_add] using h

/-- On a fixed positive fractional count window at peak size `t³`, the
relative logarithmic output-weight error is bounded by a constant over `t`. -/
theorem gammaOutputWeight_error_le_inv_scale {a d α t γ : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hα : 0 < α) (ht : 1 ≤ t)
    (hγ₀ : 0 ≤ γ) (hγ : γ ≤ 2 * α / (a * t ^ 2))
    {k y : ℕ} (hky : 2 * k ≤ y) (hk : (k : ℝ) ≤ α * t)
    (hy : d * t ^ 3 ≤ (y : ℝ)) (hy₄ : (y : ℝ) ≤ 4 * t ^ 3) :
    (2 * (k : ℝ)) / (2 * ((y - k : ℕ) : ℝ) + 1) +
      ((k : ℝ) + (k : ℝ) ^ 2) / (y : ℝ) + (y : ℝ) * γ ^ 2 ≤
        ((3 * α + α ^ 2) / d + 16 * α ^ 2 / a ^ 2) / t := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hy₀ : (0 : ℝ) < y := (by positivity : 0 < d * t ^ 3).trans_le hy
  have htsq : t ≤ t ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left ht ht₀.le]
  have hden : (y : ℝ) ≤ 2 * ((y - k : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega)]
    have hh : 2 * (k : ℝ) ≤ y := by exact_mod_cast hky
    linarith
  have hd₁ : (2 * (k : ℝ)) / (2 * ((y - k : ℕ) : ℝ) + 1) ≤ (2 * α / d) / t := by
    calc
      _ ≤ (2 * (k : ℝ)) / (y : ℝ) := div_le_div_of_nonneg_left (by positivity) hy₀ hden
      _ ≤ (2 * α * t ^ 2) / (d * t ^ 3) := by
        apply div_le_div₀ (by positivity) ?_ (by positivity) hy
        nlinarith only [hk, mul_le_mul_of_nonneg_left htsq hα.le]
      _ = _ := by field_simp [hd.ne', ht₀.ne']
  have hd₂ : ((k : ℝ) + (k : ℝ) ^ 2) / (y : ℝ) ≤ ((α + α ^ 2) / d) / t := by
    calc
      _ ≤ ((α + α ^ 2) * t ^ 2) / (d * t ^ 3) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) hy
        nlinarith only [hk, pow_le_pow_left₀ (Nat.cast_nonneg k) hk 2,
          mul_le_mul_of_nonneg_left htsq hα.le]
      _ = _ := by field_simp [hd.ne', ht₀.ne']
  have hd₃ : (y : ℝ) * γ ^ 2 ≤ (16 * α ^ 2 / a ^ 2) / t := by
    calc
      _ ≤ (4 * t ^ 3) * (2 * α / (a * t ^ 2)) ^ 2 :=
        mul_le_mul hy₄ (pow_le_pow_left₀ hγ₀ hγ 2) (sq_nonneg γ) (by positivity)
      _ = _ := by field_simp [ha.ne', ht₀.ne']; norm_num
  calc
    _ ≤ (2 * α / d) / t + ((α + α ^ 2) / d) / t + (16 * α ^ 2 / a ^ 2) / t :=
      add_le_add (add_le_add hd₁ hd₂) hd₃
    _ = _ := by ring

run_cmd do
  for result in #[``gammaOutputWeight_exp_bounds, ``gammaOutputWeight_error_le_inv_scale] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
