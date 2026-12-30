import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianContrastSlope

/-! # Limits of the Poisson binary threshold data -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private lemma tendsto_atTop_of_abs_error_le {f : ℝ → ℝ} {l C : ℝ} {k : ℕ}
    (hk : k ≠ 0) (h : ∀ᶠ b in atTop, |f b - l| ≤ C / b ^ k) :
    Tendsto f atTop (𝓝 l) := by
  have hInv : Tendsto (fun b : ℝ => b⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hPow : Tendsto (fun b : ℝ => b⁻¹ ^ k) atTop (𝓝 0) := by
    simpa only [zero_pow hk] using hInv.pow k
  have hUpper : Tendsto (fun b : ℝ => C / b ^ k) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, inv_pow, mul_zero] using
      (show Tendsto (fun _ : ℝ => C) atTop (𝓝 C) from tendsto_const_nhds).mul hPow
  apply tendsto_iff_dist_tendsto_zero.2
  simpa only [Real.dist_eq] using squeeze_zero' (Eventually.of_forall (fun b => abs_nonneg (f b - l))) h hUpper

private lemma tendsto_atTop_of_abs_error_from {f w : ℝ → ℝ} {l R : ℝ}
    (hw : Tendsto w atTop (𝓝 l)) (h : ∀ᶠ b in atTop, |f b - w b| ≤ R / b) :
    Tendsto f atTop (𝓝 l) := by
  have he : Tendsto (fun b => f b - w b) atTop (𝓝 0) :=
    tendsto_atTop_of_abs_error_le (k := 1) (by norm_num)
      (by simpa only [pow_one, sub_zero] using h)
  simpa only [sub_add_cancel, zero_add] using he.add hw

set_option maxHeartbeats 1800000 in
/-- The quantitative width, weight, location and derivative estimates imply
convergence of every selection of threshold data to its Gaussian value. -/
theorem centered_poisson_binary_threshold_data_tendsto
    {aStar Cw D T R : ℝ} {a p t g' : ℝ → ℝ} (haStar : 0 < aStar)
    (ha : ∀ᶠ b in atTop, |a b - aStar| ≤ Cw / b ^ 2)
    (hp : ∀ᶠ b in atTop, |p b - 1 / 2| ≤ D / b)
    (ht : ∀ᶠ b in atTop, |t b| ≤ T / b)
    (hg : ∀ᶠ b in atTop, |g' b - symBinaryGaussContrastWidthSlope (a b) (t b)| ≤ R / b) :
    Tendsto a atTop (𝓝 aStar) ∧ Tendsto p atTop (𝓝 (1 / 2)) ∧
      Tendsto t atTop (𝓝 0) ∧ Tendsto g' atTop (𝓝 (deriv symBinaryGaussContrast aStar)) := by
  have hA : Tendsto a atTop (𝓝 aStar) := tendsto_atTop_of_abs_error_le (k := 2) (by norm_num) ha
  have hP : Tendsto p atTop (𝓝 (1 / 2)) :=
    tendsto_atTop_of_abs_error_le (k := 1) (by norm_num) (by simpa only [pow_one] using hp)
  have hT : Tendsto t atTop (𝓝 0) := tendsto_atTop_of_abs_error_le (k := 1) (by norm_num)
    (by simpa only [pow_one, sub_zero] using ht)
  let W := fun x : ℝ × ℝ => symBinaryGaussContrastWidthSlope x.1 x.2
  let path := fun b => (a b, t b)
  have hContinuous : ContinuousAt W (aStar, (0 : ℝ)) :=
    symBinaryGaussContrastWidthSlope_continuousAt haStar
  have hPath : Tendsto path atTop (𝓝 (aStar, 0)) := hA.prodMk_nhds hT
  have hW : Tendsto (W ∘ path) atTop (𝓝 (W (aStar, 0))) := hContinuous.tendsto.comp hPath
  have hW₀ : W (aStar, 0) = deriv symBinaryGaussContrast aStar :=
    (symBinaryGaussContrast_deriv_eq_width_parts aStar).symm
  rw [hW₀] at hW
  exact ⟨hA, hP, hT, tendsto_atTop_of_abs_error_from hW hg⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_threshold_data_tendsto
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
