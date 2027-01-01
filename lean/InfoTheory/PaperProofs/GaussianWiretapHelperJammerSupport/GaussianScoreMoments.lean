import InfoTheory.Known.GaussianAchievability
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Lean.Util.CollectAxioms

/-! Mean and exponential moments of the Gaussian conditional likelihood score. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

open InfoTheory.Known.GaussianAchievability (gLLR continuous_gLLR integral_sq_gaussianReal_zero
  integrable_sq_gaussianReal_zero)

/-- The Gaussian score mean is the logarithmic variance ratio when the output
and its centered residual have the designated Gaussian variances. -/
theorem gaussian_score_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x y : Ω → ℝ)
    {s S : ℝ} (hs : 0 < s) (hS : 0 < S)
    (hResidual : HasLaw (fun a => y a - x a) (gaussianReal 0 s.toNNReal) μ)
    (hOutput : HasLaw y (gaussianReal 0 S.toNNReal) μ) :
    Integrable (fun a => gLLR s S (x a) (y a)) μ ∧
      (∫ a, gLLR s S (x a) (y a) ∂μ) = 1 / 2 * Real.log (S / s) := by
  have hIntResidual : Integrable (fun a => (y a - x a) ^ 2) μ :=
    hResidual.integrable_fun_comp (integrable_sq_gaussianReal_zero _)
  have hIntOutput : Integrable (fun a => y a ^ 2) μ :=
    hOutput.integrable_fun_comp (integrable_sq_gaussianReal_zero _)
  have hConst : Integrable (fun _ : Ω => 1 / 2 * Real.log (S / s)) μ := integrable_const _
  have hA := hIntResidual.div_const (2 * s)
  have hB := hIntOutput.div_const (2 * S)
  have hSq : Measurable (fun z : ℝ => z ^ 2) := by fun_prop
  have hAmean : (∫ a, (y a - x a) ^ 2 ∂μ) = s := by
    rw [show (∫ a, (y a - x a) ^ 2 ∂μ) = ∫ z, z ^ 2 ∂gaussianReal 0 s.toNNReal from
      hResidual.integral_comp hSq.aestronglyMeasurable, integral_sq_gaussianReal_zero, Real.coe_toNNReal _ hs.le]
  have hBmean : (∫ a, y a ^ 2 ∂μ) = S := by
    rw [show (∫ a, y a ^ 2 ∂μ) = ∫ z, z ^ 2 ∂gaussianReal 0 S.toNNReal from
      hOutput.integral_comp hSq.aestronglyMeasurable, integral_sq_gaussianReal_zero, Real.coe_toNNReal _ hS.le]
  unfold gLLR
  refine ⟨(hConst.sub hA).add hB, ?_⟩
  have hDiff : Integrable (fun a => 1 / 2 * Real.log (S / s) - (y a - x a)^2 / (2*s)) μ :=
    hConst.sub hA
  rw [integral_add hDiff hB, integral_sub hConst hA, integral_const, integral_div, integral_div,
    hAmean, hBmean, probReal_univ, one_smul]
  field_simp [hs.ne', hS.ne']
  ring

private theorem gaussian_square_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u : Ω → ℝ} {v : ℝ≥0} (h : HasLaw u (gaussianReal 0 v) μ) :
    ∃ c > 0, Integrable (fun a => Real.exp (c * u a ^ 2)) μ := by
  obtain ⟨c, hc, hcInt⟩ := IsGaussian.exists_integrable_exp_sq (E := ℝ) (gaussianReal 0 v)
  have hInt : Integrable (fun r : ℝ => Real.exp (c * r ^ 2)) (gaussianReal 0 v) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hcInt
  exact ⟨c, hc, h.integrable_fun_comp hInt⟩

/-- The Gaussian output controls a positive exponential moment because the
residual-square term has a minus sign. -/
theorem gaussian_score_positive_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x y : Ω → ℝ) (hx : Measurable x) (hy : Measurable y)
    {s S : ℝ} (hs : 0 < s) (hS : 0 < S) (hOutput : HasLaw y (gaussianReal 0 S.toNNReal) μ) :
    ∃ t > 0, Integrable (fun a => Real.exp (t * gLLR s S (x a) (y a))) μ := by
  obtain ⟨c, hc, hInt⟩ := gaussian_square_moment hOutput
  let t := 2 * S * c
  have ht : 0 < t := mul_pos (mul_pos (by norm_num) hS) hc
  let k := 1 / 2 * Real.log (S / s)
  let F := fun a => Real.exp (t * gLLR s S (x a) (y a))
  let G := fun a => Real.exp (t * k) * Real.exp (c * y a ^ 2)
  have hF : Measurable F :=
    (measurable_const.mul ((continuous_gLLR s S).measurable.comp (hx.prodMk hy))).exp
  have hG : Integrable G μ := hInt.const_mul (Real.exp (t * k))
  have hBound (a : Ω) : ‖F a‖ ≤ G a := by
    change ‖Real.exp (t * gLLR s S (x a) (y a))‖ ≤
      Real.exp (t * k) * Real.exp (c * y a ^ 2)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add, Real.exp_le_exp]
    have hLower : 0 ≤ (y a - x a) ^ 2 / (2 * s) :=
      div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hs.le)
    have hScale : t * (y a ^ 2 / (2 * S)) = c * y a ^ 2 := by
      dsimp [t]
      field_simp [hS.ne'] <;> ring
    calc
      _ = t * k + t * (y a ^ 2 / (2 * S)) - t * ((y a - x a) ^ 2 / (2 * s)) := by
        unfold gLLR k
        ring
      _ ≤ _ := by rw [hScale]; exact sub_le_self _ (mul_nonneg ht.le hLower)
  exact ⟨t, ht, hG.mono' hF.aestronglyMeasurable (Eventually.of_forall hBound)⟩

/-- The Gaussian residual controls a negative exponential moment because the
output-square term decreases the exponent at negative orders. -/
theorem gaussian_score_negative_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x y : Ω → ℝ) (hx : Measurable x) (hy : Measurable y)
    {s S : ℝ} (hs : 0 < s) (hS : 0 < S)
    (hResidual : HasLaw (fun a => y a - x a) (gaussianReal 0 s.toNNReal) μ) :
    ∃ t < 0, Integrable (fun a => Real.exp (t * gLLR s S (x a) (y a))) μ := by
  obtain ⟨c, hc, hInt⟩ := gaussian_square_moment hResidual
  let t := -(2 * s * c)
  have ht : t < 0 := neg_neg_of_pos (mul_pos (mul_pos (by norm_num) hs) hc)
  let k := 1 / 2 * Real.log (S / s)
  let F := fun a => Real.exp (t * gLLR s S (x a) (y a))
  let G := fun a => Real.exp (t * k) * Real.exp (c * (y a - x a) ^ 2)
  have hF : Measurable F :=
    (measurable_const.mul ((continuous_gLLR s S).measurable.comp (hx.prodMk hy))).exp
  have hG : Integrable G μ := hInt.const_mul (Real.exp (t * k))
  have hBound (a : Ω) : ‖F a‖ ≤ G a := by
    change ‖Real.exp (t * gLLR s S (x a) (y a))‖ ≤
      Real.exp (t * k) * Real.exp (c * (y a - x a) ^ 2)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add, Real.exp_le_exp]
    have hUpper : 0 ≤ y a ^ 2 / (2 * S) := div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hS.le)
    have hScale : -(t * ((y a - x a) ^ 2 / (2 * s))) = c * (y a - x a) ^ 2 := by
      dsimp [t]
      field_simp [hs.ne'] <;> ring
    calc
      _ = t * k + -(t * ((y a - x a) ^ 2 / (2 * s))) + t * (y a ^ 2 / (2 * S)) := by
        unfold gLLR k
        ring
      _ ≤ _ := by rw [hScale]; exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg ht.le hUpper)
  exact ⟨t, ht, hG.mono' hF.aestronglyMeasurable (Eventually.of_forall hBound)⟩

open Lean in
run_cmd do
  for decl in [``gaussian_score_mean, ``gaussian_score_positive_moment, ``gaussian_score_negative_moment] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
