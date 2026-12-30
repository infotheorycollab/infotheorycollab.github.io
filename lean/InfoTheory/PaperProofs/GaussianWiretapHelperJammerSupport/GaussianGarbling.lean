import Mathlib.Probability.Distributions.Gaussian.CharFun
import Lean.Util.CollectAxioms

/-! An independent copy of a Gaussian helper can supply the extra covariance after garbling. -/

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory NNReal

noncomputable section

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- A fresh helper copy contributes the missing covariance, with an explicit shift for the
original helper's mean. This works for singular Gaussian laws and negative gains. -/
theorem gaussian_self_conv_affine (μ : Measure E) [IsGaussian μ] (b s : ℝ)
    (hs : 1 + s ^ 2 = b ^ 2) :
    μ ∗ (μ.map (fun x => s • x + (b - 1 - s) • (∫ y, y ∂μ))) =
      μ.map (fun x => b • x) := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  congr 1
  let m : E := ∫ y, y ∂μ
  let c : E := (b - 1 - s) • m
  let v : ℝ≥0 := (variance L μ).toNNReal
  have hm : (∫ x, L x ∂μ) = L m :=
    L.integral_comp_id_comm' IsGaussian.integrable_id
  have hL : μ.map L = gaussianReal (L m) v := by
    rw [IsGaussian.map_eq_gaussianReal L, hm]
  have hscale : (μ.map (fun x => b • x)).map L =
      (μ.map L).map (b * ·) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    simp [Function.comp_apply, smul_eq_mul]
  have haffine : (μ.map (fun x => s • x + c)).map L =
      ((μ.map L).map (s * ·)).map (· + L c) := by
    repeat rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    simp [Function.comp_apply, smul_eq_mul]
  change (μ ∗ μ.map (fun x => s • x + c)).map L = _
  rw [Measure.map_conv_continuousLinearMap, haffine, hscale, hL,
    gaussianReal_map_const_mul, gaussianReal_map_add_const,
    gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal]
  congr 1
  · simp [c, smul_eq_mul] <;> ring
  · apply NNReal.eq
    change (v : ℝ) + s ^ 2 * (v : ℝ) = b ^ 2 * (v : ℝ)
    simpa only [add_mul, one_mul] using congrArg (fun x : ℝ => x * (v : ℝ)) hs

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_self_conv_affine).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do
    throwError "gaussian_self_conv_affine depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer.Operational
