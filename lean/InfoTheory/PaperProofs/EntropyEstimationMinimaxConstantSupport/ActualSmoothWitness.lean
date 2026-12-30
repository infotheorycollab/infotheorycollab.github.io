import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.SmoothSignedWitness

/-! Fourier inversion of the actual smooth cosine witness. -/
open MeasureTheory Real Set
open scoped FourierTransform ContDiff
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- A witness with a smooth compact cosine spectrum is the signed measure of
the inverse Fourier transform of that spectrum at Mathlib's frequency scale. -/
theorem actual_smooth_witness_inverse_density (ν : SignedMeasure ℝ)
    (hν : ν.map (fun x => -x) = ν)
    (hsm : ContDiff ℝ ∞ (realSignedCosineTransform ν))
    (hcompact : HasCompactSupport (realSignedCosineTransform ν)) :
    (volume : Measure ℝ).withDensityᵥ
      (fun r : ℝ => (𝓕⁻ (fun x : ℝ =>
        (realSignedCosineTransform ν ((2*π)*x) : ℂ)) r).re) = ν := by
  let f : ℝ → ℝ := fun x => realSignedCosineTransform ν ((2*π)*x)
  have hf : ContDiff ℝ ∞ f := hsm.comp (contDiff_const.mul contDiff_id)
  have hc : HasCompactSupport f := by
    simpa only [f, smul_eq_mul] using hcompact.comp_smul
      (c := (2*π : ℝ)) (by positivity : (2*π : ℝ) ≠ 0)
  have heven (x : ℝ) : f (-x) = f x := by
    unfold f realSignedCosineTransform
    simp only [mul_neg, neg_mul, cos_neg]
  apply even_witness_eq_smooth_inverse_density ν hν f hf hc heven
  intro s
  dsimp only [f]
  congr 1
  field_simp

/-- The concrete outer band condition in the smooth-witness construction
supplies the compact-support hypothesis automatically. -/
theorem actual_banded_witness_inverse_density (ν : SignedMeasure ℝ)
    (hν : ν.map (fun x => -x) = ν)
    (hsm : ContDiff ℝ ∞ (realSignedCosineTransform ν))
    (U : ℝ) (hband : ∀ s : ℝ, U < |s| → realSignedCosineTransform ν s = 0) :
    (volume : Measure ℝ).withDensityᵥ
      (fun r : ℝ => (𝓕⁻ (fun x : ℝ =>
        (realSignedCosineTransform ν ((2*π)*x) : ℂ)) r).re) = ν := by
  have hc : HasCompactSupport (realSignedCosineTransform ν) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -U) (b := U))
    intro x hx
    have hne : realSignedCosineTransform ν x ≠ 0 := hx
    exact abs_le.mp (le_of_not_gt (fun h => hne (hband x h)))
  exact actual_smooth_witness_inverse_density ν hν hsm hc

run_cmd do
  for declaration in #[``actual_smooth_witness_inverse_density, ``actual_banded_witness_inverse_density] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
