import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalBandModulus

/-! Rational uniform value bounds for inverse polynomial bands. -/
open MeasureTheory Real Set Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- A coefficient-computable rational upper bound for every value of the
actual rational inverse candidate. -/
theorem computableSpectrumInverse_uniform_rational_bound {l u : ℚ}
    (hl : 0 ≤ l) (hlu : l ≤ u) (q : ℚ[X]) (r : ℝ) :
    |computableSpectrumInverse l u q r| ≤
      (((u-l)*polynomialCoefficientMajorant (computableSpectrumPolynomial l u q) u : ℚ) : ℝ) := by
  let p := computableSpectrumPolynomial l u q
  let M : ℝ := (polynomialCoefficientMajorant p u : ℝ)
  have hl' : 0 ≤ (l : ℝ) := by exact_mod_cast hl
  have hlu' : (l : ℝ) ≤ u := by exact_mod_cast hlu
  have hu' : 0 ≤ (u : ℝ) := hl'.trans hlu'
  have hM : 0 ≤ M := by
    have h := norm_rationalPolynomial_eval_le_majorant p (x := 0) (B := u) (by simpa using hu')
    exact (abs_nonneg _).trans h
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (l : ℝ)) (b := (u : ℝ)) (C := M)
    (f := fun s : ℝ => (p.map (Rat.castHom ℝ)).eval s * cos (s*r))
    (fun s hs => by
      rw [uIoc_of_le hlu'] at hs
      have hmem := Ioc_subset_Icc_self hs
      have hsr : |s| ≤ (u : ℝ) := by rw [abs_of_nonneg (hl'.trans hmem.1)]; exact hmem.2
      have hp := norm_rationalPolynomial_eval_le_majorant p (B := u) hsr
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans (by simpa using hp))
  have hI : |∫ s in (l : ℝ)..(u : ℝ), (p.map (Rat.castHom ℝ)).eval s*cos (s*r)| ≤
      ((u : ℝ)-l)*M := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlu'), mul_comm] using h
  have hC : 0 ≤ ((u : ℝ)-l)*M := mul_nonneg (sub_nonneg.mpr hlu') hM
  have hpi : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hfinal := (div_le_div_of_nonneg_right hI pi_pos.le).trans (div_le_self hC hpi)
  simpa only [p, M, computableSpectrumInverse, abs_div, abs_of_pos pi_pos,
    Rat.cast_mul, Rat.cast_sub] using hfinal

run_cmd do
  for declaration in #[``computableSpectrumInverse_uniform_rational_bound] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
