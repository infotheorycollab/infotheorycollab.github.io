import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianCovering

/-! A Gaussian likelihood tilt gives the physical conditional row. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {a b ρ c : ℝ}

private theorem gaussian_likelihood_integrable (hb : 0 < b) (hc : 0 < c) (x : ℝ) :
    Integrable (fun y => exp (gaussianIota a b ρ c (y,x))) (normalSD b) := by
  have h : (∫ y, exp (gaussianIota a b ρ c (y,x)) ∂normalSD b) = 1 := by
    unfold normalSD
    rw [integral_gaussianReal_eq_integral_smul (by positivity : (b^2).toNNReal ≠ 0)]
    simp_rw [smul_eq_mul, gaussianIota_pdf hb hc]
    exact integral_gaussianPDFReal_eq_one _ (by positivity)
  by_contra hn
  simpa [integral_undef hn] using h

/-- The conditional Gaussian measure is the output reference measure
tilted by the scalar likelihood ratio. -/
theorem gaussian_scalar_likelihood (hb : 0 < b) (hc : 0 < c) (x : ℝ) :
    (normalSD b).withDensity (fun y => ENNReal.ofReal (exp (gaussianIota a b ρ c (y,x)))) =
      gaussianReal (b*(ρ*(x/a))) ((b*c)^2).toNNReal := by
  unfold normalSD
  rw [gaussianReal_of_var_ne_zero (0 : ℝ) (by positivity : (b^2).toNNReal ≠ 0),
    gaussianReal_of_var_ne_zero _ (by positivity : ((b*c)^2).toNNReal ≠ 0),
    ← withDensity_mul _ (measurable_gaussianPDF 0 _) (by unfold gaussianIota; fun_prop)]
  apply withDensity_congr_ae
  refine ae_of_all _ fun y => ?_
  simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gaussianIota_pdf hb hc]

/-- The product of the physical conditional Gaussian rows is the tilted
output block law for the actual transmitted word. -/
theorem gaussian_block_likelihood (hb : 0 < b) (hc : 0 < c) {n : ℕ} (x : Fin n → ℝ) :
    (books (normalSD b) n).withDensity
      (fun y => ENNReal.ofReal (exp (blockLog (gaussianIota a b ρ c) (y,x)))) =
    Measure.pi (fun i => gaussianReal (b*(ρ*(x i/a))) ((b*c)^2).toNNReal) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  let f := fun i (y : ℝ) => exp (gaussianIota a b ρ c (y,x i))
  have hf (i : Fin n) : Integrable (f i) ((normalSD b).restrict (s i)) :=
    (gaussian_likelihood_integrable hb hc (x i)).restrict
  have hn (i : Fin n) (y : ℝ) : 0 ≤ f i y := (exp_pos _).le
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), books, Measure.restrict_pi_pi]
  simp only [blockLog, Real.exp_sum]
  change (∫⁻ y, ENNReal.ofReal (∏ i, f i (y i))
    ∂Measure.pi (fun i => (normalSD b).restrict (s i))) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hf)
    (ae_of_all _ fun y => Finset.prod_nonneg fun i _ => hn i (y i)),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => integral_nonneg (hn i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [← gaussian_scalar_likelihood hb hc (x i), withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hf i) (ae_of_all _ (hn i))

open Lean in
run_cmd do
  for result in #[``gaussian_scalar_likelihood, ``gaussian_block_likelihood] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
