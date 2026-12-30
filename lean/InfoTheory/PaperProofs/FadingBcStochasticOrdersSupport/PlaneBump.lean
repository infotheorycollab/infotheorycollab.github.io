import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCircularEndpoint

/-! Unnormalized planar Gaussian densities for the finite-table evaluator.
The same identity at inverse variances 1, 1/2 and j gives the mixture,
its square-root envelope and its polynomial moments. -/

open MeasureTheory ProbabilityTheory
open InfoTheory.PaperProofs.MimoIcConstantDof
open scoped NNReal ENNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

noncomputable def fadingPlaneBump (t : ℝ) (b y : Fin 2 → ℝ) : ℝ :=
  Real.exp (-t * ((y 0 - b 0)^2 + (y 1 - b 1)^2))

theorem fadingPlaneBump_pdf (b : Fin 2 → ℝ) {v : ℝ≥0} (hv : 0 < v) (y : Fin 2 → ℝ) :
    vectorGaussianPDF b v y = (2*Real.pi*(v:ℝ))⁻¹ * fadingPlaneBump (2*(v:ℝ))⁻¹ b y := by
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  rw [vectorGaussianPDF,Fin.prod_univ_two,gaussianPDFReal_def,gaussianPDFReal_def,
    mul_mul_mul_comm,← Real.exp_add,← mul_inv,Real.mul_self_sqrt (by positivity),fadingPlaneBump]
  congr 2
  ring

theorem fadingPlaneBump_integral {t : ℝ} (ht : 0 < t) (b : Fin 2 → ℝ) :
    Integrable (fadingPlaneBump t b) ∧
      (∫ y, fadingPlaneBump t b y) = Real.pi/t := by
  let v : ℝ≥0 := ⟨(2*t)⁻¹,by positivity⟩
  have hv : 0 < v := NNReal.coe_pos.mp (by change 0 < (2*t)⁻¹;positivity)
  have hi : Integrable (vectorGaussianPDF b v) volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod fun i => integrable_gaussianPDFReal (b i) v
  have he : (∫ y, vectorGaussianPDF b v y) = 1 := by
    rw [volume_pi]
    unfold vectorGaussianPDF
    rw [integral_fintype_prod_eq_prod]
    simp [integral_gaussianPDFReal_eq_one _ hv.ne']
  have hb : fadingPlaneBump t b = fun y => Real.pi/t * vectorGaussianPDF b v y := by
    funext y
    rw [fadingPlaneBump_pdf b hv,show (2*(v:ℝ))⁻¹ = t by
      change (2*(2*t)⁻¹)⁻¹ = t
      field_simp,← mul_assoc,show 2*Real.pi*(v:ℝ) = Real.pi/t by
      change 2*Real.pi*(2*t)⁻¹ = _
      ring]
    rw [mul_inv_cancel₀ (by positivity),one_mul]
  rw [hb,integral_const_mul,he,mul_one]
  exact ⟨hi.const_mul _,rfl⟩

open Lean in
run_cmd do
  for decl in [``fadingPlaneBump,``fadingPlaneBump_pdf,``fadingPlaneBump_integral] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
