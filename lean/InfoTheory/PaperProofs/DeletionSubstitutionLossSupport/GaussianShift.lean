import Mathlib.Probability.Distributions.Gaussian.Multivariate

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Shift
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped RealInnerProductSpace NNReal ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Likelihood of a translation of standard Gaussian noise, relative to no signal. -/
noncomputable def likelihood (a y : E) := exp (⟪a,y⟫ - ‖a‖^2/2)

lemma lik_pos (a y : E) : 0 < likelihood a y := exp_pos _

theorem standard_mgf (a : E) (t : ℝ) :
    mgf (fun y => ⟪a,y⟫) (stdGaussian E) t = exp (‖a‖^2*t^2/2) := by
  let L := toDual ℝ E a
  change mgf L (stdGaussian E) t = _
  rw [← mgf_id_map L.continuous.aemeasurable, IsGaussian.map_eq_gaussianReal,
    integral_strongDual_stdGaussian,variance_dual_stdGaussian,mgf_id_gaussianReal]
  simp [L,Real.coe_toNNReal _ (sq_nonneg _)]

theorem standard_exp (a : E) :
    ∫ y, exp ⟪a,y⟫ ∂stdGaussian E = exp (‖a‖^2/2) := by
  simpa [mgf] using standard_mgf a 1

theorem likelihood_total (a : E) : ∫ y, likelihood a y ∂stdGaussian E = 1 := by
  simp_rw [likelihood,exp_sub,integral_div,standard_exp,div_self (exp_pos _).ne']

theorem likelihood_integrable (a : E) : Integrable (likelihood a) (stdGaussian E) :=
  by
    by_contra h
    exact one_ne_zero ((likelihood_total a).symm.trans (integral_undef h))

theorem likelihood_prod (a b y : E) :
    likelihood a y * likelihood b y = exp ⟪a,b⟫ * likelihood (a+b) y := by
  simp only [likelihood,← exp_add, inner_add_left, norm_add_sq_real]
  congr 1
  ring

theorem likelihood_second (a b : E) :
    ∫ y, likelihood a y * likelihood b y ∂stdGaussian E = exp ⟪a,b⟫ := by
  simp_rw [likelihood_prod,integral_const_mul,likelihood_total,mul_one]

theorem likelihood_prod_integrable (a b : E) :
    Integrable (fun y => likelihood a y * likelihood b y) (stdGaussian E) :=
  by
    by_contra h
    exact (exp_pos _).ne' ((likelihood_second a b).symm.trans (integral_undef h))

run_cmd do
  for result in #[``lik_pos, ``standard_mgf, ``standard_exp, ``likelihood_total, ``likelihood_integrable, ``likelihood_prod, ``likelihood_second, ``likelihood_prod_integrable] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Shift
