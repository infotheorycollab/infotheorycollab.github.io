import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.AffinityScalar
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ProfileMixture
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open InnerProductSpace Shift Empirical
open scoped RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {x : Ω → E} {R : ℝ}

theorem root_exp (u : ℝ) : √(exp u) = exp (u/2) := by
  rw [show exp u = exp (u/2)^2 by rw [sq,← exp_add]; congr 1; ring,sqrt_sq (exp_pos _).le]

theorem root_pair (a b y : E) :
    √(likelihood a y)*√(likelihood b y) =
      exp (-‖a-b‖^2/8) * likelihood ((1/2:ℝ) • (a+b)) y := by
  simp only [likelihood,root_exp,← exp_add,real_inner_smul_left,inner_add_left,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,norm_sub_sq_real,norm_add_sq_real]
  congr 1
  ring

theorem density_total (hx : Measurable x) :
    Integrable (mixDensity μ x) (stdGaussian E) ∧ (∫ y, mixDensity μ x y ∂stdGaussian E) = 1 := by
  have hi : Integrable (fun p : Ω × E => likelihood (x p.1) p.2) (μ.prod (stdGaussian E)) := by
    apply (integrable_prod_iff (by apply Measurable.aestronglyMeasurable; unfold likelihood; fun_prop)).mpr
    refine ⟨Eventually.of_forall fun a => likelihood_integrable (x a),?_⟩
    simp only [Real.norm_eq_abs,abs_of_pos (lik_pos _ _),likelihood_total]
    exact integrable_const _
  refine ⟨hi.integral_prod_right,?_⟩
  unfold mixDensity
  rw [← integral_integral_swap (f := fun a y => likelihood (x a) y) hi]
  simp [likelihood_total]

noncomputable def rootMean (μ : Measure Ω) (x : Ω → E) (y : E) :=
  ∫ a, √(likelihood (x a) y) ∂μ

theorem affinity_exchange (hx : Measurable x) :
    Integrable (fun y => rootMean μ x y ^ 2) (stdGaussian E) ∧
    (∫ y, rootMean μ x y ^ 2 ∂stdGaussian E) =
      ∫ p : Ω × Ω, exp (-‖x p.1-x p.2‖^2/8) ∂μ.prod μ := by
  let f (p : Ω × Ω) (y : E) := √(likelihood (x p.1) y)*√(likelihood (x p.2) y)
  have hm : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f likelihood
    fun_prop
  have hi : Integrable (Function.uncurry f) ((μ.prod μ).prod (stdGaussian E)) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    simp only [Function.uncurry,f,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
    simp only [root_pair]
    refine ⟨Eventually.of_forall fun p => (likelihood_integrable _).const_mul _,?_⟩
    simp_rw [integral_const_mul,likelihood_total,mul_one]
    apply (integrable_const (1:ℝ)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_exp,exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  have hs (y : E) : rootMean μ x y ^ 2 = ∫ p, f p y ∂μ.prod μ := by
    rw [rootMean,sq,← integral_prod_mul]
  simp_rw [hs]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_integral_swap (f := f) hi]
  simp only [f,root_pair,integral_const_mul,likelihood_total,mul_one]

run_cmd do
  for result in #[``root_exp, ``root_pair, ``density_total, ``affinity_exchange] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
