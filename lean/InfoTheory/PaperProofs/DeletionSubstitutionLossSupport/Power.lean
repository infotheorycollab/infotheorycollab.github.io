import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.EmpiricalEntropy

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Empirical
open MeasureTheory ProbabilityTheory Real Filter Topology InfoTheory Observation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
open InnerProductSpace Shift
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem likelihood_mem (x : Ω → E) (hx : Measurable x) (y : E) :
    MemLp (fun a => likelihood (x a) y) 2 μ := by
  apply MemLp.of_bound (by unfold likelihood; fun_prop) (exp (‖y‖^2/2))
  filter_upwards with a
  rw [Real.norm_eq_abs,abs_of_pos (lik_pos _ _),likelihood,exp_le_exp]
  have h := sq_nonneg ‖x a-y‖
  rw [norm_sub_sq_real] at h
  linarith

theorem phi_row (a : E) :
    Integrable (fun y => phi (likelihood a y)) (stdGaussian E) ∧
    ∫ y, phi (likelihood a y) ∂stdGaussian E = ‖a‖^2/2 := by
  have hi : Integrable (fun y => term (likelihood a y)) (stdGaussian E) :=
    term_integrable (gaussian (fun _ : Unit => a)) _ (lik_pos a)
      ((gaussian (fun _ : Unit => a)).meas ()) (likelihood_prod_integrable a a)
  have h1 : Integrable (fun y => likelihood a y - 1) (stdGaussian E) :=
    (likelihood_integrable a).sub (integrable_const _)
  refine ⟨hi.sub ((likelihood_integrable a).sub (integrable_const _)),?_⟩
  unfold phi
  rw [integral_sub hi h1,
    integral_sub (likelihood_integrable a) (integrable_const _),
    gaussian_term,likelihood_total,integral_const,probReal_univ,one_smul,sub_self,sub_zero]

noncomputable def powerDensity (μ : Measure Ω) (x : Ω → E) (y : E) :=
  ∫ a, phi (likelihood (x a) y) ∂μ

theorem power_density {x : Ω → E} (hx : Measurable x)
    (h2 : Integrable (fun a => ‖x a‖^2) μ) :
    Integrable (powerDensity μ x) (stdGaussian E) ∧
      ∫ y, powerDensity μ x y ∂stdGaussian E = ∫ a, ‖x a‖^2/2 ∂μ := by
  let f := fun z : Ω × E => phi (likelihood (x z.1) z.2)
  have hm : Measurable f := by
    have hl : Measurable (fun z : Ω × E => likelihood (x z.1) z.2) := by
      unfold likelihood; fun_prop
    exact (hl.mul hl.log).sub (hl.sub measurable_const)
  have hi : Integrable f (μ.prod (stdGaussian E)) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall (fun a => (phi_row (x a)).1), ?_⟩
    apply (h2.div_const 2).congr
    filter_upwards with a
    simp only [f,Real.norm_eq_abs,abs_of_nonneg (phi_bracket (lik_pos _ _)).1,(phi_row _).2]
  refine ⟨hi.integral_prod_right,?_⟩
  unfold powerDensity
  have ht := integral_integral_swap (f := fun a y => phi (likelihood (x a) y)) hi
  simp only [(phi_row _).2] at ht
  exact ht.symm

run_cmd do
  for result in #[``likelihood_mem, ``phi_row, ``power_density] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Empirical
