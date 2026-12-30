import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.MixtureTest
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open InnerProductSpace Shift Empirical
open scoped RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {x : Ω → E} {R : ℝ}

theorem constant_density (a y : E) :
    mixDensity μ (fun _ => a) y = likelihood a y := by simp [mixDensity]

theorem constant_divergence (a : E) :
    divergence μ (fun _ => a) = ‖a‖^2/2 := by
  simp_rw [divergence,constant_density]
  exact (phi_row a).2

theorem linear_logTest (a y : E) :
    logTest μ (fun _ => a) y = ⟪a,y⟫ - ‖a‖^2/2 := by
  have hi : Integrable (fun z => ⟪a,z⟫) (stdGaussian E) :=
    (toDual ℝ E a).integrable_comp IsGaussian.integrable_id
  have hz : ∫ z, ⟪a,z⟫ ∂stdGaussian E = 0 :=
    integral_strongDual_stdGaussian (toDual ℝ E a)
  unfold logTest
  simp_rw [constant_density,likelihood,log_exp,inner_add_right]
  rw [integral_sub (show Integrable (fun z => ⟪a,y⟫ + ⟪a,z⟫) (stdGaussian E) from (integrable_const _).add hi) (integrable_const _),
    integral_add (integrable_const _) hi,hz]
  simp

theorem tangent {v : Ω → E} (hx : Measurable x) (hr : ∀ a, ‖x a‖ ≤ R) (hv : Measurable v)
    (hv' : ∀ a, ‖v a‖ ≤ R) :
    divergence μ x - divergence μ v ≤
    (∫ a, logTest μ x (x a) ∂μ) - (∫ a, logTest μ x (v a) ∂μ) := by
  rw [test_exchange hx hr hx hr,test_exchange hx hr hv hv',divergence,divergence,
    ← integral_sub (divergence_integrable hx hr) (divergence_integrable hv hv'),
    ← integral_sub (test_mixed hx hr hx hr) (test_mixed hx hr hv hv')]
  apply integral_mono ((divergence_integrable hx hr).sub (divergence_integrable hv hv'))
    ((test_mixed hx hr hx hr).sub (test_mixed hx hr hv hv'))
  intro y
  simp only [Pi.sub_apply]
  linarith [(phi_error (density_positive (μ := μ) hv y) (density_positive (μ := μ) hx y)).1]

theorem linear_test (hx : Measurable x) (hr : ∀ a, ‖x a‖ ≤ R) (a : E) :
    (∫ t, ⟪a,x t⟫ ∂μ) - ‖a‖^2/2 ≤ divergence μ x := by
  have h := tangent (μ := μ) (x := fun _ => a) (R := max ‖a‖ R)
    measurable_const (fun _ => le_max_left _ _) hx (fun t => (hr t).trans (le_max_right _ _))
  have hi : Integrable (fun t => ⟪a,x t⟫) μ := by
    apply (integrable_const (‖a‖*R)).mono' (by fun_prop)
    filter_upwards with t
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hr t) (norm_nonneg _))
  simp_rw [linear_logTest,constant_divergence,real_inner_self_eq_norm_sq] at h
  rw [integral_sub hi (integrable_const _)] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  linarith

theorem scaled_test (hx : Measurable x) (hr : ∀ a, ‖x a‖ ≤ R) (a : E) (t : ℝ) :
    t*(∫ z, ⟪a,x z⟫ ∂μ) - t^2*‖a‖^2/2 ≤ divergence μ x := by
  simpa only [real_inner_smul_left,integral_const_mul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    using linear_test (μ := μ) hx hr (t • a)

run_cmd do
  for result in #[``constant_density, ``constant_divergence, ``linear_logTest, ``tangent, ``linear_test, ``scaled_test] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
