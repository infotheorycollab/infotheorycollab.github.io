import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.DensityLip
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open InnerProductSpace Shift Empirical
open scoped RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {x : Ω → E} {R : ℝ}
variable {v : Ω → E}

noncomputable def logTest (μ : Measure Ω) (x : Ω → E) (a : E) :=
  ∫ y, log (mixDensity μ x (a+y)) ∂stdGaussian E

theorem test_shift (hx : Measurable x) (a : E) :
    logTest μ x a = ∫ y, likelihood a y * log (mixDensity μ x y) ∂stdGaussian E := by
  rw [← shifted_integral a (fun y => log (mixDensity μ x y)),shifted_eq,integral_map
    (by fun_prop) (density_measurable hx).log.aestronglyMeasurable]
  rfl

theorem test_composed (hx : Measurable x) (hr : ∀ a, ‖x a‖ ≤ R) (hv : Measurable v)
    (hv' : ∀ a, ‖v a‖ ≤ R) : Integrable (fun a => logTest μ x (v a)) μ := by
  simp_rw [test_shift hx]
  exact (test_integrable hx hr hv hv').integral_prod_left

theorem test_mixed (hx : Measurable x) (hr : ∀ a, ‖x a‖ ≤ R) (hv : Measurable v)
    (hv' : ∀ a, ‖v a‖ ≤ R) :
    Integrable (fun y => mixDensity μ v y * log (mixDensity μ x y)) (stdGaussian E) := by
  have hi := (test_integrable (μ := μ) hx hr hv hv').integral_prod_right
  simp only [integral_mul_const] at hi
  exact hi

theorem test_exchange (hx : Measurable x) (hr : ∀ a, ‖x a‖ ≤ R) (hv : Measurable v)
    (hv' : ∀ a, ‖v a‖ ≤ R) :
    (∫ a, logTest μ x (v a) ∂μ) =
    ∫ y, mixDensity μ v y * log (mixDensity μ x y) ∂stdGaussian E := by
  simp_rw [test_shift hx]
  rw [integral_integral_swap (f := fun a y => likelihood (v a) y * log (mixDensity μ x y))
    (test_integrable hx hr hv hv')]
  simp only [integral_mul_const,mixDensity]

theorem test_lip (hx : Measurable x) (hr : ∀ a, ‖x a‖ ≤ R) (a b : E) :
    logTest μ x a - logTest μ x b ≤ R*‖a-b‖ := by
  haveI : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure μ
  have hi (c : E) : Integrable (fun y => log (mixDensity μ x (c+y))) (stdGaussian E) := by
    have hm := (density_measurable (μ := μ) hx).log
    have hu := (((gaussian_linear (E := E) R).const_mul (exp (R*‖c‖)))).add
      (integrable_const (R^2/2))
    apply hu.mono' (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable
    filter_upwards with y
    simp only [Function.comp_apply,Pi.add_apply,id_eq]
    rw [Real.norm_eq_abs,← exp_add]
    refine (log_bound hx hr _).trans (add_le_add ?_ le_rfl)
    have hR : 0 ≤ R := (norm_nonneg _).trans (hr (Classical.arbitrary Ω))
    linarith [Real.add_one_le_exp (R*‖c‖+R*‖y‖),mul_le_mul_of_nonneg_left (norm_add_le c y) hR]
  unfold logTest
  rw [← integral_sub (hi a) (hi b)]
  refine le_trans (integral_mono ((hi a).sub (hi b)) (integrable_const (R*‖a-b‖)) ?_) (by simp)
  intro y
  simpa using log_lip (μ := μ) hx hr (a+y) (b+y)

theorem divergence_diff (hx : Measurable x) (hr : ∀ a, ‖x a‖ ≤ R) (hv : Measurable v)
    (hv' : ∀ a, ‖v a‖ ≤ R) :
    divergence μ x - divergence μ v ≤ R*(∫ a, ‖x a-v a‖ ∂μ) := by
  refine le_trans (b := (∫ a, logTest μ x (x a) ∂μ) - (∫ a, logTest μ x (v a) ∂μ)) ?_ ?_
  · rw [test_exchange hx hr hx hr,test_exchange hx hr hv hv',divergence,divergence,
      ← integral_sub (divergence_integrable hx hr) (divergence_integrable hv hv'),
      ← integral_sub (test_mixed hx hr hx hr) (test_mixed hx hr hv hv')]
    apply integral_mono ((divergence_integrable hx hr).sub (divergence_integrable hv hv'))
      ((test_mixed hx hr hx hr).sub (test_mixed hx hr hv hv'))
    intro y
    simp only [Pi.sub_apply]
    linarith [(phi_error (density_positive (μ := μ) hv y) (density_positive (μ := μ) hx y)).1]
  have h : Integrable (fun a => ‖x a-v a‖) μ := by
    apply (integrable_const (2*R)).mono' (by fun_prop)
    filter_upwards with a
    simp only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    linarith [norm_sub_le (x a) (v a),hr a,hv' a]
  rw [← integral_const_mul,← integral_sub (test_composed hx hr hx hr) (test_composed hx hr hv hv')]
  exact integral_mono ((test_composed hx hr hx hr).sub (test_composed hx hr hv hv'))
    (h.const_mul R) (fun a => test_lip hx hr (x a) (v a))

theorem divergence_lipschitz (hx : Measurable x) (hr : ∀ a, ‖x a‖ ≤ R) (hv : Measurable v)
    (hv' : ∀ a, ‖v a‖ ≤ R) :
    |divergence μ x - divergence μ v| ≤ R*(∫ a, ‖x a-v a‖ ∂μ) := by
  refine abs_le.mpr ⟨?_,divergence_diff hx hr hv hv'⟩
  have h := divergence_diff (μ := μ) hv hv' hx hr
  simp_rw [norm_sub_rev (v _) (x _)] at h
  linarith

run_cmd do
  for result in #[``test_shift, ``test_composed, ``test_mixed, ``test_exchange, ``test_lip, ``divergence_diff, ``divergence_lipschitz] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
