import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.InformationIdentity
import Mathlib.Probability.Distributions.Gaussian.Fernique
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open InnerProductSpace Shift Empirical
open scoped RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {x : Ω → E} {R : ℝ}

noncomputable def mixDensity (μ : Measure Ω) (x : Ω → E) (y : E) :=
  ∫ a, likelihood (x a) y ∂μ

noncomputable def divergence (μ : Measure Ω) (x : Ω → E) :=
  ∫ y, phi (mixDensity μ x y) ∂stdGaussian E

theorem density_measurable (hx : Measurable x) : Measurable (mixDensity μ x) := by
  have hh : StronglyMeasurable (fun y a => likelihood (x a) y).uncurry := by
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry likelihood
    fun_prop
  exact hh.integral_prod_right'.measurable

theorem density_positive (hx : Measurable x) (y : E) : 0 < mixDensity μ x y :=
  positive_mean (fun _ => lik_pos _ _) ((likelihood_mem x hx y).integrable (by norm_num))

theorem density_bound (hx : Measurable x) (hr : ∀ a, ‖x a‖ ≤ R) (y : E) :
    mixDensity μ x y ≤ exp (R*‖y‖) := by
  have h := (likelihood_mem (μ := μ) x hx y).integrable (by norm_num)
  refine le_trans (integral_mono h (integrable_const (exp (R*‖y‖))) ?_) (by simp)
  intro a
  apply exp_le_exp.mpr
  exact (sub_le_self _ (by positivity)).trans
    ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hr a) (norm_nonneg _)))

theorem gaussian_linear (R : ℝ) :
    Integrable (fun y : E => exp (R*‖y‖)) (stdGaussian E) := by
  obtain ⟨c,hc,hi⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  apply (hi.const_mul (exp (R^2/c))).mono' (by fun_prop)
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_exp,← exp_add,exp_le_exp]
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [mul_add,mul_div_cancel₀ _ hc.ne']
  nlinarith [sq_nonneg (R-c*‖y‖),sq_nonneg R,sq_nonneg (c*‖y‖)]

theorem divergence_measurable (hx : Measurable x) :
    Measurable (fun y => phi (mixDensity μ x y)) := by
  have h := density_measurable (μ := μ) hx
  exact (h.mul h.log).sub (h.sub measurable_const)

theorem divergence_bound (hx : Measurable x) (hr : ∀ a, ‖x a‖ ≤ R) (y : E) :
    ‖phi (mixDensity μ x y)‖ ≤ exp ((2*R)*‖y‖)+1 := by
  have hp := density_positive (μ := μ) hx y
  have he := density_bound (μ := μ) hx hr y
  rw [Real.norm_eq_abs,abs_of_nonneg (phi_bracket hp).1,mul_assoc,two_mul,exp_add]
  exact (phi_bracket hp).2.trans (by nlinarith)

theorem divergence_integrable (hx : Measurable x) (hr : ∀ a, ‖x a‖ ≤ R) :
    Integrable (fun y => phi (mixDensity μ x y)) (stdGaussian E) :=
  ((gaussian_linear (2*R)).add (integrable_const 1)).mono'
    (divergence_measurable hx).aestronglyMeasurable (Eventually.of_forall (divergence_bound hx hr))

theorem divergence_nonneg (hx : Measurable x) : 0 ≤ divergence μ x :=
  integral_nonneg fun y => (phi_bracket (density_positive hx y)).1

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] [FirstCountableTopology (ProbabilityMeasure Ω)]

theorem divergence_continuous (hx : Continuous x) (hr : ∀ a, ‖x a‖ ≤ R) :
    Continuous (fun ν : ProbabilityMeasure Ω => divergence (ν : Measure Ω) x) := by
  unfold divergence
  apply continuous_of_dominated (fun ν => (divergence_measurable hx.measurable).aestronglyMeasurable)
    (fun _ => Eventually.of_forall (divergence_bound hx.measurable hr))
    ((gaussian_linear (2*R)).add (integrable_const 1))
  filter_upwards with y
  have hm : Continuous (fun ν : ProbabilityMeasure Ω => mixDensity (ν : Measure Ω) x y) := by
    let g : C(Ω,ℝ) := ⟨fun a => likelihood (x a) y,by unfold likelihood; fun_prop⟩
    exact ProbabilityMeasure.continuous_integral_continuousMap g
  exact (hm.mul (hm.log fun _ => (density_positive hx.measurable y).ne')).sub
    (hm.sub continuous_const)

run_cmd do
  for result in #[``density_measurable, ``density_positive, ``density_bound, ``gaussian_linear, ``divergence_measurable, ``divergence_bound, ``divergence_integrable, ``divergence_nonneg, ``divergence_continuous] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
