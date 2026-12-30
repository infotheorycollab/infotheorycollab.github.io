import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ProfileMixture
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Tilt
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open InnerProductSpace Shift Empirical
open scoped RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {x : Ω → E} {R : ℝ}

theorem log_lip (hx : Measurable x) (hr : ∀ a, ‖x a‖ ≤ R) (y z : E) :
    log (mixDensity μ x y) - log (mixDensity μ x z) ≤ R*‖y-z‖ := by
  rw [sub_le_iff_le_add,← exp_le_exp,exp_log (density_positive hx y),exp_add,
    exp_log (density_positive hx z)]
  unfold mixDensity
  rw [← integral_const_mul]
  apply integral_mono ((likelihood_mem x hx y).integrable (by norm_num))
    (((likelihood_mem x hx z).integrable (by norm_num)).const_mul _)
  intro a
  dsimp only [likelihood]
  rw [← exp_add,exp_le_exp]
  have h := (real_inner_le_norm (x a) (y-z)).trans
    (mul_le_mul_of_nonneg_right (hr a) (norm_nonneg _))
  rw [inner_sub_right] at h
  linarith

theorem log_bound (hx : Measurable x) (hr : ∀ a, ‖x a‖ ≤ R) (y : E) :
    |log (mixDensity μ x y)| ≤ R*‖y‖+R^2/2 := by
  have h0 : exp (-(R^2/2)) ≤ mixDensity μ x 0 := by
    have hi := (likelihood_mem (μ := μ) x hx 0).integrable (by norm_num)
    refine le_trans ?_ (integral_mono (integrable_const (exp (-(R^2/2)))) hi ?_)
    · simp
    intro a
    simp only [likelihood,exp_le_exp,inner_zero_right,zero_sub,neg_le_neg_iff]
    gcongr
    exact hr a
  have hh := log_le_log (exp_pos _) h0
  rw [log_exp] at hh
  have hl := log_lip (μ := μ) hx hr 0 y
  rw [zero_sub,norm_neg] at hl
  have hu := log_le_log (density_positive (μ := μ) hx y) (density_bound (μ := μ) hx hr y)
  rw [log_exp] at hu
  exact abs_le.mpr ⟨by linarith,by nlinarith⟩

variable {v : Ω → E}

theorem test_integrable (hx : Measurable x) (hr : ∀ a, ‖x a‖ ≤ R) (hv : Measurable v)
    (hv' : ∀ a, ‖v a‖ ≤ R) :
    Integrable (fun p : Ω × E => likelihood (v p.1) p.2 * log (mixDensity μ x p.2))
      (μ.prod (stdGaussian E)) := by
  have hi := ((gaussian_linear (E := E) (2*R)).const_mul (exp (R^2/2)))
  apply (hi.comp_snd μ).mono'
  · apply Measurable.aestronglyMeasurable
    have hm := (density_measurable (μ := μ) hx).log
    have hl : Measurable (fun p : Ω × E => likelihood (v p.1) p.2) := by unfold likelihood; fun_prop
    exact hl.mul (hm.comp measurable_snd)
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (lik_pos _ _)]
  have h := (log_bound (μ := μ) hx hr p.2).trans (show R*‖p.2‖+R^2/2 ≤ exp (R*‖p.2‖+R^2/2) by linarith [Real.add_one_le_exp (R*‖p.2‖+R^2/2)])
  refine le_trans (mul_le_mul_of_nonneg_left h (lik_pos _ _).le) ?_
  change likelihood (v p.1) p.2 * _ ≤ exp (R^2/2) * exp (2*R*‖p.2‖)
  rw [likelihood,← exp_add,← exp_add,exp_le_exp]
  nlinarith [sq_nonneg ‖v p.1‖,(real_inner_le_norm (v p.1) p.2).trans
    (mul_le_mul_of_nonneg_right (hv' p.1) (norm_nonneg _))]

run_cmd do
  for result in #[``log_lip, ``log_bound, ``test_integrable] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
