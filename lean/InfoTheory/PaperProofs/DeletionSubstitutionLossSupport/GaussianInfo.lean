import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LogMixture

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Shift
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped RealInnerProductSpace NNReal ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {ι : Type} [Fintype ι]
open InfoTheory

/-- Log ratio of the likelihood for the true label to the mixture
likelihood, evaluated at the sampled signal plus standard Gaussian noise. -/
noncomputable def information (p : ProbDist ι) (x : ι → E) :=
  ∑ i, p.pmf i * ∫ y, log (likelihood (x i) (x i+y) / mixture p x (x i+y)) ∂stdGaussian E

theorem likelihood_ratio (a b y : E) :
    likelihood b (a+y) / likelihood a (a+y) = likelihood (b-a) y := by
  simp only [likelihood, ← exp_sub, inner_add_right, inner_sub_left,
    real_inner_self_eq_norm_sq,norm_sub_sq_real]
  congr 1
  ring

theorem information_center (p : ProbDist ι) (x : ι → E) :
    information p (center p x) = information p x := by
  have hr (a y : E) (z : ι → E) :
      likelihood a (a+y) / mixture p z (a+y) =
      (∑ j, p.pmf j * likelihood (z j-a) y)⁻¹ := by
    simp only [mixture,← likelihood_ratio,← mul_div_assoc,← Finset.sum_div,inv_div]
  unfold information
  simp_rw [hr]
  simp only [center, sub_sub_sub_cancel_right]

theorem information_eq (p : ProbDist ι) (x : ι → E) :
    information p x = (∑ i, p.pmf i * (‖x i‖^2/2)) - divergence p x := by
  unfold information
  rw [divergence_eq,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hh : Integrable (fun y => log (mixture p x (x i+y))) (stdGaussian E) := by
    have hm : Measurable (mixture p x) := by unfold mixture likelihood; fun_prop
    exact (integrable_map_measure hm.log.aestronglyMeasurable
      (show AEMeasurable (fun y => x i+y) (stdGaussian E) from by fun_prop)).mp
        (log_mixture_integrable p x _)
  have hi : Integrable (fun y => ⟪x i,y⟫) (stdGaussian E) :=
    (toDual ℝ E (x i)).integrable_comp IsGaussian.integrable_id
  have he (y : E) : log (likelihood (x i) (x i+y) / mixture p x (x i+y)) =
      (⟪x i,y⟫ + ‖x i‖^2/2) - log (mixture p x (x i+y)) := by
    rw [log_div (lik_pos _ _).ne' (mixture_pos _ _ _).ne', likelihood, log_exp,
      inner_add_right, real_inner_self_eq_norm_sq]
    ring
  have hz : ∫ y, ⟪x i,y⟫ ∂stdGaussian E = 0 :=
    integral_strongDual_stdGaussian (toDual ℝ E (x i))
  simp_rw [he]
  have hs : Integrable (fun y => ⟪x i,y⟫ + ‖x i‖^2/2) (stdGaussian E) := hi.add (integrable_const _)
  rw [integral_sub hs hh, integral_add hi (integrable_const _), hz, integral_const,probReal_univ,one_smul]
  ring

theorem small_information (p : ProbDist ι) (x : ι → E)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1/2) (hb : ∀ i, ‖x i‖ ≤ r) :
    |information p x - ∑ i, p.pmf i * (‖center p x i‖^2/2)| ≤ 16*r^4 := by
  rw [← information_center p x,information_eq]
  have h := centered_bound p _ (center_mean p x) (by positivity : 0 ≤ 2*r) (by linarith)
    (center_radius p x hb)
  rw [abs_le]
  constructor <;> linarith [(divergence_bound p (center p x)).1]

run_cmd do
  for result in #[``likelihood_ratio, ``information_center, ``information_eq, ``small_information] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Shift
