import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LabelTest
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Shift
open InfoTheory Real MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped RealInnerProductSpace BoundedContinuousFunction
variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {R ε : ℝ}
noncomputable section

theorem label_lip (P : ProbDist ι) (x : ι → E) (ε : ℝ) (hx : ∀ i, ‖x i‖ ≤ R)
    (i : ι) (y z : E) :
    labelScore P x ε i y - labelScore P x ε i z ≤ 2*R*‖y-z‖ := by
  letI : MeasurableSpace ι := ⊤
  letI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have hh := Profile.log_lip (μ := (Profile.atomLaw P id : Measure ι))
    (measurable_of_finite x) hx z y
  have he (a) : Profile.mixDensity (Profile.atomLaw P id : Measure ι) x a = mixture P x a :=
    Profile.atom_integral P id (fun j => likelihood (x j) a)
  rw [he,he,norm_sub_rev] at hh
  have ht := (real_inner_le_norm (x i) (y-z)).trans
    (mul_le_mul_of_nonneg_right (hx i) (norm_nonneg _))
  rw [inner_sub_right] at ht
  have hp := (norm_nonneg _).trans (hx i)
  unfold labelScore
  split_ifs
  · refine (max_sub_max_le_max _ _ _ _).trans (max_le (by rw [sub_self]; positivity) ?_)
    rw [log_div (lik_pos _ _).ne' (mixture_pos _ _ _).ne',
      log_div (lik_pos _ _).ne' (mixture_pos _ _ _).ne',likelihood,likelihood,log_exp,log_exp]
    linarith
  · rw [sub_self]; positivity

theorem label_gain (P : ProbDist ι) (x : ι → E) (ε : ℝ) :
    information P x ≤ ∑ i, P.pmf i * ∫ y, labelScore P x ε i (x i+y) ∂stdGaussian E := by
  apply Finset.sum_le_sum
  intro i _
  rcases (P.nonneg i).eq_or_lt with hi|hi
  · simp only [← hi,zero_mul,le_refl]
  apply mul_le_mul_of_nonneg_left _ hi.le
  have hm : Measurable (mixture P x) := by unfold mixture likelihood; fun_prop
  have hh : Integrable (fun y => log (mixture P x (x i+y))) (stdGaussian E) :=
    (integrable_map_measure hm.log.aestronglyMeasurable
      (show AEMeasurable (fun y => x i+y) (stdGaussian E) from by fun_prop)).mp
        (log_mixture_integrable P x _)
  have ht : Integrable (fun y => ⟪x i,y⟫) (stdGaussian E) :=
    (toDual ℝ E (x i)).integrable_comp IsGaussian.integrable_id
  apply integral_mono
  · simp_rw [log_div (lik_pos _ _).ne' (mixture_pos _ _ _).ne',likelihood,log_exp,inner_add_right]
    exact (((integrable_const ⟪x i,x i⟫).add ht).sub (integrable_const (‖x i‖^2/2))).sub hh
  · exact (integrable_const (μ := stdGaussian E) (|log ε|+|log (P.pmf i)|)).mono'
      ((label_continuous P x ε i).comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact label_bound _ _ _ _ _)
  · intro y
    simp only [labelScore,hi,ite_true]
    exact le_max_right _ _

end

run_cmd do
  for result in #[``label_lip, ``label_gain] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Shift
