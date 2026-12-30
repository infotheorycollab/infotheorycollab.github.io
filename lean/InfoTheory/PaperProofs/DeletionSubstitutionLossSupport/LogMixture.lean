import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Center

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Shift
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped RealInnerProductSpace NNReal ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {ι : Type} [Fintype ι]
open InfoTheory

theorem log_mixture_bound (p : ProbDist ι) (x : ι → E) (y : E) :
    |log (mixture p x y)| ≤ ∑ i, |⟪x i,y⟫ - ‖x i‖^2/2| := by
  let B := ∑ i, |⟪x i,y⟫ - ‖x i‖^2/2|
  have hb (i : ι) : |⟪x i,y⟫ - ‖x i‖^2/2| ≤ B :=
    Finset.single_le_sum (fun j _ => abs_nonneg (⟪x j,y⟫ - ‖x j‖^2/2)) (Finset.mem_univ i)
  have hc (z : ℝ) : ∑ i, p.pmf i * exp z = exp z := by
    rw [← Finset.sum_mul,p.sum_one,one_mul]
  rw [abs_le, le_log_iff_exp_le (mixture_pos p x y),log_le_iff_le_exp (mixture_pos p x y)]
  constructor
  · apply (hc (-B)).symm.le.trans
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (abs_le.mp (hb i)).1) (p.nonneg i)
  · apply le_trans _ (hc B).le
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (abs_le.mp (hb i)).2) (p.nonneg i)

theorem log_mixture_integrable (p : ProbDist ι) (x : ι → E) (μ : Measure E)
    [IsGaussian μ] : Integrable (fun y => log (mixture p x y)) μ := by
  have h (i : ι) : Integrable (fun y => |⟪x i,y⟫ - ‖x i‖^2/2|) μ := by
    have hi : Integrable (fun y => ⟪x i,y⟫) μ :=
      (toDual ℝ E (x i)).integrable_comp IsGaussian.integrable_id
    exact (hi.sub (integrable_const _)).abs
  apply (integrable_finsetSum _ (fun i _ => h i)).mono'
  · exact (Measurable.log (f := mixture p x) (by unfold mixture likelihood; fun_prop)).aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_eq_abs]
    exact log_mixture_bound p x y

theorem log_mixture_tilted (p : ProbDist ι) (x : ι → E) (a : E) :
    Integrable (fun y => likelihood a y * log (mixture p x y)) (stdGaussian E) := by
  have h : Integrable (fun y => log (mixture p x y)) (shifted a) := by
    rw [shifted_eq]
    exact log_mixture_integrable p x _
  rw [shifted,integrable_withDensity_iff_integrable_smul' (by unfold likelihood; fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [ENNReal.toReal_ofReal (lik_pos a _).le,smul_eq_mul] using h

theorem divergence_eq (p : ProbDist ι) (x : ι → E) :
    divergence p x = ∑ i, p.pmf i * ∫ y, log (mixture p x (x i+y)) ∂stdGaussian E := by
  have hs (i : ι) : ∫ y, log (mixture p x (x i+y)) ∂stdGaussian E =
      ∫ y, likelihood (x i) y * log (mixture p x y) ∂stdGaussian E := by
    rw [← shifted_integral,shifted_eq,integral_map (by fun_prop) (Measurable.log (f := mixture p x) (by unfold mixture likelihood; fun_prop)).aestronglyMeasurable]
  have he (y : E) : mixture p x y * log (mixture p x y) =
      ∑ i, p.pmf i * (likelihood (x i) y * log (mixture p x y)) := by
    rw [show mixture p x y = ∑ i, p.pmf i * likelihood (x i) y from rfl, Finset.sum_mul]
    simp only [mul_assoc,mixture]
  unfold divergence
  simp_rw [he,hs]
  rw [integral_finsetSum _ (fun i _ => (log_mixture_tilted p x (x i)).const_mul _)]
  simp_rw [integral_const_mul]

run_cmd do
  for result in #[``log_mixture_bound, ``log_mixture_integrable, ``log_mixture_tilted, ``divergence_eq] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Shift
