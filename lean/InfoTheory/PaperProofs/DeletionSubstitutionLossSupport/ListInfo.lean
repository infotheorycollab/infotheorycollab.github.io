import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.SampledDivergence

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Empirical
open MeasureTheory ProbabilityTheory Real Filter Topology InfoTheory Observation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
open InnerProductSpace Shift
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def listInfo (x : Ω → E) (n : ℕ) (s : Batch Ω n) :=
  information (ProbDist.uniform (α := Fin (n+1))) (x ∘ s)

theorem uniform_average (f : Ω → ℝ) (n : ℕ) (s : Batch Ω n) :
    ∑ i, (ProbDist.uniform (α := Fin (n+1))).pmf i * f (s i) = average f n s := by
  simp [ProbDist.uniform,average,Finset.mul_sum]

theorem list_eq (x : Ω → E) (n : ℕ) (s : Batch Ω n) :
    listInfo x n s = average (fun a => ‖x a‖^2/2) n s -
      ∫ y, empirical x n y s ∂stdGaussian E := by
  let p := ProbDist.uniform (α := Fin (n+1))
  let z := x ∘ s
  have he (y : E) : empirical x n y s = phi (mixture p z y) := by
    unfold empirical
    rw [← uniform_average]
    rfl
  unfold listInfo
  rw [information_eq,← uniform_average]
  simp_rw [he]
  have hm := mixture_integrable p z
  have hu : Integrable (fun y => mixture p z y - 1) (stdGaussian E) := hm.sub (integrable_const _)
  unfold phi term
  rw [integral_sub (mixture_entropy_integrable p z) hu,
    integral_sub hm (integrable_const _),mixture_total,integral_const,probReal_univ,
    one_smul,sub_self,sub_zero]
  rfl

/-- Gaussian information by the mean divergence to pure noise minus
the divergence of the mixture. Phi(t) = t log t − t + 1. -/
noncomputable def population (μ : Measure Ω) (x : Ω → E) :=
  (∫ a, ‖x a‖^2/2 ∂μ) -
    ∫ y, phi (∫ a, likelihood (x a) y ∂μ) ∂stdGaussian E

theorem list_integrable {x : Ω → E} (hx : Measurable x)
    (h2 : Integrable (fun a => ‖x a‖^2) μ) (n : ℕ) :
    Integrable (listInfo x n) (law μ n) := by
  have he : listInfo x n = fun s => average (fun a => ‖x a‖^2/2) n s -
      ∫ y, empirical x n y s ∂stdGaussian E := funext (list_eq x n)
  rw [he]
  exact (average_integrable (h2.div_const 2) n).sub
    (empirical_integrable hx h2 n).integral_prod_right

theorem expected_list {x : Ω → E} (hx : Measurable x)
    (h2 : Integrable (fun a => ‖x a‖^2) μ) (n : ℕ) :
    ∫ s, listInfo x n s ∂law μ n =
      (∫ a, ‖x a‖^2/2 ∂μ) -
      ∫ y, ∫ s, empirical x n y s ∂law μ n ∂stdGaussian E := by
  have hi := empirical_integrable hx h2 n
  have he : Integrable (fun s => ∫ y, empirical x n y s ∂stdGaussian E) (law μ n) :=
    hi.integral_prod_right
  simp_rw [list_eq]
  rw [integral_sub (average_integrable (h2.div_const 2) n) he,
    average_integral (h2.div_const 2),integral_integral_swap (f := empirical x n) hi]

theorem list_limit {x : Ω → E} (hx : Measurable x)
    (h2 : Integrable (fun a => ‖x a‖^2) μ) :
    Tendsto (fun n => ∫ s, listInfo x n s ∂law μ n) atTop (𝓝 (population μ x)) := by
  simp_rw [expected_list hx h2]
  unfold population
  apply tendsto_const_nhds.sub
  apply tendsto_integral_of_dominated_convergence (F := fun n y => ∫ s, empirical x n y s ∂law μ n) (powerDensity μ x)
    (fun n => (empirical_integrable hx h2 n).integral_prod_left.aestronglyMeasurable)
    (power_density hx h2).1
  · intro n
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (empirical_nonneg x n y))]
    exact (empirical_bound hx n y).2
  · filter_upwards with y
    exact average_phi (μ := μ) (f := fun a => likelihood (x a) y) (fun a => lik_pos (x a) y) (likelihood_mem x hx y)

run_cmd do
  for result in #[``uniform_average, ``list_eq, ``list_integrable, ``expected_list, ``list_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Empirical
