import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Population
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Empirical
open MeasureTheory ProbabilityTheory Real Filter Topology InfoTheory Observation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
open InnerProductSpace Shift
open scoped RealInnerProductSpace
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

noncomputable def cut (b : HilbertBasis ι ℝ E) (s : Finset ι) (x : E) : EuclideanSpace ℝ s :=
  WithLp.toLp 2 (fun i => ⟪x,b i⟫)

theorem cut_measurable (b : HilbertBasis ι ℝ E) (s : Finset ι) : Measurable (cut b s) := by
  apply Continuous.measurable
  unfold cut
  fun_prop

theorem cut_squared (b : HilbertBasis ι ℝ E) (s : Finset ι) (x : E) :
    ‖cut b s x‖^2 = ∑ i ∈ s, ⟪x,b i⟫^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  conv_rhs => rw [← s.sum_attach,Finset.attach_eq_univ]
  rfl

theorem cut_parseval (b : HilbertBasis ι ℝ E) (x : E) :
    HasSum (fun i => ⟪x,b i⟫^2) (‖x‖^2) := by
  simpa only [real_inner_comm _ x, ← sq,real_inner_self_eq_norm_sq] using
    b.hasSum_inner_mul_inner x x

theorem cut_bound (b : HilbertBasis ι ℝ E) (s : Finset ι) (x : E) :
    ‖cut b s x‖^2 ≤ ‖x‖^2 := by
  rw [cut_squared]
  exact sum_le_hasSum s (fun _ _ => sq_nonneg _) (cut_parseval b x)

theorem cut_sub (b : HilbertBasis ι ℝ E) (s : Finset ι) (x y : E) :
    cut b s (x-y) = cut b s x - cut b s y := by
  ext
  simp [cut,inner_sub_left]

noncomputable def tail (b : HilbertBasis ι ℝ E) (s : Finset ι) (x : E) :=
  ‖x‖^2 - ‖cut b s x‖^2

theorem cut_error (b : HilbertBasis ι ℝ E) (s : Finset ι) (x y : E) :
    ‖x-y‖^2 ≤ ‖cut b s x - cut b s y‖^2 + 2*tail b s x + 2*tail b s y := by
  have h := cut_bound b s (x+y)
  rw [show cut b s (x+y) = cut b s x + cut b s y by ext; simp [cut,inner_add_left]] at h
  unfold tail
  linarith [parallelogram_law_with_norm ℝ x y,
    parallelogram_law_with_norm ℝ (cut b s x) (cut b s y)]

theorem cut_integrable (b : HilbertBasis ι ℝ E) (s : Finset ι) {x : Ω → E}
    (hx : Measurable x) (h2 : Integrable (fun a => ‖x a‖^2) μ) :
    Integrable (fun a => ‖cut b s (x a)‖^2) μ := by
  apply h2.mono' (((cut_measurable b s).comp hx).norm.pow_const 2).aestronglyMeasurable
  filter_upwards with a
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact cut_bound _ _ _

theorem tail_limit [Countable ι] (b : HilbertBasis ι ℝ E) {x : Ω → E}
    (hx : Measurable x) (h2 : Integrable (fun a => ‖x a‖^2) μ) :
    Tendsto (fun s => ∫ a, tail b s (x a) ∂μ) atTop (𝓝 0) := by
  have h : Tendsto (fun s => ∫ a, ‖cut b s (x a)‖^2 ∂μ) atTop
      (𝓝 (∫ a, ‖x a‖^2 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun a => ‖x a‖^2)
      (Filter.Eventually.of_forall fun s => (cut_integrable b s hx h2).aestronglyMeasurable) ?_ h2 ?_
    · filter_upwards with s
      filter_upwards with a
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact cut_bound _ _ _
    · filter_upwards with a
      simp_rw [cut_squared]
      exact cut_parseval b (x a)
  have hh := h.const_sub (∫ a, ‖x a‖^2 ∂μ)
  rw [sub_self] at hh
  exact hh.congr (fun s => (integral_sub h2 (cut_integrable b s hx h2)).symm)

run_cmd do
  for result in #[``cut_measurable, ``cut_squared, ``cut_parseval, ``cut_bound, ``cut_sub, ``cut_error, ``cut_integrable, ``tail_limit] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Empirical
