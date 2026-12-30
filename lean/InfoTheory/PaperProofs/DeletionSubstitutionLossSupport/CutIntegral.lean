import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.CutTest
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ForecastNormal
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology TopologicalSpace Shift Empirical
open scoped BoundedContinuousFunction
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {R n : ℝ}

variable {A : Type} [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
variable {x : A → E}

theorem cut_integral (hx : Continuous x) (hr : ∀ a, ‖x a‖ ≤ R) (hn : 0 ≤ n)
    (ν : ProbabilityMeasure A) :
    divergence (ν : Measure A) x ≤
    (∫ a, (∫ y, cutTest hx hr hn (ν,x a+y) ∂stdGaussian E) ∂(ν : Measure A)) -
      (∫ y, exp (cutTest hx hr hn (ν,y)) ∂stdGaussian E) + 1 +
      (∫ y : E, exp ((2*R)*‖y‖)+1 ∂stdGaussian E)*exp (-n) := by
  let g (y : E) := cutTest hx hr hn (ν,y)
  have hc : Continuous g := (cutTest hx hr hn).continuous.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (fun p : A × E => g (x p.1+p.2)) ((ν : Measure A).prod (stdGaussian E)) := by
    apply (integrable_const n).mono' (by fun_prop)
    filter_upwards with p
    rw [Real.norm_eq_abs]
    exact cut_abs hn _
  have hu : Integrable (fun y => exp (g y)) (stdGaussian E) := by
    apply (integrable_const (exp n)).mono' (by fun_prop)
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_exp,exp_le_exp]
    exact (le_abs_self _).trans (cut_abs hn _)
  obtain ⟨hm,he⟩ := predictive_mean hx.measurable hc.measurable hi
  rw [integral_prod _ hi] at he
  have hv := (gaussian_linear (E := E) (2*R)).add (integrable_const (μ := stdGaussian E) (1:ℝ))
  have h1 := (hm.sub hu).add (integrable_const 1)
  refine le_trans (integral_mono (divergence_integrable hx.measurable hr)
    (h1.add (hv.mul_const (exp (-n)))) ?_) ?_
  · intro y
    refine (cut_bound (density_positive hx.measurable y) n).trans (add_le_add le_rfl ?_)
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    apply add_le_add _ le_rfl
    change _ ≤ exp (2*R*‖y‖)
    rw [mul_assoc,two_mul,exp_add,sq]
    exact mul_self_le_mul_self (density_positive hx.measurable y).le
      (density_bound hx.measurable hr y)
  · simp only [Pi.add_apply,Pi.sub_apply]
    rw [integral_add (by exact h1) (by exact hv.mul_const _),
      integral_add (by exact hm.sub hu) (integrable_const _),
      integral_sub hm hu,he,integral_mul_const,integral_const]
    simp [g]

run_cmd do
  for result in #[``cut_integral] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
