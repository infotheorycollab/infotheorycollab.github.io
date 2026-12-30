import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ListInfo

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Empirical
open MeasureTheory ProbabilityTheory Real Filter Topology InfoTheory Observation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
open InnerProductSpace Shift
open scoped RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem population_compare {x : Ω → E} {z : Ω → F}
    (hx : Measurable x) (hz : Measurable z)
    (hx2 : Integrable (fun a => ‖x a‖^2) μ) (hz2 : Integrable (fun a => ‖z a‖^2) μ)
    {e : Ω → ℝ} {u : ℝ} (he : Integrable e μ)
    (h : ∀ a b, ‖x a-x b‖^2 ≤ ‖z a-z b‖^2 + u + e a + e b) :
    population μ x ≤ population μ z + u/4 + (∫ a, e a ∂μ)/2 := by
  have hi : Integrable (fun a => u/4+e a/2) μ :=
    (integrable_const _).add (he.div_const _)
  have hc : ∫ a, (u/4+e a/2) ∂μ = u/4+(∫ a, e a ∂μ)/2 := by
    rw [integral_add (integrable_const _) (he.div_const _),integral_const,probReal_univ,
      one_smul,integral_div]
  rw [add_assoc,← hc]
  apply le_of_tendsto_of_tendsto' (list_limit hx hx2)
    ((list_limit hz hz2).add tendsto_const_nhds)
  intro n
  rw [← average_integral hi n, ← integral_add (list_integrable hz hz2 n) (average_integrable hi n)]
  apply integral_mono (list_integrable hx hx2 n)
    ((list_integrable hz hz2 n).add (average_integrable hi n))
  intro s
  have h1 := compare_finite (ProbDist.uniform (α := Fin (n+1))) (x ∘ s) (z ∘ s)
    (e := e ∘ s) (u := u) (fun i j => h (s i) (s j))
  simp only [Pi.add_apply,← uniform_average]
  exact h1

theorem population_zero (μ : Measure Ω) [IsProbabilityMeasure μ] :
    population μ (fun _ => (0:ℝ)) = 0 := by
  simp [population,likelihood,phi,term]

theorem population_range {x : Ω → E} (hx : Measurable x)
    (hx2 : Integrable (fun a => ‖x a‖^2) μ) :
    0 ≤ population μ x ∧ population μ x ≤ ∫ a, ‖x a‖^2/2 ∂μ := by
  constructor
  · have hc := population_compare (x := fun _ => (0:ℝ)) (z := x)
      measurable_const hx (integrable_const _) hx2 (u := 0)
      (integrable_const (0:ℝ)) (fun i j => by simp [sq_nonneg])
    simpa [population_zero] using hc
  · apply sub_le_self
    apply integral_nonneg
    intro y
    apply (phi_bracket _).1
    have hi := (likelihood_mem (μ := μ) x hx y).integrable (by norm_num)
    apply (integral_pos_iff_support_of_nonneg (fun _ => (lik_pos _ _).le) hi).mpr
    rw [show Function.support (fun a => likelihood (x a) y) = Set.univ by
      ext a; simp [Function.mem_support,(lik_pos _ _).ne'],measure_univ]
    exact zero_lt_one

run_cmd do
  for result in #[``population_compare, ``population_zero, ``population_range] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Empirical
