import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Hilbert
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Empirical
open MeasureTheory ProbabilityTheory Real Filter Topology InfoTheory Observation
open InnerProductSpace Shift
open scoped RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

structure FiniteImage (μ : Measure Ω) (p : ProbDist ι) (g : Ω → ι) : Prop where
  meas : Measurable g
  test : ∀ f : ι → ℝ, (∫ a, f (g a) ∂μ) = ∑ i, p.pmf i * f i

variable {g : Ω → ι} {p : ProbDist ι}

theorem FiniteImage.square (hg : FiniteImage μ p g) (x : ι → E) :
    Integrable (fun a => ‖x (g a)‖^2) μ := by
  have h : Integrable (fun i => ‖x i‖^2) (μ.map g) := Integrable.of_finite
  exact h.comp_measurable hg.meas

theorem FiniteImage.population_eq (hg : FiniteImage μ p g) (x : ι → E) :
    population μ (x ∘ g) = information p x := by
  have he (y) : (∫ a, likelihood ((x ∘ g) a) y ∂μ) = mixture p x y :=
    hg.test (fun i => likelihood (x i) y)
  rw [population,information_eq]
  simp_rw [he]
  have hm := mixture_integrable p x
  have hu : Integrable (fun y => mixture p x y - 1) (stdGaussian E) := hm.sub (integrable_const _)
  unfold phi term
  rw [integral_sub (mixture_entropy_integrable p x) hu,
    integral_sub hm (integrable_const _),mixture_total,integral_const,probReal_univ,
    one_smul,sub_self,sub_zero]
  simp only [Function.comp_apply]
  rw [hg.test (fun i => ‖x i‖^2/2)]
  all_goals rfl

variable {κ F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem population_to_hilbert [Countable κ] (c : HilbertBasis κ ℝ F)
    {x : Ω → E} {z : Ω → F} (hx : Measurable x) (hz : Measurable z)
    (hx2 : Integrable (fun a => ‖x a‖^2) μ) (hz2 : Integrable (fun a => ‖z a‖^2) μ)
    {e : Ω → ℝ} {u : ℝ} (he : Integrable e μ)
    (h : ∀ a d, ‖x a-x d‖^2 ≤ ‖z a-z d‖^2 + u + e a + e d) :
    population μ x ≤ hilbertInfo μ c z + u/4 + (∫ a, e a ∂μ)/2 := by
  have hl := (tail_limit c hz hz2).const_add
    (hilbertInfo μ c z + u/4 + (∫ a, e a ∂μ)/2)
  rw [add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards with t
  have ht : Integrable (fun a => tail c t (z a)) μ := hz2.sub (cut_integrable c t hz hz2)
  have hv : Integrable (fun a => e a + 2 * tail c t (z a)) μ := he.add (ht.const_mul _)
  have hp := population_compare hx ((cut_measurable c t).comp hz)
    hx2 (cut_integrable c t hz hz2) (u := u) hv (fun a d => by
      simp only [Function.comp_apply, ← cut_sub]
      have ha := cut_error c t (z a) (z d)
      rw [← cut_sub] at ha
      linarith [h a d])
  rw [integral_add he (ht.const_mul _),integral_const_mul] at hp
  have hb : population μ (cut c t ∘ z) ≤ hilbertInfo μ c z := le_ciSup (projected_bdd c hz hz2) t
  linarith

theorem hilbert_to_population (c : HilbertBasis κ ℝ F)
    {x : Ω → E} {z : Ω → F} (hx : Measurable x) (hz : Measurable z)
    (hx2 : Integrable (fun a => ‖x a‖^2) μ) (hz2 : Integrable (fun a => ‖z a‖^2) μ)
    {e : Ω → ℝ} {u : ℝ} (he : Integrable e μ)
    (h : ∀ a d, ‖z a-z d‖^2 ≤ ‖x a-x d‖^2 + u + e a + e d) :
    hilbertInfo μ c z ≤ population μ x + u/4 + (∫ a, e a ∂μ)/2 := by
  apply ciSup_le
  intro t
  apply population_compare ((cut_measurable c t).comp hz) hx
    (cut_integrable c t hz hz2) hx2 he
  intro a d
  simp only [Function.comp_apply,← cut_sub]
  exact (cut_bound _ _ _).trans (h a d)


run_cmd do
  for result in #[``FiniteImage.square, ``FiniteImage.population_eq, ``population_to_hilbert, ``hilbert_to_population] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Empirical
