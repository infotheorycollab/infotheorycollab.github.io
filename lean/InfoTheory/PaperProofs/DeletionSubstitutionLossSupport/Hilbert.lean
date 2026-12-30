import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Cut

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Empirical
open MeasureTheory ProbabilityTheory Real Filter Topology InfoTheory Observation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
open InnerProductSpace Shift
open scoped RealInnerProductSpace
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Gaussian information for countably many independent standard noise
coordinates, as the supremum over finite projections. -/
noncomputable def hilbertInfo (μ : Measure Ω) (b : HilbertBasis ι ℝ E) (x : Ω → E) :=
  ⨆ s : Finset ι, population μ (cut b s ∘ x)

theorem projected_bdd (b : HilbertBasis ι ℝ E) {x : Ω → E}
    (hx : Measurable x) (h2 : Integrable (fun a => ‖x a‖^2) μ) :
    BddAbove (Set.range fun s => population μ (cut b s ∘ x)) := by
  refine ⟨∫ a, ‖x a‖^2/2 ∂μ,?_⟩
  rintro _ ⟨s,rfl⟩
  have hi := cut_integrable b s hx h2
  exact (population_range ((cut_measurable b s).comp hx) hi).2.trans
    (integral_mono (hi.div_const 2) (h2.div_const 2) fun a =>
      div_le_div_of_nonneg_right (cut_bound b s (x a)) (by norm_num))

variable {κ F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- Lemma 2, Gaussian comparison. The cross-error is charged once for
each input in a posterior pair. -/
theorem hilbert_compare [Countable κ] (b : HilbertBasis ι ℝ E) (c : HilbertBasis κ ℝ F)
    {x : Ω → E} {z : Ω → F} (hx : Measurable x) (hz : Measurable z)
    (hx2 : Integrable (fun a => ‖x a‖^2) μ) (hz2 : Integrable (fun a => ‖z a‖^2) μ)
    {e : Ω → ℝ} {u : ℝ} (he : Integrable e μ)
    (h : ∀ a d, ‖x a-x d‖^2 ≤ ‖z a-z d‖^2 + u + e a + e d) :
    hilbertInfo μ b x ≤ hilbertInfo μ c z + u/4 + (∫ a, e a ∂μ)/2 := by
  apply ciSup_le
  intro s
  have hl := (tail_limit c hz hz2).const_add
    (hilbertInfo μ c z + u/4 + (∫ a, e a ∂μ)/2)
  rw [add_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards with t
  have ht : Integrable (fun a => tail c t (z a)) μ := hz2.sub (cut_integrable c t hz hz2)
  have hv : Integrable (fun a => e a + 2 * tail c t (z a)) μ := he.add (ht.const_mul _)
  have hp := population_compare ((cut_measurable b s).comp hx) ((cut_measurable c t).comp hz)
    (cut_integrable b s hx hx2) (cut_integrable c t hz hz2) (u := u) hv
    (fun a d => by
      simp only [Function.comp_apply, ← cut_sub]
      have ha := cut_error c t (z a) (z d)
      rw [← cut_sub] at ha
      linarith [cut_bound b s (x a-x d),h a d])
  rw [integral_add he (ht.const_mul _),integral_const_mul] at hp
  have hb : population μ (cut c t ∘ z) ≤ hilbertInfo μ c z :=
    le_ciSup (projected_bdd c hz hz2) t
  linarith

run_cmd do
  for result in #[``projected_bdd, ``hilbert_compare] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Empirical
