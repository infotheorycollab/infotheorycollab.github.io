import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.EffectiveWord
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FiniteCoupling
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.AlignmentLower
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology InfoTheory
open Observation (bitInfo effective_replacement gaussianWord)
open Empirical Shift
attribute [local instance] finiteTwo
variable {b m n : ℕ} {s δ ρ T : ℝ} {u : Fin b → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
variable {g : Ω → ι} {p : ProbDist ι} {Z : Ω → Sample b}

theorem gaussianWord_metric (ρ : ℝ) (x y : Word n) :
    ‖gaussianWord ρ x - gaussianWord ρ y‖^2 = 4*ρ^2*hammingDistVec x y := by
  rw [EuclideanSpace.real_norm_sq_eq,hammingDistVec,Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [gaussianWord,PiLp.sub_apply,WithLp.ofLp_toLp]
  cases x i <;> cases y i <;> norm_num [Quadratic.sign] <;> ring

theorem alignment_measure (hz : MeasurePreserving Z μ (bridge T u))
    (P : Space b m) :
    alignment μ Z δ s P = alignment (bridge T u) id δ s P := by
  unfold alignment hilbertInfo
  congr 1
  funext S
  let x := cut (basis b) S ∘ shifts δ s P
  have hx : Measurable x := (cut_measurable _ _).comp (shifts_continuous _ _ _).measurable
  have he (f : _ → ℝ) (hf : Measurable f) :
      (∫ a, f (x (Z a)) ∂μ) = ∫ y, f (x y) ∂bridge T u := by
    rw [← hz.map_eq]
    exact (integral_map hz.measurable.aemeasurable (hf.comp hx).aestronglyMeasurable).symm
  change population μ (x ∘ Z) = population (bridge T u) x
  have hm (z) := he (fun y => likelihood y z) (by unfold likelihood; fun_prop)
  have hs' := he (fun y => ‖y‖^2/2) (by fun_prop)
  simp only [population,Function.comp_apply,hm,hs']

theorem assess_lower (hr : ρ ∈ Interior) (hr' : ρ ≤ 1/2)
    (hδ : 0 ≤ δ) (hs : 0 < s) (P : Space b m) (x : ι → Word n)
    (hg : FiniteImage μ p g) (hz : MeasurePreserving Z μ (bridge T u))
    {e : Ω → ℝ} {r : ℝ} (he : Integrable e μ)
    (h : ∀ a d, (∑ i, 4*δ*intensity s (P i)*|Z a i - Z d i|) ≤
      4*ρ^2*hammingDistVec (x (g a)) (x (g d)) + r + e a + e d) :
    alignment (bridge T u) id δ s P ≤ bitInfo hr p x + n*(22*ρ^4) + r/4 +
      (∫ a, e a ∂μ)/2 := by
  have hw (i) : Integrable (fun a => |Z a i|) μ :=
    hz.integrable_comp_of_integrable (bridge_int _ _ _)
  rw [← alignment_measure hz]
  have ht := hilbert_to_population (basis b)
    ((measurable_of_finite (gaussianWord ρ ∘ x)).comp hg.meas)
    ((shifts_continuous δ s P).measurable.comp hz.measurable)
    (hg.square _) (shifts_integrable hδ hs P hw)
    (u := r) he (fun a d => by
      simp only [Function.comp_apply,gaussianWord_metric,shifts_metric hδ hs]
      exact h a d)
  rw [hg.population_eq] at ht
  exact ht.trans (by linarith [(abs_le.mp (effective_replacement hr hr' p x)).1])

theorem assess_upper (hr : ρ ∈ Interior) (hr' : ρ ≤ 1/2)
    (hδ : 0 ≤ δ) (hs : 0 < s) (P : Space b m) (x : ι → Word n)
    (hg : FiniteImage μ p g) (hz : MeasurePreserving Z μ (bridge T u))
    {e : Ω → ℝ} {r : ℝ} (he : Integrable e μ)
    (h : ∀ a d, 4*ρ^2*hammingDistVec (x (g a)) (x (g d)) ≤
      (∑ i, 4*δ*intensity s (P i)*|Z a i - Z d i|) + r + e a + e d) :
    bitInfo hr p x ≤ alignment (bridge T u) id δ s P + n*(22*ρ^4) + r/4 +
      (∫ a, e a ∂μ)/2 := by
  haveI : Countable (axes b) := countable_basis (basis b)
  have hw (i) : Integrable (fun a => |Z a i|) μ :=
    hz.integrable_comp_of_integrable (bridge_int _ _ _)
  have ht := population_to_hilbert (basis b)
    ((measurable_of_finite (gaussianWord ρ ∘ x)).comp hg.meas)
    ((shifts_continuous δ s P).measurable.comp hz.measurable)
    (hg.square _) (shifts_integrable hδ hs P hw)
    (u := r) he (fun a d => by
      simp only [Function.comp_apply,gaussianWord_metric,shifts_metric hδ hs]
      exact h a d)
  rw [hg.population_eq] at ht
  rw [← alignment_measure hz]
  unfold alignment
  linarith [(abs_le.mp (effective_replacement hr hr' p x)).2]


run_cmd do
  for result in #[``gaussianWord_metric, ``alignment_measure, ``assess_lower, ``assess_upper] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
