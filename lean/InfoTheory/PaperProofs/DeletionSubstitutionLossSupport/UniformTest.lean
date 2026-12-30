import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.MixtureTest
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open TopologicalSpace
open scoped BoundedContinuousFunction
variable {A E : Type} [TopologicalSpace A] [PseudoMetrizableSpace A] [SecondCountableTopology A]
  [TopologicalSpace E] [PseudoMetrizableSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

theorem varying_test (g : A × E →ᵇ ℝ) :
    Continuous (fun p : A × ProbabilityMeasure E => ∫ x, g (p.1,x) ∂(p.2 : Measure E)) := by
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  have hm := (ProbabilityMeasure.continuous_prod (α := A) (β := E)).comp
    ((continuous_diracProba.comp continuous_fst).prodMk continuous_snd)
  have h := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp hm
  apply h.congr
  intro p
  change (∫ q, g q ∂(Measure.dirac p.1).prod (p.2 : Measure E)) = _
  rw [Measure.dirac_prod,integral_map (by fun_prop) g.continuous.aestronglyMeasurable]

theorem uniform_weak_test [CompactSpace A] (g : A × E →ᵇ ℝ)
    (ν : ProbabilityMeasure E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ μ : ProbabilityMeasure E in 𝓝 ν, ∀ a : A,
      |(∫ x, g (a,x) ∂(μ : Measure E)) - ∫ x, g (a,x) ∂(ν : Measure E)| < ε := by
  have h := ((varying_test g).sub ((varying_test g).comp
    (continuous_fst.prodMk (continuous_const (y := ν))))).abs
  obtain ⟨U,V,_,hv,hu,hv',hUV⟩ := generalized_tube_lemma
    (isCompact_univ (X := A)) (isCompact_singleton (x := ν))
    (isOpen_lt h (continuous_const (y := ε))) (fun p hp => by
      have h' : p.2 = ν := hp.2
      simp [Function.comp_apply,h',hε])
  filter_upwards [hv.mem_nhds (hv' (Set.mem_singleton ν))] with μ hμ
  intro a
  exact hUV (show (a,μ) ∈ U ×ˢ V from ⟨hu (Set.mem_univ _),hμ⟩)


run_cmd do
  for result in #[``varying_test, ``uniform_weak_test] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
