import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GridInclusion
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GridCoverage

/-! Proposition 1. Rational inner polygons at prescribed Hausdorff tolerance. The product metric on ℝ × ℝ is the maximum of the coordinate distances. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem canonical_gain_order (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₂]
    (h₁ : CanonicalTableReceiver false μ₁) (h₂ : CanonicalTableReceiver true μ₂)
    (a : ℝ) (ha : 0 < a) :
    (∫ s, min s a ∂μ₂.map (fun g => ‖g‖^2)) ≤ ∫ s, min s a ∂μ₁.map (fun g => ‖g‖^2) := by
  let σ := μ₂.map (fun g => ‖g‖^2)
  haveI : IsProbabilityMeasure σ := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hs : ∀ᵐ s ∂σ, 0 ≤ s :=
    (ae_map_iff (by fun_prop) measurableSet_Ici).mpr (.of_forall fun _ => sq_nonneg _)
  have hi : Integrable (fun s => min s a) σ := by
    refine (integrable_const a).mono' ((by fun_prop : Measurable (fun s : ℝ => min s a)).aestronglyMeasurable) ?_
    filter_upwards [hs] with s h
    rw [Real.norm_of_nonneg (le_min h ha.le)]
    exact min_le_right _ _
  change μ₁.map (fun g => ‖g‖^2) = Measure.dirac 1 at h₁
  rw [h₁,integral_dirac]
  refine le_min ((integral_mono hi h₂.integrable (fun s => min_le_left s a)).trans_eq h₂.mean) ?_
  simpa using integral_mono hi (integrable_const a) (fun s => min_le_right s a)

/-- The procedure depends only on the rational power and tolerance.
It works for all channel phases with the stated gain laws. -/
theorem fading_effective_region (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : μ₁.map (fun g => ‖g‖^2) = Measure.dirac 1)
    (h₂ : μ₂.map (fun g => ‖g‖^2) = gammaMeasure 1 1)
    (P ε : ℚ) (hp : 0 < P) (hε : 0 < ε) :
    let T : Finset (ℚ × ℚ) := fadingRationalPolys P ε
    let R := ⋃ u ∈ T, fadingPoly u
    R ⊆ fadingAverageCapacity μ₁ μ₂ P ∧
      Metric.hausdorffDist R (fadingAverageCapacity μ₁ μ₂ P) ≤ (ε:ℝ) ∧
      R ⊆ fadingPeakCapacity μ₁ μ₂ P ∧
      Metric.hausdorffDist R (fadingPeakCapacity μ₁ μ₂ P) ≤ (ε:ℝ) := by
  intro T R
  change CanonicalTableReceiver false μ₁ at h₁
  change CanonicalTableReceiver true μ₂ at h₂
  obtain ⟨hA,hK,_⟩ := fading_capacity_region μ₁ μ₂ hImmse h₁.integrable
    (canonical_gain_order μ₁ μ₂ h₁ h₂) (show 0 < (P:ℝ) by exact_mod_cast hp)
  rw [hA,hK]
  let τ := ε / 28
  have ht : 0 < τ := by unfold τ; positivity
  have ht' : 0 < (τ:ℝ) := by exact_mod_cast ht
  have hsub : R ⊆ closure (fadingFiniteUnion μ₁ μ₂ P) :=
    (grid_inclusion hImmse μ₁ μ₂ h₁ h₂ hp ht).trans subset_closure
  have hdist : Metric.hausdorffDist R (closure (fadingFiniteUnion μ₁ μ₂ P)) ≤ (ε:ℝ) := by
    refine (fadingPoly_hausdorff (T := T) ht' hsub (fun _ hz =>
      grid_coverage hImmse μ₁ μ₂ h₁ h₂ hp ht hz)).trans_eq ?_
    unfold τ
    push_cast
    ring
  exact ⟨hsub,hdist,hsub,hdist⟩

open Lean in
run_cmd do
  for decl in [``canonical_gain_order,``fading_effective_region] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
