import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.PeakAchievability
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.NakagamiTruncation
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RicianTruncation

/-! The capacity conclusions in the two ordered-mean regimes of Theorem 4. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {m₁ m₂ : ℝ} {μ₁ μ₂ : Measure ℂ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

/-- Theorem 4, terminal conclusion for Nakagami squared gains. -/
theorem nakagami_capacity_region (hImmse : GuoShamaiVerduVectorIMMSE2005)
    {a₁ a₂ : ℝ} (ha₂ : 0 < a₂) (ha : a₂ < a₁)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm : m₂ ≤ m₁)
    (h₁ : μ₁.map (fun h => ‖h‖^2) = gammaMeasure a₁ (a₁/m₁))
    (h₂ : μ₂.map (fun h => ‖h‖^2) = gammaMeasure a₂ (a₂/m₂))
    {p : ℝ} (hp : 0 < p) :
    fadingAverageCapacity μ₁ μ₂ p = closure (fadingFiniteUnion μ₁ μ₂ p) ∧
    fadingPeakCapacity μ₁ μ₂ p = closure (fadingFiniteUnion μ₁ μ₂ p) ∧
    closure (fadingBorelUnion μ₁ μ₂ p) = closure (fadingFiniteUnion μ₁ μ₂ p) := by
  refine fading_capacity_region μ₁ μ₂ hImmse ?_ ?_ hp
  · rw [h₁]
    exact (nakagami_mean (ha₂.trans ha) hm₁).1
  · rw [h₁,h₂]
    exact (nakagami_truncation_iff ha₂ ha hm₁ hm₂).mpr hm

/-- Theorem 4, terminal conclusion for the Rician gain density,
including a Rayleigh second receiver. -/
theorem rician_capacity_region (hImmse : GuoShamaiVerduVectorIMMSE2005)
    {K₁ K₂ : ℝ} (hk₂ : 0 ≤ K₂) (hk : K₂ < K₁)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm : m₂ ≤ m₁)
    (h₁ : μ₁.map (fun h => ‖h‖^2) = ricianMeasure K₁ ((K₁+1)/m₁))
    (h₂ : μ₂.map (fun h => ‖h‖^2) = ricianMeasure K₂ ((K₂+1)/m₂))
    {p : ℝ} (hp : 0 < p) :
    fadingAverageCapacity μ₁ μ₂ p = closure (fadingFiniteUnion μ₁ μ₂ p) ∧
    fadingPeakCapacity μ₁ μ₂ p = closure (fadingFiniteUnion μ₁ μ₂ p) ∧
    closure (fadingBorelUnion μ₁ μ₂ p) = closure (fadingFiniteUnion μ₁ μ₂ p) := by
  refine fading_capacity_region μ₁ μ₂ hImmse ?_ ?_ hp
  · rw [h₁]
    exact (rician_mean_parameter (hk₂.trans hk.le) hm₁).1
  · rw [h₁,h₂]
    exact (rician_truncation_iff hk₂ hk.le hm₁ hm₂).mpr hm

open Lean in
run_cmd do
  for result in #[``nakagami_capacity_region, ``rician_capacity_region] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
