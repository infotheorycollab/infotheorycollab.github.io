import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RateClipping

/-! The Borel auxiliary region and the finite-block converse with explicit rate loss. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- A physical single-letter rate polygon. The auxiliary law and
conditional input kernel are followed by the two memoryless receivers. -/
def fadingRatePolygon {U : Type*} [MeasurableSpace U]
    (μ₁ μ₂ : Measure ℂ) (p : ℝ) (ρ : Measure U) (P : Kernel U ℂ) (r : ℝ × ℝ) : Prop :=
  0 ≤ r.1 ∧ 0 ≤ r.2 ∧
  IsProbabilityMeasure ρ ∧ IsMarkovKernel P ∧
  Integrable (fun x => ‖x‖^2) (P ∘ₘ ρ) ∧ (∫ x, ‖x‖^2 ∂(P ∘ₘ ρ)) ≤ p ∧
  ENNReal.ofReal r.2 ≤ fadingAuxiliaryInformation μ₂ (ρ ⊗ₘ P) ∧
  ENNReal.ofReal (r.1+r.2) ≤ fadingAuxiliaryInformation μ₁ ((P ∘ₘ ρ).map (fun x => (x,x))) ∧
  ENNReal.ofReal (r.1+r.2) ≤
    fadingConditionalInformation μ₁ ρ P + fadingAuxiliaryInformation μ₂ (ρ ⊗ₘ P)

/-- The union over standard Borel auxiliaries, before taking closure. -/
def fadingBorelUnion (μ₁ μ₂ : Measure ℂ) (p : ℝ) : Set (ℝ × ℝ) :=
  {r | ∃ (U : Type) (_ : MeasurableSpace U) (_ : StandardBorelSpace U)
    (ρ : Measure U) (P : Kernel U ℂ), fadingRatePolygon μ₁ μ₂ p ρ P r}

variable {n : ℕ}
local notation "Word" => Fin (n+1) → ℂ
local notation "Obs" => Fin (n+1) → CoherentOutput

set_option maxHeartbeats 600000 in
/-- Every randomized block code gives a rate pair in the Borel union
after clipping by the explicit vanishing Fano loss. -/
theorem fadingRandomized_clipped_mem (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (horder : ∀ a > 0, (∫ s, min s a ∂μ₂.map (fun h => ‖h‖^2)) ≤
      ∫ s, min s a ∂μ₁.map (fun h => ‖h‖^2))
    {R₁ R₂ P : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hP : 0 < P)
    (C : Kernel (Fin (fadingMessageCount (n+1) R₁) × Fin (fadingMessageCount (n+1) R₂)) Word)
    [IsMarkovKernel C]
    (d : Obs → Fin (fadingMessageCount (n+1) R₁)) (e : Obs → Fin (fadingMessageCount (n+1) R₂))
    (hd : Measurable d) (he : Measurable e)
    (hpower : (∑ i : Fin (n+1), ∫⁻ x, ENNReal.ofReal (‖x i‖^2)
        ∂(fadingEncoderRow C.swapLeft ∘ₘ fadingUniform (fadingMessageCount (n+1) R₂))) ≤
      ENNReal.ofReal (((n+1 : ℕ) : ℝ)*P)) :
    let err := fadingRandomizedError C (fadingBroadcastWordKernel μ₁ μ₂) d e
    fadingClippedRates ((n+1 : ℕ) : ℝ) err.toReal (R₁,R₂) ∈ fadingBorelUnion μ₁ μ₂ P := by
  intro err
  let π := fadingUniform (fadingMessageCount (n+1) R₂)
  let K := fadingEncoderRow C.swapLeft
  let U := Fin (n+1) × Fin (fadingMessageCount (n+1) R₂) × (Fin n → CoherentOutput)
  let ρ : Measure U := fadingUniform (n+1) ⊗ₘ fadingTimedSide π K μ₁ μ₂
  let Q : Kernel U ℂ := fadingTimedInput K μ₁ μ₂
  have h := fadingRandomized_block_bounds hImmse μ₁ μ₂ hμ₁ horder hR₁ hR₂ hP C d e hd he hpower
  have herr : err ≤ 1 := fadingRandomizedError_le_one C _ d e
  have hn : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  obtain ⟨hq₁,hq₂,hw,ha,hb⟩ := fading_clip_bounds hn hR₁ hR₂ herr h
  rw [ENNReal.ofReal_natCast] at hw ha hb
  obtain ⟨hi,hp,hb',ha',hc'⟩ := fadingTimed_bounds π K μ₁ μ₂ hP.le hpower
  exact ⟨U, inferInstance, inferInstance, ρ, Q, hq₁, hq₂, inferInstance, inferInstance,
    hi, hp, hw.trans hb', ha.trans ha', hb.trans hc'⟩

open Lean in
run_cmd do
  for result in #[``fadingRandomized_clipped_mem] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
