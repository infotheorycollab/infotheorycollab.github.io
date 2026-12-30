import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RandomizedSecondSum

/-! Simultaneous converse bounds for the same code and auxiliary laws. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Marginalizing either message first gives precisely the same word law. -/
theorem fadingEncoderRow_swap {X : Type*} [MeasurableSpace X]
    {A B : ℕ} [NeZero A] [NeZero B] (C : Kernel (Fin A × Fin B) X) :
    fadingEncoderRow C ∘ₘ fadingUniform A =
      fadingEncoderRow C.swapLeft ∘ₘ fadingUniform B := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  have h (a : Fin A) : fadingEncoderRow C a s =
      ∫⁻ b, C (a,b) s ∂fadingUniform B := by
    change (C.sectR a ∘ₘ fadingUniform B) s = _
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    rfl
  have h' (b : Fin B) : fadingEncoderRow C.swapLeft b s =
      ∫⁻ a, C (a,b) s ∂fadingUniform A := by
    change (C.swapLeft.sectR b ∘ₘ fadingUniform A) s = _
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    rfl
  simp_rw [h, h']
  exact lintegral_lintegral_swap (measurable_of_countable _).aemeasurable

variable {n : ℕ}
local notation "Word" => Fin (n+1) → ℂ
local notation "Obs" => Fin (n+1) → CoherentOutput

set_option maxHeartbeats 600000 in
/-- All three converse bounds share the transmitted word law and the
same family of auxiliaries (M₂, Tᵢ), including for singleton streams. -/
theorem fadingRandomized_block_bounds (hImmse : GuoShamaiVerduVectorIMMSE2005)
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
    let π := fadingUniform (fadingMessageCount (n+1) R₂)
    let K := fadingEncoderRow C.swapLeft
    let err := fadingRandomizedError C (fadingBroadcastWordKernel μ₁ μ₂) d e
    let L := ENNReal.ofReal (Real.log 2)
    let N := ((n+1 : ℕ) : ℝ)
    let ν := K ∘ₘ π
    let δ := (L + L) + err * (ENNReal.ofReal (N * (R₁ + R₂)) + (L + L))
    let b := fun i => fadingAuxiliaryInformation μ₂ (fadingSideJoint π K μ₁ μ₂ i)
    ENNReal.ofReal (N * R₂) ≤ (∑ i, b i) + L + err * (ENNReal.ofReal (N * R₂) + L) ∧
    ENNReal.ofReal (N * (R₁ + R₂)) ≤
      (∑ i : Fin (n+1), jointInformation ((ν.map (fun x => x i)) ⊗ₘ fadingReceiverKernel μ₁)) + δ ∧
    ENNReal.ofReal (N * (R₁ + R₂)) ≤
      (∑ i, (b i + fadingSideConditional π K μ₁ μ₂ μ₁ i)) + δ := by
  intro π K err L N ν δ b
  have hp := hpower
  rw [← fadingEncoderRow_swap] at hp
  refine ⟨fadingRandomized_weak_rate hImmse μ₁ μ₂ hμ₁ horder hR₁ hR₂ hP C d e hd he hpower,
    ?_, ?_⟩
  · have h := fadingRandomized_first_sum hImmse μ₁ μ₂ hμ₁ horder hR₁ hR₂ hP C d e hd he hp
    dsimp only at h
    rw [fadingEncoderRow_swap, add_assoc] at h
    exact h
  · have h := fadingRandomized_second_sum hImmse μ₁ μ₂ hμ₁ horder hR₁ hR₂ hP C d e hd he hpower
    dsimp only at h
    rw [add_assoc] at h
    exact h

open Lean in
run_cmd do
  for result in #[``fadingEncoderRow_swap, ``fadingRandomized_block_bounds] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
