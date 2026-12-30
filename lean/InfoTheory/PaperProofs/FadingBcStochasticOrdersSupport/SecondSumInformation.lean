import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.SideTelescope

/-! The second sum of single-letter informations for the broadcast converse. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private theorem second_sum_cancel {I A B c₁ c₂ C J : ℝ≥0∞} (h : I + B ≤ J)
    (ht : A + c₂ = B + c₁) (he : C + c₂ = J) (hf : J ≠ ∞) :
    I + A ≤ C + c₁ := by
  have hc : c₂ ≠ ∞ := ne_top_of_le_ne_top hf (he ▸ (le_add_self : c₂ ≤ C + c₂))
  apply (ENNReal.add_le_add_iff_right hc).mp
  rw [add_assoc I A c₂, ht, ← add_assoc, add_right_comm C c₁ c₂, he]
  exact add_le_add h le_rfl

variable {n B : ℕ}
local notation "Word" => Fin (n+1) → ℂ

set_option maxHeartbeats 500000 in
/-- The sum of the weak-message information and the conditional
strong-receiver word information satisfies the second sum bound. -/
theorem fadingMessage_second_sum_information (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (π : Measure (Fin B)) [IsProbabilityMeasure π]
    (K : Kernel (Fin B) Word) [IsMarkovKernel K]
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₂ : Integrable id (μ₂.map (fun h => ‖h‖^2)))
    (hp : ∀ i : Fin (n+1), Integrable (fun x : Word => ‖x i‖^2) (K ∘ₘ π)) :
    jointInformation (π ⊗ₘ (fadingWordReceiverKernel (fun _ => μ₂) ∘ₖ K)) +
      (∑ b, π {b} * jointInformation (K b ⊗ₘ fadingWordReceiverKernel (fun _ => μ₁))) ≤
    ∑ i, (fadingAuxiliaryInformation μ₂ (fadingSideJoint π K μ₁ μ₂ i) +
      fadingSideConditional π K μ₁ μ₂ μ₁ i) := by
  rw [Finset.sum_add_distrib]
  let P := fun i : Fin (n+1) => (K ∘ₘ π).map (fun x => x i)
  let hP (i : Fin (n+1)) : IsProbabilityMeasure (P i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  have h := fadingWord_information_le_sum (K ∘ₘ π) (fun _ => μ₂)
  rw [DirtyPaperWiretapCapacity.finiteMessage_channel_chain] at h
  refine second_sum_cancel h (fadingMessage_side_telescope π K μ₁ μ₂) ?_ ?_
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    let R := fadingSideKernel μ₁ μ₂ i
    have he := fading_information_chain μ₂ (π ⊗ₘ (R ∘ₖ K)) (fadingAuxiliaryPosterior K R i)
    rw [fadingAuxiliaryPosterior_input, fadingInputInformation_eq_joint] at he
    exact he.symm
  · apply ENNReal.sum_ne_top.mpr
    intro i _
    have hpow : Integrable (fun z : ℂ => ‖z‖^2) (P i) := by
      have hm : Measurable (fun z : ℂ => ‖z‖^2) := by fun_prop
      have hproj : Measurable (fun x : Word => x i) := measurable_pi_apply i
      exact (integrable_map_measure (μ := K ∘ₘ π) hm.aestronglyMeasurable
        hproj.aemeasurable).mpr (hp i)
    change jointInformation (P i ⊗ₘ fadingReceiverKernel μ₂) ≠ ∞
    rw [← fadingInputInformation_eq_joint,
      fadingInputInformation_eq_integral_of_IMMSE hImmse μ₂ (P i) hμ₂ hpow]
    exact ENNReal.ofReal_ne_top

/-- The first private message, given M₂, enters the strong receiver
only through the randomized word. -/
theorem fadingPrivate_conditional_le [NeZero B] {A : ℕ} [NeZero A]
    (C : Kernel (Fin A × Fin B) Word) [IsMarkovKernel C]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    let W : Kernel Word (Fin (n+1) → CoherentOutput) := fadingWordReceiverKernel (fun _ => μ)
    (∫⁻ b, jointInformation (fadingUniform A ⊗ₘ (W ∘ₖ C.swapLeft.sectR b)) ∂fadingUniform B) ≤
      ∑ b, fadingUniform B {b} * jointInformation (fadingEncoderRow C.swapLeft b ⊗ₘ W) := by
  intro W
  rw [lintegral_fintype]
  apply Finset.sum_le_sum
  intro b _
  rw [mul_comm (fadingUniform B {b})]
  apply mul_le_mul_left
  change _ ≤ jointInformation ((C.swapLeft.sectR b ∘ₘ fadingUniform A) ⊗ₘ W)
  rw [DirtyPaperWiretapCapacity.finiteMessage_channel_chain]
  exact le_self_add

open Lean in
run_cmd do
  for result in #[``fadingMessage_second_sum_information, ``fadingPrivate_conditional_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
