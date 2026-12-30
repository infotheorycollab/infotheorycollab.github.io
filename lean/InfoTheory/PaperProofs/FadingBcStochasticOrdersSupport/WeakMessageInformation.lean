import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FutureIncrement
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RandomizedFirstSum

/-! Weak-message information under the actual hybrid auxiliary. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {n B : ℕ}
local notation "Word" => Fin (n+1) → ℂ
local notation "Rest" => Fin n → CoherentOutput

/-- U_i = (M₂, Y₁ past, Y₂ future), paired with the selected symbol. -/
noncomputable def fadingSideJoint (π : Measure (Fin B))
    (K : Kernel (Fin B) Word) [IsMarkovKernel K]
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (i : Fin (n+1)) : Measure ((Fin B × Rest) × ℂ) :=
  let R := fadingSideKernel μ₁ μ₂ i
  (π ⊗ₘ (R ∘ₖ K)) ⊗ₘ fadingAuxiliaryPosterior K R i

private theorem side_lower_conditional (π : Measure (Fin B)) [IsProbabilityMeasure π]
    (K : Kernel (Fin B) Word) [IsMarkovKernel K]
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    (∑ i : Fin (n+1), fadingConditionalInformation μ₂ (π ⊗ₘ (fadingSideKernel μ₁ μ₂ i ∘ₖ K))
        (fadingAuxiliaryPosterior K (fadingSideKernel μ₁ μ₂ i) i)) ≤
      ∑ b, π {b} * jointInformation (K b ⊗ₘ fadingWordReceiverKernel (fun _ => μ₂)) := by
  simp_rw [fadingAuxiliaryPosterior_rows, lintegral_fintype]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro b _
  rw [← Finset.sum_mul, mul_comm (π {b})]
  exact mul_le_mul_left (fadingWord_side_lower (K b) μ₁ μ₂) _

private theorem weak_cancel {I c b C J : ℝ≥0∞} (h : I + b ≤ J)
    (hc : c ≤ b) (he : C + c = J) (hf : J ≠ ∞) : I ≤ C := by
  have hcf : c ≠ ∞ := ne_top_of_le_ne_top hf (he ▸ (le_add_self : c ≤ C + c))
  exact (ENNReal.add_le_add_iff_right hcf).mp
    ((add_le_add le_rfl hc).trans (h.trans_eq he.symm))

set_option maxHeartbeats 500000 in
/-- Weak-message information is bounded by the sum of auxiliary
informations at the same past/future auxiliaries as the sum bound. -/
theorem fadingWeak_message_information (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (π : Measure (Fin B)) [IsProbabilityMeasure π]
    (K : Kernel (Fin B) Word) [IsMarkovKernel K]
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₂ : Integrable id (μ₂.map (fun h => ‖h‖^2)))
    (hp : ∀ i : Fin (n+1), Integrable (fun x : Word => ‖x i‖^2) (K ∘ₘ π)) :
    jointInformation (π ⊗ₘ (fadingWordReceiverKernel (fun _ => μ₂) ∘ₖ K)) ≤
      ∑ i, fadingAuxiliaryInformation μ₂ (fadingSideJoint π K μ₁ μ₂ i) := by
  let P := fun i : Fin (n+1) => (K ∘ₘ π).map (fun x => x i)
  let hP (i : Fin (n+1)) : IsProbabilityMeasure (P i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  have h := fadingWord_information_le_sum (K ∘ₘ π) (fun _ => μ₂)
  rw [DirtyPaperWiretapCapacity.finiteMessage_channel_chain] at h
  refine weak_cancel h (side_lower_conditional π K μ₁ μ₂) ?_ ?_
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

open Lean in
run_cmd do
  for result in #[``fadingWeak_message_information] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
