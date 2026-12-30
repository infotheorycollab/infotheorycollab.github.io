import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RandomizedGenieFano
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.RandomizedBlockComparison
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.BlockInformationBound
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.MessageChannelChain

/-! The first finite-block sum constraint of the more-capable converse. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {n : ℕ}
local notation "Word" => Fin (n+1) → ℂ
local notation "Obs" => Fin (n+1) → CoherentOutput

private theorem word_message_chain {A : ℕ} [NeZero A]
    (K : Kernel (Fin A) Word) [IsMarkovKernel K] (W : Kernel Word Obs) [IsMarkovKernel W] :
    jointInformation ((K ∘ₘ fadingUniform A) ⊗ₘ W) =
      jointInformation (fadingUniform A ⊗ₘ (W ∘ₖ K)) +
      ∫⁻ a, jointInformation (K a ⊗ₘ W) ∂fadingUniform A := by
  rw [DirtyPaperWiretapCapacity.finiteMessage_channel_chain, lintegral_fintype]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem firstSum_information {A B : ℕ} [NeZero A] [NeZero B]
    (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (horder : ∀ a > 0, (∫ s, min s a ∂μ₂.map (fun h => ‖h‖^2)) ≤
      ∫ s, min s a ∂μ₁.map (fun h => ‖h‖^2))
    (C : Kernel (Fin A × Fin B) Word) [IsMarkovKernel C]
    (hpower : ∀ i : Fin (n+1), Integrable (fun x : Word => ‖x i‖^2)
      (fadingEncoderRow C ∘ₘ fadingUniform A)) :
    let W₁ : Kernel Word Obs := fadingWordReceiverKernel (fun _ => μ₁)
    let W₂ : Kernel Word Obs := fadingWordReceiverKernel (fun _ => μ₂)
    jointInformation (fadingUniform A ⊗ₘ (W₁ ∘ₖ fadingEncoderRow C)) +
      (∫⁻ a, jointInformation (fadingUniform B ⊗ₘ (W₂ ∘ₖ C.sectR a)) ∂fadingUniform A) ≤
      jointInformation ((fadingEncoderRow C ∘ₘ fadingUniform A) ⊗ₘ W₁) := by
  intro W₁ W₂
  have hnn (μ : Measure ℂ) : ∀ᵐ s ∂μ.map (fun h => ‖h‖^2), 0 ≤ s :=
    (ae_map_iff (by fun_prop) measurableSet_Ici).mpr (Eventually.of_forall fun _ => sq_nonneg _)
  have hμ₂ := (integrable_and_mean_of_truncation_order _ _ (hnn μ₁) (hnn μ₂) hμ₁ horder).1
  rw [word_message_chain]
  refine add_le_add le_rfl (le_trans ?_ (fadingWord_conditional_moreCapable
    hImmse (fadingUniform A) (fadingEncoderRow C) μ₁ μ₂ hμ₁ hμ₂ horder hpower))
  apply lintegral_mono
  intro a
  change _ ≤ jointInformation ((C.sectR a ∘ₘ fadingUniform B) ⊗ₘ W₂)
  rw [word_message_chain]
  exact le_self_add

private theorem firstSum_arithmetic {A B I J L E S : ℝ≥0∞}
    (ha : A ≤ I + L + E * A) (hb : B ≤ J + L + E * B) (hs : I + J ≤ S) :
    A + B ≤ S + (L + L) + E * (A + B) := by
  apply (add_le_add ha hb).trans
  rw [mul_add, add_add_add_comm (I + L) (E * A) (J + L) (E * B), add_add_add_comm I L J L]
  exact add_le_add (add_le_add hs le_rfl) le_rfl

private theorem word_symbol_power (ν : Measure Word) {D : ℝ}
    (h : (∑ i : Fin (n+1), ∫⁻ x, ENNReal.ofReal (‖x i‖^2) ∂ν) ≤ ENNReal.ofReal D)
    (i : Fin (n+1)) : Integrable (fun x : Word => ‖x i‖^2) ν := by
  have hn : 0 ≤ᵐ[ν] (fun x : Word => ‖x i‖^2) :=
    Eventually.of_forall fun x => sq_nonneg ‖x i‖
  have hm : Measurable (fun x : Word => ‖x i‖^2) := by fun_prop
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
  have hsum := lt_of_le_of_lt h ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt (Finset.single_le_sum (f := fun j : Fin (n+1) =>
    ∫⁻ x, ENNReal.ofReal (‖x j‖^2) ∂ν) (fun _ _ => zero_le) (Finset.mem_univ i)) hsum

set_option maxHeartbeats 600000 in
/-- For every positive blocklength, independent uniform messages of the printed
ceiling sizes and any randomized no-feedback encoder satisfying average power,
the first sum constraint holds up to two Fano constants and the actual union
error times an upper bound on the logarithm of the message-pair count. -/
theorem fadingRandomized_first_sum (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable id (μ₁.map (fun h => ‖h‖^2)))
    (horder : ∀ a > 0, (∫ s, min s a ∂μ₂.map (fun h => ‖h‖^2)) ≤
      ∫ s, min s a ∂μ₁.map (fun h => ‖h‖^2))
    {R₁ R₂ P : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (_hP : 0 < P)
    (C : Kernel (Fin (fadingMessageCount (n+1) R₁) × Fin (fadingMessageCount (n+1) R₂)) Word)
    [IsMarkovKernel C]
    (d : Obs → Fin (fadingMessageCount (n+1) R₁)) (e : Obs → Fin (fadingMessageCount (n+1) R₂))
    (hd : Measurable d) (he : Measurable e)
    (hpower : (∑ i : Fin (n+1), ∫⁻ x, ENNReal.ofReal (‖x i‖^2)
        ∂(fadingEncoderRow C ∘ₘ fadingUniform (fadingMessageCount (n+1) R₁))) ≤
      ENNReal.ofReal (((n+1 : ℕ) : ℝ)*P)) :
    let ν := fadingEncoderRow C ∘ₘ fadingUniform (fadingMessageCount (n+1) R₁)
    let err := fadingRandomizedError C (fadingBroadcastWordKernel μ₁ μ₂) d e
    let L := ENNReal.ofReal (Real.log 2)
    let N := ((n+1 : ℕ) : ℝ)
    ENNReal.ofReal (N * (R₁ + R₂)) ≤
      (∑ i : Fin (n+1), jointInformation ((ν.map (fun x => x i)) ⊗ₘ fadingReceiverKernel μ₁)) +
      (L + L) + err * (ENNReal.ofReal (N * (R₁ + R₂)) + (L + L)) := by
  intro ν err L N
  have hp := word_symbol_power ν hpower
  obtain ⟨ha,hb⟩ := fadingRandomized_genie_fano C (fadingBroadcastWordKernel μ₁ μ₂) d e hd he
  rw [fadingBroadcastWordKernel, Kernel.fst_prod] at ha
  rw [fadingBroadcastWordKernel, Kernel.snd_prod] at hb
  have h := firstSum_arithmetic ha hb
    ((firstSum_information hImmse μ₁ μ₂ hμ₁ horder C hp).trans
      (fadingWord_information_le_sum ν (fun _ => μ₁)))
  obtain ⟨hl₁,hu₁⟩ := fadingMessageCount_log_bounds (n+1) hR₁
  obtain ⟨hl₂,hu₂⟩ := fadingMessageCount_log_bounds (n+1) hR₂
  have hN : 0 ≤ N := Nat.cast_nonneg _
  rw [mul_add, ENNReal.ofReal_add (mul_nonneg hN hR₁) (mul_nonneg hN hR₂)]
  refine (add_le_add (ENNReal.ofReal_le_ofReal hl₁) (ENNReal.ofReal_le_ofReal hl₂)).trans
    (h.trans (add_le_add le_rfl (mul_le_mul_right ?_ _)))
  rw [add_add_add_comm]
  exact add_le_add ((ENNReal.ofReal_le_ofReal hu₁).trans ENNReal.ofReal_add_le)
    ((ENNReal.ofReal_le_ofReal hu₂).trans ENNReal.ofReal_add_le)

open Lean in
run_cmd do
  for result in #[``fadingRandomized_first_sum] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
