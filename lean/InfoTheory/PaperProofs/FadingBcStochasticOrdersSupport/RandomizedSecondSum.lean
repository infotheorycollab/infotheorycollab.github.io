import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.WeakRandomizedRate
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.SecondSumInformation

/-! The second finite-block sum-rate bound for a randomized no-feedback encoder. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {n : ℕ}
local notation "Word" => Fin (n+1) → ℂ
local notation "Obs" => Fin (n+1) → CoherentOutput

private theorem second_symbol_power (ν : Measure Word) {D : ℝ}
    (h : (∑ i : Fin (n+1), ∫⁻ x, ENNReal.ofReal (‖x i‖^2) ∂ν) ≤ ENNReal.ofReal D)
    (i : Fin (n+1)) : Integrable (fun x : Word => ‖x i‖^2) ν := by
  have hn : 0 ≤ᵐ[ν] (fun x : Word => ‖x i‖^2) :=
    Filter.Eventually.of_forall fun x => sq_nonneg ‖x i‖
  have hm : Measurable (fun x : Word => ‖x i‖^2) := by fun_prop
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
  have hsum := lt_of_le_of_lt h ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt (Finset.single_le_sum (f := fun j : Fin (n+1) =>
    ∫⁻ x, ENNReal.ofReal (‖x j‖^2) ∂ν) (fun _ _ => zero_le) (Finset.mem_univ i)) hsum

private theorem secondSum_arithmetic {A B I J L E S : ℝ≥0∞}
    (ha : A ≤ I + L + E * A) (hb : B ≤ J + L + E * B) (hs : I + J ≤ S) :
    A + B ≤ S + (L + L) + E * (A + B) := by
  apply (add_le_add ha hb).trans
  rw [mul_add, add_add_add_comm (I + L) (E * A) (J + L) (E * B), add_add_add_comm I L J L]
  exact add_le_add (add_le_add hs le_rfl) le_rfl

set_option maxHeartbeats 600000 in
/-- The second sum-rate bound at the same Uᵢ as in the weak-user bound,
with the actual average union error, energy cap and message counts. -/
theorem fadingRandomized_second_sum (hImmse : GuoShamaiVerduVectorIMMSE2005)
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
        ∂(fadingEncoderRow C.swapLeft ∘ₘ fadingUniform (fadingMessageCount (n+1) R₂))) ≤
      ENNReal.ofReal (((n+1 : ℕ) : ℝ)*P)) :
    let π := fadingUniform (fadingMessageCount (n+1) R₂)
    let K := fadingEncoderRow C.swapLeft
    let err := fadingRandomizedError C (fadingBroadcastWordKernel μ₁ μ₂) d e
    let L := ENNReal.ofReal (Real.log 2)
    let N := ((n+1 : ℕ) : ℝ)
    ENNReal.ofReal (N * (R₁ + R₂)) ≤
      (∑ i, (fadingAuxiliaryInformation μ₂ (fadingSideJoint π K μ₁ μ₂ i) +
        fadingSideConditional π K μ₁ μ₂ μ₁ i)) +
      (L + L) + err * (ENNReal.ofReal (N * (R₁ + R₂)) + (L + L)) := by
  intro π K err L N
  have hp := second_symbol_power (K ∘ₘ π) hpower
  have hnn (μ : Measure ℂ) : ∀ᵐ s ∂μ.map (fun h => ‖h‖^2), 0 ≤ s :=
    (ae_map_iff (by fun_prop) measurableSet_Ici).mpr (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hμ₂ := (integrable_and_mean_of_truncation_order _ _ (hnn μ₁) (hnn μ₂) hμ₁ horder).1
  obtain ⟨hb,ha⟩ := fadingRandomized_genie_fano C.swapLeft
    (fadingBroadcastWordKernel μ₁ μ₂).swapRight e d he hd
  rw [fadingRandomizedError_swap C _ d e hd he, Kernel.fst_swapRight,
    fadingBroadcastWordKernel, Kernel.snd_prod] at hb
  rw [fadingRandomizedError_swap C _ d e hd he, Kernel.snd_swapRight,
    fadingBroadcastWordKernel, Kernel.fst_prod] at ha
  have hs := (add_le_add le_rfl (fadingPrivate_conditional_le C μ₁)).trans
    (fadingMessage_second_sum_information hImmse π K μ₁ μ₂ hμ₂ hp)
  rw [add_comm] at hs
  have h := secondSum_arithmetic ha hb hs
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
  for result in #[``fadingRandomized_second_sum] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
