import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.WeakMessageInformation

/-! Weak user's finite-block bound for randomized encoders. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem fadingRandomizedError_swap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {A B : ℕ} [NeZero A] [NeZero B] (C : Kernel (Fin A × Fin B) X) [IsMarkovKernel C]
    (W : Kernel X (Y × Y)) [IsMarkovKernel W]
    (d : Y → Fin A) (e : Y → Fin B) (hd : Measurable d) (he : Measurable e) :
    fadingRandomizedError C.swapLeft W.swapRight e d = fadingRandomizedError C W d e := by
  unfold fadingRandomizedError
  rw [lintegral_lintegral_swap (measurable_of_countable _).aemeasurable]
  apply lintegral_congr
  intro a
  apply lintegral_congr
  intro b
  have hs : MeasurableSet {z : Y × Y | e z.1 ≠ b ∨ d z.2 ≠ a} :=
    (measurableSet_eq_fun (he.comp measurable_fst) measurable_const).compl.union
      (measurableSet_eq_fun (hd.comp measurable_snd) measurable_const).compl
  change (W.swapRight ∘ₖ C.swapLeft) (b,a) {z | e z.1 ≠ b ∨ d z.2 ≠ a} = _
  rw [Kernel.swapRight_eq, ← Kernel.map_comp, Kernel.map_apply _ measurable_swap,
    Measure.map_apply measurable_swap hs]
  change (W ∘ₖ C) (a,b) {z | e z.2 ≠ b ∨ d z.1 ≠ a} =
    (W ∘ₖ C) (a,b) {z | d z.1 ≠ a ∨ e z.2 ≠ b}
  simp only [or_comm]

variable {n : ℕ}
local notation "Word" => Fin (n+1) → ℂ
local notation "Obs" => Fin (n+1) → CoherentOutput

private theorem weak_symbol_power (ν : Measure Word) {D : ℝ}
    (h : (∑ i : Fin (n+1), ∫⁻ x, ENNReal.ofReal (‖x i‖^2) ∂ν) ≤ ENNReal.ofReal D)
    (i : Fin (n+1)) : Integrable (fun x : Word => ‖x i‖^2) ν := by
  have hn : 0 ≤ᵐ[ν] (fun x : Word => ‖x i‖^2) :=
    Filter.Eventually.of_forall fun x => sq_nonneg ‖x i‖
  have hm : Measurable (fun x : Word => ‖x i‖^2) := by fun_prop
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
  have hsum := lt_of_le_of_lt h ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt (Finset.single_le_sum (f := fun j : Fin (n+1) =>
    ∫⁻ x, ENNReal.ofReal (‖x j‖^2) ∂ν) (fun _ _ => zero_le) (Finset.mem_univ i)) hsum

set_option maxHeartbeats 600000 in
/-- The weak user rate bound for independent uniform messages, an arbitrary
randomized encoder and the actual probability of at least one error. -/
theorem fadingRandomized_weak_rate (hImmse : GuoShamaiVerduVectorIMMSE2005)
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
    ENNReal.ofReal (N * R₂) ≤
      (∑ i, fadingAuxiliaryInformation μ₂ (fadingSideJoint π K μ₁ μ₂ i)) +
      L + err * (ENNReal.ofReal (N * R₂) + L) := by
  intro π K err L N
  have hp := weak_symbol_power (K ∘ₘ π) hpower
  have hnn (μ : Measure ℂ) : ∀ᵐ s ∂μ.map (fun h => ‖h‖^2), 0 ≤ s :=
    (ae_map_iff (by fun_prop) measurableSet_Ici).mpr (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hμ₂ := (integrable_and_mean_of_truncation_order _ _ (hnn μ₁) (hnn μ₂) hμ₁ horder).1
  have hf := (fadingRandomized_genie_fano C.swapLeft
    (fadingBroadcastWordKernel μ₁ μ₂).swapRight e d he hd).1
  rw [fadingRandomizedError_swap C _ d e hd he, Kernel.fst_swapRight,
    fadingBroadcastWordKernel, Kernel.snd_prod] at hf
  obtain ⟨hl,hu⟩ := fadingMessageCount_log_bounds (n+1) hR₂
  refine (ENNReal.ofReal_le_ofReal hl).trans (hf.trans (add_le_add
    (add_le_add (fadingWeak_message_information hImmse π K μ₁ μ₂ hμ₂ hp) le_rfl)
    (mul_le_mul_right ?_ _)))
  exact (ENNReal.ofReal_le_ofReal hu).trans ENNReal.ofReal_add_le

open Lean in
run_cmd do
  for result in #[``fadingRandomizedError_swap, ``fadingRandomized_weak_rate] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
