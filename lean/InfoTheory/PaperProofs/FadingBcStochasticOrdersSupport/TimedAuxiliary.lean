import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.UniformTimeSharing

/-! A common time-shared auxiliary (J, M₂, T_J) for the three converse bounds. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {n B : ℕ}
local notation "Word" => Fin (n+1) → ℂ
local notation "Side" => Fin B × (Fin n → CoherentOutput)

/-- Conditional law of (M₂,T_J) at the selected time. -/
noncomputable def fadingTimedSide (π : Measure (Fin B)) (K : Kernel (Fin B) Word)
    (μ₁ μ₂ : Measure ℂ) : Kernel (Fin (n+1)) Side :=
  Kernel.ofFunOfCountable (fun i => π ⊗ₘ (fadingSideKernel μ₁ μ₂ i ∘ₖ K))

instance (π : Measure (Fin B)) [IsProbabilityMeasure π]
    (K : Kernel (Fin B) Word) [IsMarkovKernel K]
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsMarkovKernel (fadingTimedSide π K μ₁ μ₂) := by
  constructor
  intro i
  exact (inferInstance : IsProbabilityMeasure (π ⊗ₘ (fadingSideKernel μ₁ μ₂ i ∘ₖ K)))

/-- The channel input symbol conditional on the single auxiliary
(J, M₂, T_J). -/
noncomputable def fadingTimedInput (K : Kernel (Fin B) Word) [IsMarkovKernel K]
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    Kernel (Fin (n+1) × Side) ℂ :=
  ⟨fun z => fadingAuxiliaryPosterior K (fadingSideKernel μ₁ μ₂ z.1) z.1 z.2,
    measurable_from_prod_countable_right fun i =>
      (fadingAuxiliaryPosterior K (fadingSideKernel μ₁ μ₂ i) i).measurable⟩

instance (K : Kernel (Fin B) Word) [IsMarkovKernel K]
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsMarkovKernel (fadingTimedInput K μ₁ μ₂) := by
  constructor
  intro z
  exact (inferInstance : IsProbabilityMeasure
    (fadingAuxiliaryPosterior K (fadingSideKernel μ₁ μ₂ z.1) z.1 z.2))

private noncomputable def symbolMarginals (ν : Measure Word) : Kernel (Fin (n+1)) ℂ :=
  Kernel.ofFunOfCountable (fun i => ν.map (fun x => x i))

private instance (ν : Measure Word) [IsProbabilityMeasure ν] :
    IsMarkovKernel (symbolMarginals ν) := by
  constructor
  intro i
  change IsProbabilityMeasure (ν.map (fun x => x i))
  exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance

set_option maxHeartbeats 500000 in
/-- The common Borel auxiliary respects the power cap and simultaneously
preserves or increases all three normalized right sides. -/
theorem fadingTimed_bounds (π : Measure (Fin B)) [IsProbabilityMeasure π]
    (K : Kernel (Fin B) Word) [IsMarkovKernel K]
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {p : ℝ} (hp : 0 ≤ p)
    (hpower : (∑ i : Fin (n+1), ∫⁻ x, ENNReal.ofReal (‖x i‖^2) ∂(K ∘ₘ π)) ≤
      ENNReal.ofReal (((n+1 : ℕ) : ℝ)*p)) :
    let m := ((n+1 : ℕ) : ℝ≥0∞)
    let ρ := fadingUniform (n+1) ⊗ₘ fadingTimedSide π K μ₁ μ₂
    let P := fadingTimedInput K μ₁ μ₂
    let ν := P ∘ₘ ρ
    let b := fun i => fadingAuxiliaryInformation μ₂ (fadingSideJoint π K μ₁ μ₂ i)
    Integrable (fun x => ‖x‖^2) ν ∧ (∫ x, ‖x‖^2 ∂ν) ≤ p ∧
    (∑ i, b i) / m ≤ fadingAuxiliaryInformation μ₂ (ρ ⊗ₘ P) ∧
    (∑ i : Fin (n+1), jointInformation (((K ∘ₘ π).map (fun x => x i)) ⊗ₘ
        fadingReceiverKernel μ₁)) / m ≤ fadingAuxiliaryInformation μ₁ (ν.map (fun x => (x,x))) ∧
    (∑ i, (b i + fadingSideConditional π K μ₁ μ₂ μ₁ i)) / m ≤
      fadingConditionalInformation μ₁ ρ P + fadingAuxiliaryInformation μ₂ (ρ ⊗ₘ P) := by
  intro m ρ P ν b
  let X := symbolMarginals (K ∘ₘ π)
  let κ := fadingTimedSide π K μ₁ μ₂
  have hν : ν = X ∘ₘ fadingUniform (n+1) :=
    fadingTime_input κ P X (fun i => fadingAuxiliaryPosterior_input π K (fadingSideKernel μ₁ μ₂ i) i)
  have hpow : (∑ i, ∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂X i) ≤ ENNReal.ofReal (((n+1 : ℕ) : ℝ)*p) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hpower
    intro i _
    have hm : Measurable (fun z : ℂ => ENNReal.ofReal (‖z‖^2)) := by fun_prop
    have hf : Measurable (fun x : Word => x i) := measurable_pi_apply i
    exact lintegral_map hm hf
  have ht := fadingTime_power X hp hpow
  rw [← hν] at ht
  have hb : (∑ i, b i) / m ≤ fadingAuxiliaryInformation μ₂ (ρ ⊗ₘ P) :=
    fadingTime_auxiliary μ₂ κ P
  refine ⟨ht.1, ht.2, hb, ?_, ?_⟩
  · rw [hν]
    exact fadingTime_total μ₁ X
  · rw [Finset.sum_add_distrib, div_eq_mul_inv, add_mul, add_comm]
    exact add_le_add (le_of_eq (fadingTime_conditional μ₁ κ P)) hb

open Lean in
run_cmd do
  for result in #[``fadingTimed_bounds] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
