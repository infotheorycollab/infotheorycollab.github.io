import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MeshCardinality

/-! Lemma 3(3). The new auxiliary preserves the true channel informations,
including the auxiliary information, and the entire power-feasible input law. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private theorem mesh_preservation_exact {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (hi : Integrable id (μ.map (fun g => ‖g‖^2)))
    (ν : Measure U) [IsProbabilityMeasure ν] (κ : Kernel U ℂ) [IsMarkovKernel κ]
    (ρ : Measure V) [IsProbabilityMeasure ρ] (R : Kernel V ℂ) [IsMarkovKernel R]
    (hv : Integrable (fun x => ‖x‖^2) (κ ∘ₘ ν))
    (hm : R ∘ₘ ρ = κ ∘ₘ ν)
    (he : (fadingConditionalInformation μ ρ R).toReal = (fadingConditionalInformation μ ν κ).toReal) :
    fadingConditionalInformation μ ρ R = fadingConditionalInformation μ ν κ ∧
      fadingAuxiliaryInformation μ (ρ ⊗ₘ R) = fadingAuxiliaryInformation μ (ν ⊗ₘ κ) := by
  have h := fading_information_chain μ ρ R
  rw [hm] at h
  have h' := fading_information_chain μ ν κ
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (fading_information_log_mean hImmse μ _ hi hv le_rfl)
  have h₁ := ne_top_of_le_ne_top hf (le_add_self.trans_eq h.symm)
  have h₂ := ne_top_of_le_ne_top hf (le_add_self.trans_eq h'.symm)
  have hc := congrArg ENNReal.ofReal he
  rw [ENNReal.ofReal_toReal h₁,ENNReal.ofReal_toReal h₂] at hc
  rw [hc] at h
  exact ⟨hc,(ENNReal.add_left_inj h₂).mp (h.symm.trans h')⟩

theorem fading_mesh_cardinality {U : Type*} [MeasurableSpace U]
    (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hi₁ : Integrable id (μ₁.map (fun g => ‖g‖^2)))
    (hi₂ : Integrable id (μ₂.map (fun g => ‖g‖^2)))
    (ν : Measure U) [IsProbabilityMeasure ν] (κ : Kernel U ℂ) [IsMarkovKernel κ]
    (M : Finset ℂ) {L : ℝ} (hL : ∀ i : M, ‖(i:ℂ)‖ ≤ L)
    (hs : ∀ᵐ x ∂(κ ∘ₘ ν), x ∈ M) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : MeasurableSpace ι) (_ : MeasurableSingletonClass ι),
      Fintype.card ι ≤ M.card + 1 ∧
      ∃ (ρ : Measure ι) (R : Kernel ι ℂ), IsProbabilityMeasure ρ ∧ IsMarkovKernel R ∧
        R ∘ₘ ρ = κ ∘ₘ ν ∧
        fadingConditionalInformation μ₁ ρ R = fadingConditionalInformation μ₁ ν κ ∧
        fadingConditionalInformation μ₂ ρ R = fadingConditionalInformation μ₂ ν κ ∧
        fadingAuxiliaryInformation μ₂ (ρ ⊗ₘ R) = fadingAuxiliaryInformation μ₂ (ν ⊗ₘ κ) := by
  obtain ⟨ι,hι,m,hσ,hn,ρ,R,hρ,hR,hm,h₁,h₂⟩ :=
    fading_mesh_cardinality_nats hImmse μ₁ μ₂ hi₁ hi₂ ν κ M hL hs
  obtain ⟨hp,he⟩ := fadingFiniteLaw_recover M _ hs
  have hv := (fadingFiniteLaw_power M hp hL).1
  rw [he] at hv
  exact ⟨ι,hι,m,hσ,hn,ρ,R,hρ,hR,hm,
    (mesh_preservation_exact hImmse μ₁ hi₁ ν κ ρ R hv hm h₁).1,
    mesh_preservation_exact hImmse μ₂ hi₂ ν κ ρ R hv hm h₂⟩

open Lean in
run_cmd do
  let decl := ``fading_mesh_cardinality
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
