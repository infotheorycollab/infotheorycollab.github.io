import InfoTheory.PaperProofs.MimoIcConstantDofSupport.BlockPowerEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalShiftBound
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
/-- Conditional translation shifts the signal density in inverse coordinates. -/
theorem conditionalTranslate_signal_density {Γ : Type*} [MeasurableSpace Γ] {d : ℕ}
    (μ : Measure Γ) [IsProbabilityMeasure μ]
    (σ : Measure (Fin d → ℝ)) [IsProbabilityMeasure σ]
    (b : Γ → Fin d → ℝ) (hb : Measurable b)
    (g : (Fin d → ℝ) → ℝ) (hg : Measurable g)
    (hσ : σ = volume.withDensity (fun x => ENNReal.ofReal (g x))) :
    conditionalTranslate (μ.prod σ) b = (μ.prod volume).withDensity
      (fun z => ENNReal.ofReal (g (z.2 - b z.1))) := by
  let e : (Γ × (Fin d → ℝ)) ≃ᵐ (Γ × (Fin d → ℝ)) :=
    { toFun := fun z => (z.1,z.2+b z.1)
      invFun := fun z => (z.1,z.2-b z.1)
      left_inv := by intro z; simp
      right_inv := by intro z; simp
      measurable_toFun := by
        change Measurable (fun z : Γ × (Fin d → ℝ) => (z.1,z.2+b z.1))
        fun_prop
      measurable_invFun := by
        change Measurable (fun z : Γ × (Fin d → ℝ) => (z.1,z.2-b z.1))
        fun_prop }
  have hp : μ.prod σ = (μ.prod volume).withDensity (fun z => ENNReal.ofReal (g z.2)) := by
    rw [hσ]
    change μ.prod (volume.withDensity (ENNReal.ofReal ∘ g)) = _
    exact prod_withDensity_right (ENNReal.measurable_ofReal.comp hg)
  have h := map_density_equiv (μ.prod volume) (μ.prod σ) (fun z => g z.2)
    (hg.comp measurable_snd) hp e
  have he : (μ.prod (volume : Measure (Fin d → ℝ))).map e = μ.prod volume :=
    map_conditional_shift_prod μ b hb
  rw [he] at h
  exact h
open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``conditionalTranslate_signal_density).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "conditionalTranslate_signal_density depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
