import InfoTheory.PaperProofs.MimoIcConstantDofSupport.SignalDensityLog
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalShiftBound
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
/-- A conditioning-dependent translation preserves integrability of the
signal log density when evaluated in inverse-shifted coordinates. -/
theorem shifted_signal_log_integrable {Γ : Type*} [MeasurableSpace Γ] {d : ℕ}
    (μ : Measure Γ) [IsProbabilityMeasure μ]
    (σ : Measure (Fin d → ℝ)) [IsProbabilityMeasure σ]
    (b : Γ → Fin d → ℝ) (hb : Measurable b)
    (g : (Fin d → ℝ) → ℝ) (hg : Measurable g)
    (hlog : Integrable (fun x => Real.log (g x)) σ) :
    Integrable (fun z => Real.log (g (z.2 - b z.1))) (conditionalTranslate (μ.prod σ) b) := by
  have hf : Measurable (fun z : Γ × (Fin d → ℝ) => (z.1,z.2+b z.1)) := by fun_prop
  have hi : Integrable (fun z : Γ × (Fin d → ℝ) => Real.log (g z.2)) (μ.prod σ) := hlog.comp_snd μ
  unfold conditionalTranslate
  apply (integrable_map_measure (show AEStronglyMeasurable (fun z : Γ × (Fin d → ℝ) => Real.log (g (z.2-b z.1))) _ from
    (show Measurable (fun z : Γ × (Fin d → ℝ) => Real.log (g (z.2-b z.1))) by fun_prop).aestronglyMeasurable) hf.aemeasurable).2
  simpa [Function.comp_def] using hi
open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``shifted_signal_log_integrable).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "shifted_signal_log_integrable depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
