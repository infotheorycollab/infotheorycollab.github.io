import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TableRealization
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TableExtraction
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.PeakAchievability

/-! The three physical inequalities in real nats under the actual power budget. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {U : Type*} [MeasurableSpace U]

noncomputable def inputNats (μ ν : Measure ℂ) : ℝ :=
  (fadingAuxiliaryInformation μ (ν.map (fun x => (x,x)))).toReal

noncomputable def rowNats (μ : Measure ℂ) (ν : Measure U) (κ : Kernel U ℂ) : ℝ :=
  (fadingConditionalInformation μ ν κ).toReal

theorem physical_rates (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : CanonicalTableReceiver false μ₁) (h₂ : CanonicalTableReceiver true μ₂)
    (ν : Measure U) [IsProbabilityMeasure ν] (κ : Kernel U ℂ) [IsMarkovKernel κ]
    {P : ℝ} (hv : Integrable (fun x => ‖x‖^2) (κ ∘ₘ ν))
    (hp : (∫ x, ‖x‖^2 ∂(κ ∘ₘ ν)) ≤ P) (z : ℝ × ℝ) :
    let A := inputNats μ₁ (κ ∘ₘ ν)
    let B := inputNats μ₂ (κ ∘ₘ ν) - rowNats μ₂ ν κ
    let C := rowNats μ₁ ν κ
    0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      (fadingRatePolygon μ₁ μ₂ P ν κ z ↔
        0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.2 ≤ B ∧ z.1+z.2 ≤ A ∧ z.1+z.2 ≤ C+B) := by
  have ha := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (fading_information_log_mean hImmse μ₁ _ h₁.integrable hv h₁.mean.le)
  have hd := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (fading_information_log_mean hImmse μ₂ _ h₂.integrable hv h₂.mean.le)
  have hc := ne_top_of_le_ne_top ha (le_add_self.trans_eq (fading_information_chain μ₁ ν κ).symm)
  have hb := ne_top_of_le_ne_top hd (le_self_add.trans_eq (fading_information_chain μ₂ ν κ).symm)
  have he := ne_top_of_le_ne_top hd (le_add_self.trans_eq (fading_information_chain μ₂ ν κ).symm)
  have hr : inputNats μ₂ (κ ∘ₘ ν) - rowNats μ₂ ν κ =
      (fadingAuxiliaryInformation μ₂ (ν ⊗ₘ κ)).toReal := by
    rw [inputNats,rowNats,fading_information_chain,ENNReal.toReal_add hb he,add_sub_cancel_right]
  dsimp only
  rw [hr]
  refine ⟨ENNReal.toReal_nonneg,ENNReal.toReal_nonneg,ENNReal.toReal_nonneg,?_⟩
  rw [fadingRatePolygon,ENNReal.ofReal_le_iff_le_toReal hb,ENNReal.ofReal_le_iff_le_toReal ha,
    ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.mpr ⟨hc,hb⟩),ENNReal.toReal_add hc hb]
  exact ⟨fun ⟨x,y,_,_,_,_,h⟩ => ⟨x,y,h⟩,fun ⟨x,y,h⟩ =>
    ⟨x,y,inferInstance,inferInstance,hv,hp,h⟩⟩

open Lean in
run_cmd do
  for decl in [``inputNats,``rowNats,``physical_rates] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
