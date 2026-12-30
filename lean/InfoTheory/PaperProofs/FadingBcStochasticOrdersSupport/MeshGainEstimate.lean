import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MeshSplit
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.MeshNoisePenalty
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.TruncationNats

/-! A single gain estimate for uniformly close inputs. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private theorem mesh_residual_power (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {η : ℝ} {g : ℂ → ℂ} (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ η) :
    Integrable (fun x => ‖x‖^2) (ν.map g) ∧
      (∫ x, ‖x‖^2 ∂ν.map g) ≤ η^2 := by
  have hm : Measurable (fun x : ℂ => ‖x‖^2) := by fun_prop
  have hs (x : ℂ) : ‖g x‖^2 ≤ η^2 := pow_le_pow_left₀ (norm_nonneg _) (hb x) _
  have hin : Integrable (fun x => ‖g x‖^2) ν :=
    (integrable_const (η^2)).mono' (hm.comp hg).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hs x)
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable hg.aemeasurable).mpr hin,?_⟩
  rw [integral_map hg.aemeasurable hm.aestronglyMeasurable]
  simpa using integral_mono hin (integrable_const (η^2)) hs

theorem mesh_gain_estimate (hImmse : GuoShamaiVerduVectorIMMSE2005)
    (ν : Measure ℂ) [IsProbabilityMeasure ν] {s η : ℝ}
    (hs : 0 ≤ s) (hη : 0 < η) (hη' : η < 1) {e f : ℂ → ℂ}
    (he : Measurable e) (hf : Measurable f)
    (hi : Integrable (fun x => ‖x‖^2) (ν.map f)) (hb : ∀ x, ‖e x - f x‖ ≤ η) :
    complexGainInformationReal (ν.map e) s ≤
      complexGainInformationReal (ν.map f) s - Real.log (1-η) + Real.log (1+s*η) := by
  let g := fun x => e x - f x
  have hg : Measurable g := he.sub hf
  haveI : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  obtain ⟨hgi,hp⟩ := mesh_residual_power ν hg hb
  have h₁ := (complexGainInformation_hasDerivWithinAt hImmse _ hi
    (div_nonneg hs (sub_nonneg.mpr hη'.le))).1
  have h₂ := (complexGainInformation_hasDerivWithinAt hImmse _ hgi (div_nonneg hs hη.le)).1
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩)
    (mesh_gain_split ν hs hη hη' he hf)
  rw [ENNReal.toReal_add h₁ h₂] at h
  refine h.trans (add_le_add (mesh_noise_penalty hImmse _ hi hs hη hη') ?_)
  have hh := (complexGainInformation_regular_of_IMMSE hImmse _ hgi).bounds _ (div_nonneg hs hη.le)
  refine hh.2.1.trans (Real.log_le_log ?_ (add_le_add_right ?_ 1))
  · have hp₀ : 0 ≤ ∫ x, ‖x‖^2 ∂ν.map g := integral_nonneg fun _ => sq_nonneg _
    positivity
  · exact (mul_le_mul_of_nonneg_left hp (div_nonneg hs hη.le)).trans_eq (by field_simp)

open Lean in
run_cmd do
  let decl := ``mesh_gain_estimate
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
