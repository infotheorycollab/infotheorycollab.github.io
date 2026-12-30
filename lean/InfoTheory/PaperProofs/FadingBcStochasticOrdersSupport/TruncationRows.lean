import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FiniteMesh
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.FlashMeasures
import Mathlib.Probability.ConditionalProbability

/-! The original input and its truncation are mixtures with the same flag
and the same non-tail row. Null events use the deterministic zero input. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Classical

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private noncomputable def flagRow (ν : Measure ℂ) (s : Set ℂ) : Measure ℂ :=
  if ν s = 0 then Measure.dirac 0 else (ν s)⁻¹ • ν.restrict s

private theorem flagRow_probability (ν : Measure ℂ) [IsProbabilityMeasure ν] (s : Set ℂ) :
    IsProbabilityMeasure (flagRow ν s) := by
  unfold flagRow
  split_ifs with h
  · infer_instance
  · exact cond_isProbabilityMeasure h

private theorem flagRow_scale (ν : Measure ℂ) [IsProbabilityMeasure ν] (s : Set ℂ) :
    ν s • flagRow ν s = ν.restrict s := by
  unfold flagRow
  split_ifs with h
  · rw [h,zero_smul,Measure.restrict_eq_zero.mpr h]
  · rw [smul_smul,ENNReal.mul_inv_cancel h (measure_ne_top ν s),one_smul]

private theorem flagRow_integrable (ν : Measure ℂ)
    (hi : Integrable (fun z => ‖z‖^2) ν) (s : Set ℂ) :
    Integrable (fun z => ‖z‖^2) (flagRow ν s) := by
  unfold flagRow
  split_ifs with h
  · exact integrable_dirac (by simp)
  · exact hi.restrict.smul_measure (ENNReal.inv_ne_top.mpr h)

private theorem binary_rows (ν₀ ν₁ : Measure ℂ) [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure ν₁] (p : ℝ) :
    ∃ κ : Kernel Bool ℂ, IsMarkovKernel κ ∧ κ false = ν₀ ∧ κ true = ν₁ ∧
      κ ∘ₘ flashBinaryLaw p = ENNReal.ofReal (1-p) • ν₀ + ENNReal.ofReal p • ν₁ := by
  let κ : Kernel Bool ℂ := ⟨fun b => if b then ν₁ else ν₀, measurable_of_countable _⟩
  have hκ : IsMarkovKernel κ := by
    constructor
    intro b
    cases b
    · exact (inferInstance : IsProbabilityMeasure ν₀)
    · exact (inferInstance : IsProbabilityMeasure ν₁)
  refine ⟨κ,hκ,rfl,rfl,?_⟩
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable,flashBinaryLaw_lintegral,add_apply,
    smul_apply,smul_apply]
  rfl

theorem fadingTruncate_rows (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z => ‖z‖^2) ν) (L : ℝ) :
    let p := ν.real {x | L < ‖x‖}
    ∃ κ ρ : Kernel Bool ℂ, IsMarkovKernel κ ∧ IsMarkovKernel ρ ∧
      κ ∘ₘ flashBinaryLaw p = ν ∧ ρ ∘ₘ flashBinaryLaw p = ν.map (fadingTruncate L) ∧
      κ false = ρ false ∧ ρ true = Measure.dirac 0 ∧
      Integrable (fun z => ‖z‖^2) (κ true) ∧
      p * (∫ z, ‖z‖^2 ∂κ true) ≤ ∫ z, ‖z‖^2 ∂ν := by
  let s := {x : ℂ | L < ‖x‖}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (by fun_prop)
  let p := ν.real s
  have hp : ENNReal.ofReal p = ν s := ofReal_measureReal (measure_ne_top ν s)
  have hc : ENNReal.ofReal (1-p) = ν sᶜ := by
    have he := measureReal_compl (μ := ν) hs
    rw [probReal_univ] at he
    rw [show 1-p = ν.real sᶜ from he.symm,ofReal_measureReal (measure_ne_top ν _)]
  haveI := flagRow_probability ν sᶜ
  haveI := flagRow_probability ν s
  obtain ⟨κ,hκ,hκ₀,hκ₁,hx⟩ := binary_rows (flagRow ν sᶜ) (flagRow ν s) p
  obtain ⟨ρ,hρ,hρ₀,hρ₁,hy⟩ := binary_rows (flagRow ν sᶜ) (Measure.dirac 0) p
  rw [hc,hp,flagRow_scale,flagRow_scale,add_comm,Measure.restrict_add_restrict_compl hs] at hx
  have he : (ν.restrict sᶜ).map (fadingTruncate L) = ν.restrict sᶜ := by
    exact (Measure.map_congr (show fadingTruncate L =ᵐ[ν.restrict sᶜ] id by
      filter_upwards [ae_restrict_mem hs.compl] with z hz
      exact if_pos (le_of_not_gt hz))).trans Measure.map_id
  have ht : (ν.restrict s).map (fadingTruncate L) = ν s • Measure.dirac 0 := by
    have heq : fadingTruncate L =ᵐ[ν.restrict s] (fun _ => 0) := by
      filter_upwards [ae_restrict_mem hs] with z hz
      exact if_neg (not_le.mpr hz)
    rw [Measure.map_congr heq,Measure.map_const,Measure.restrict_apply_univ]
  rw [hc,hp,flagRow_scale,← he,← ht,← Measure.map_add _ _ (fadingTruncate_measurable L),
    add_comm,Measure.restrict_add_restrict_compl hs] at hy
  refine ⟨κ,ρ,hκ,hρ,hx,hy,hκ₀.trans hρ₀.symm,hρ₁,?_,?_⟩
  · rw [hκ₁]
    exact flagRow_integrable ν hi s
  · rw [hκ₁]
    have h := integral_mono_measure (f := fun z : ℂ => ‖z‖^2)
      (Measure.restrict_le_self (μ := ν) (s := s)) (ae_of_all _ fun _ => sq_nonneg _) hi
    rw [← flagRow_scale ν s, integral_smul_measure, smul_eq_mul] at h
    exact h

open Lean in
run_cmd do
  let decl := ``fadingTruncate_rows
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
