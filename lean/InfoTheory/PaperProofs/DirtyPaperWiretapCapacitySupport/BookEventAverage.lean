import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Finite event probabilities are integrable over the iid book ensemble. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- Integrating the fixed-book probability of a measurable event gives its
probability in the independent book-and-index experiment. -/
theorem bookEvent_average {I C Y : Type*} [MeasurableSpace I] [MeasurableSpace C]
    [MeasurableSpace Y] (ν : Measure I) [IsProbabilityMeasure ν]
    (W : Measure C) [IsProbabilityMeasure W]
    (K : Kernel (I × C) Y) [IsMarkovKernel K] {s : Set ((I × C) × Y)} (hs : MeasurableSet s) :
    let event := fun c : C => (ν ⊗ₘ K.comap (fun i => (i,c)) measurable_prodMk_right).real
      {p | ((p.1,c),p.2) ∈ s}
    Integrable event W ∧ (∫ c, event c ∂W) = ((ν.prod W) ⊗ₘ K).real s := by
  intro event
  let q := fun p : I × C => K p (Prod.mk p ⁻¹' s)
  have hq : Measurable q := Kernel.measurable_kernel_prodMk_left hs
  let f := fun c : C => ∫⁻ i, q (i,c) ∂ν
  have hf : Measurable f := hq.lintegral_prod_left'
  have he (c : C) : event c = (f c).toReal := by
    have hm : Measurable (fun p : I × Y => ((p.1,c),p.2)) := by fun_prop
    change ((ν ⊗ₘ K.comap (fun i => (i,c)) measurable_prodMk_right)
      ((fun p : I × Y => ((p.1,c),p.2)) ⁻¹' s)).toReal = _
    rw [Measure.compProd_apply (hm hs)]
    rfl
  have hf₁ (c : C) : f c ≤ 1 := by
    change (∫⁻ i, q (i,c) ∂ν) ≤ 1
    exact (lintegral_mono (fun i => prob_le_one (μ := K (i,c)))).trans
      (by simp)
  rw [show event = (fun c => (f c).toReal) from funext he]
  refine ⟨?_, ?_⟩
  · refine (integrable_const (1:ℝ)).mono' ?_ (Eventually.of_forall fun c => ?_)
    · exact hf.ennreal_toReal.aestronglyMeasurable
    · rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top (hf₁ c)).trans_eq ENNReal.toReal_one
  · rw [integral_toReal hf.aemeasurable (Eventually.of_forall fun c =>
      (hf₁ c).trans_lt ENNReal.one_lt_top), measureReal_def, Measure.compProd_apply hs]
    congr 1
    exact (lintegral_prod_symm q hq.aemeasurable).symm

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``bookEvent_average
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "bookEvent_average depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
