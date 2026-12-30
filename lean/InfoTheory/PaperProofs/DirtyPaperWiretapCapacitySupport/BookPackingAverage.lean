import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.IdealSelectedWord
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapPackingDecoder

/-! Passing from fixed transmitted rows to the probability of book-averaged error. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- A uniform bound for each transmitted row is a bound for the experiment
that draws an independent index and book and passes the selected row through
the given physical kernel. -/
theorem bookPacking_average {M J X Y : Type*} [Fintype M] [Fintype J]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableSpace J]
    [MeasurableSingletonClass J] [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure (M × J)) [IsProbabilityMeasure ν] (μ : Measure X) [IsProbabilityMeasure μ]
    (K : Kernel X Y) [IsMarkovKernel K] (f : Y × X → ℝ) (hf : Measurable f) (t : ℝ)
    (β : ℝ≥0∞)
    (hβ : ∀ i : M × J, ((Measure.pi fun _ : M × J => μ) ⊗ₘ
      K.comap (Function.eval i) (measurable_pi_apply i)).map Prod.swap
        {p | packingDecoder f t p ≠ some i.1} ≤ β) :
    ((ν.prod (Measure.pi fun _ : M × J => μ)) ⊗ₘ K.comap _ measurable_selectedWord)
      {p | packingDecoder f t (p.2,p.1.2) ≠ some p.1.1.1} ≤ β := by
  let Book := M × J → X
  let bookLaw : Measure Book := Measure.pi fun _ => μ
  let S : Set (((M × J) × Book) × Y) :=
    {p | packingDecoder f t (p.2,p.1.2) ≠ some p.1.1.1}
  letI : MeasurableSpace (Option M) := ⊤
  letI : MeasurableSingletonClass (Option M) := ⟨fun _ => trivial⟩
  have hd := packingDecoder_measurable (M := M) (J := J) hf t
  have he : MeasurableSet S :=
    (measurableSet_eq_fun (hd.comp (by fun_prop))
      ((measurable_of_countable (some : M → Option M)).comp (by fun_prop))).compl
  change ((ν.prod bookLaw) ⊗ₘ K.comap _ measurable_selectedWord) S ≤ β
  rw [Measure.compProd_apply he, lintegral_prod _ (Kernel.measurable_kernel_prodMk_left he).aemeasurable]
  have hConst : (∫⁻ _ : M × J, β ∂ν) = β := by simp
  rw [← hConst]
  apply lintegral_mono
  intro i
  let R : Set (Y × Book) := {p | packingDecoder f t p ≠ some i.1}
  have hr : MeasurableSet R := (hd (measurableSet_singleton _)).compl
  have h := hβ i
  rw [Measure.map_apply measurable_swap hr, Measure.compProd_apply (measurable_swap hr)] at h
  exact h

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``bookPacking_average
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "bookPacking_average depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
