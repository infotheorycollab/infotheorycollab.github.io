import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Exact total variation transfer for the shared posterior kernel. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

private theorem compProd_restrict_input (μ : Measure A) [IsFiniteMeasure μ]
    (K : Kernel A B) [IsMarkovKernel K] {s : Set A} (hs : MeasurableSet s) :
    (μ ⊗ₘ K).restrict (Prod.fst ⁻¹' s) = (μ.restrict s) ⊗ₘ K := by
  ext t ht
  rw [Measure.restrict_apply ht, Measure.compProd_apply (ht.inter (measurable_fst hs)),
    Measure.compProd_apply ht, ← lintegral_indicator hs]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ s
  · rw [indicator_of_mem ha, show Prod.mk a ⁻¹' (t ∩ Prod.fst ⁻¹' s) = Prod.mk a ⁻¹' t by
      ext b; simp [ha]]
  · rw [indicator_of_notMem ha, show Prod.mk a ⁻¹' (t ∩ Prod.fst ⁻¹' s) = ∅ by
      ext b; simp [ha], measure_empty]

private theorem compProd_le_input {μ ν : Measure A} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : Kernel A B) [IsMarkovKernel K] (h : μ ≤ ν) : μ ⊗ₘ K ≤ ν ⊗ₘ K := by
  apply Measure.le_iff.mpr
  intro t ht
  rw [Measure.compProd_apply ht, Measure.compProd_apply ht]
  exact lintegral_mono' h le_rfl

/-- Appending the same conditional kernel and retaining its input preserves
total variation exactly, as in the ideal-to-intermediate law identity. -/
theorem tvDist_common_conditional_kernel (P Q : Measure A) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (K : Kernel A B) [IsMarkovKernel K] : tvDist (P ⊗ₘ K) (Q ⊗ₘ K) = tvDist P Q := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition P Q
  let t : Set (A × B) := Prod.fst ⁻¹' s
  have ht : IsHahnDecomposition (P ⊗ₘ K) (Q ⊗ₘ K) t := by
    refine ⟨measurable_fst hs.measurableSet, ?_, ?_⟩
    · dsimp only [t]
      rw [compProd_restrict_input P K hs.measurableSet, compProd_restrict_input Q K hs.measurableSet]
      exact compProd_le_input K hs.le_on
    · change (Q ⊗ₘ K).restrict (Prod.fst ⁻¹' sᶜ) ≤ (P ⊗ₘ K).restrict (Prod.fst ⁻¹' sᶜ)
      rw [compProd_restrict_input Q K hs.measurableSet.compl,
        compProd_restrict_input P K hs.measurableSet.compl]
      exact compProd_le_input K hs.ge_on_compl
  have hmass (μ : Measure A) [IsFiniteMeasure μ] {u : Set A} (hu : MeasurableSet u) :
      (μ ⊗ₘ K).real (Prod.fst ⁻¹' u) = μ.real u := by
    rw [measureReal_def, ← Measure.fst_apply hu, Measure.fst_compProd]
    rfl
  rw [ht.tvDist_eq, hs.tvDist_eq]
  change (Q ⊗ₘ K).real (Prod.fst ⁻¹' s) - (P ⊗ₘ K).real (Prod.fst ⁻¹' s) +
    ((P ⊗ₘ K).real (Prod.fst ⁻¹' sᶜ) - (Q ⊗ₘ K).real (Prod.fst ⁻¹' sᶜ)) = _
  rw [hmass Q hs.measurableSet, hmass P hs.measurableSet,
    hmass P hs.measurableSet.compl, hmass Q hs.measurableSet.compl]

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``tvDist_common_conditional_kernel
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "tvDist_common_conditional_kernel depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
