import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapKernelTV

/-! Averaging total variation over the message in Lemma 7, Step 2. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {M Y : Type*} [MeasurableSpace M] [MeasurableSpace Y]
  [Fintype M] [MeasurableSingletonClass M]

private theorem compProd_real_fintype (U : Measure M) [IsProbabilityMeasure U]
    (K : Kernel M Y) [IsMarkovKernel K] {s : Set (M × Y)} (hs : MeasurableSet s) :
    (U ⊗ₘ K).real s = ∑ m, (U {m}).toReal * (K m).real (Prod.mk m ⁻¹' s) := by
  rw [measureReal_def, Measure.compProd_apply hs, lintegral_fintype, ENNReal.toReal_sum]
  · simp only [measureReal_def, ENNReal.toReal_mul, mul_comm]
  · exact fun m _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

private theorem sectionHahn_le (U : Measure M) [IsProbabilityMeasure U]
    (K L : Kernel M Y) [IsMarkovKernel K] [IsMarkovKernel L]
    {s : Set (M × Y)} (hs : MeasurableSet s)
    (h : ∀ m, (K m).restrict (Prod.mk m ⁻¹' s) ≤ (L m).restrict (Prod.mk m ⁻¹' s)) :
    (U ⊗ₘ K).restrict s ≤ (U ⊗ₘ L).restrict s := by
  refine Measure.le_iff.mpr fun a ha => ?_
  rw [Measure.restrict_apply ha, Measure.restrict_apply ha,
    Measure.compProd_apply (ha.inter hs), Measure.compProd_apply (ha.inter hs)]
  refine lintegral_mono fun m => ?_
  have hm := Measure.le_iff.mp (h m) (Prod.mk m ⁻¹' a) (measurable_prodMk_left ha)
  simpa only [Measure.restrict_apply (measurable_prodMk_left ha), preimage_inter] using hm

/-- Keeping the finite message label makes the joint distance exactly the
message-weighted average of the conditional distances. -/
theorem tvDist_same_message (U : Measure M) [IsProbabilityMeasure U]
    (K L : Kernel M Y) [IsMarkovKernel K] [IsMarkovKernel L] :
    tvDist (U ⊗ₘ K) (U ⊗ₘ L) = ∑ m, (U {m}).toReal * tvDist (K m) (L m) := by
  classical
  choose S hS using fun m => exists_isHahnDecomposition (K m) (L m)
  let T : Set (M × Y) := ⋃ m, {m} ×ˢ S m
  have ht : MeasurableSet T := MeasurableSet.iUnion fun m =>
    (measurableSet_singleton m).prod (hS m).measurableSet
  have hsec (m : M) : Prod.mk m ⁻¹' T = S m := by
    ext y
    simp [T]
  have hsecc (m : M) : Prod.mk m ⁻¹' Tᶜ = (S m)ᶜ := by
    rw [preimage_compl, hsec]
  have hH : IsHahnDecomposition (U ⊗ₘ K) (U ⊗ₘ L) T := by
    refine ⟨ht, sectionHahn_le U K L ht fun m => ?_,
      sectionHahn_le U L K ht.compl fun m => ?_⟩
    · rw [hsec]
      exact (hS m).le_on
    · rw [hsecc]
      exact (hS m).ge_on_compl
  rw [hH.tvDist_eq, compProd_real_fintype U L ht, compProd_real_fintype U K ht,
    compProd_real_fintype U K ht.compl, compProd_real_fintype U L ht.compl,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [hsec, hsecc, (hS m).tvDist_eq]
  ring

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``tvDist_same_message
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "tvDist_same_message depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
