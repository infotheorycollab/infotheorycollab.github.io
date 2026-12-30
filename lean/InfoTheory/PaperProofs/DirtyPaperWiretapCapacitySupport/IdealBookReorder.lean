import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianIdealBookState

/-! The independent-index description of the fixed-book ideal experiment. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

variable {M J : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J] {n : ℕ}

private abbrev V (n : ℕ) := Fin n → ℝ

/-- Retain the state, but put the message and the selected index first. -/
def bookStateIndexEquiv : ((M × V n) × J) ≃ᵐ ((M × J) × V n) :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl M).prodCongr (MeasurableEquiv.prodComm :
      (V n × J) ≃ᵐ (J × V n))).trans MeasurableEquiv.prodAssoc.symm)

/-- The ideal fixed-book experiment draws its message and index independently,
then draws the normalized Gaussian state conditional on the selected word. -/
theorem idealBookState_reorder (U : Measure M) [IsProbabilityMeasure U]
    (ν : Measure J) [IsProbabilityMeasure ν] (d : ℝ) (v : NNReal) (w : M × J → V n) :
    ((U ⊗ₘ idealBookStateKernel ν d v w).map MeasurableEquiv.prodAssoc.symm).map
      bookStateIndexEquiv =
      (U.prod ν) ⊗ₘ (gaussianAffineRows d v).comap w (measurable_of_countable w) := by
  let e : M × (V n × J) → (M × J) × V n := fun p => ((p.1,p.2.2),p.2.1)
  have he : Measurable e := by unfold e; fun_prop
  let K := (gaussianAffineRows d v).comap w (measurable_of_countable w)
  rw [Measure.map_map bookStateIndexEquiv.measurable MeasurableEquiv.prodAssoc.symm.measurable]
  change (U ⊗ₘ idealBookStateKernel ν d v w).map e = (U.prod ν) ⊗ₘ K
  ext s hs
  rw [Measure.map_apply he hs, Measure.compProd_apply (he hs), Measure.compProd_apply hs,
    lintegral_prod _ (Kernel.measurable_kernel_prodMk_left (κ := K) hs).aemeasurable]
  apply lintegral_congr
  intro m
  have hm : Measurable (fun p : J × V n => ((m,p.1),p.2)) := by fun_prop
  have hswap : Prod.swap ⁻¹' (Prod.mk m ⁻¹' (e ⁻¹' s)) =
      (fun p : J × V n => ((m,p.1),p.2)) ⁻¹' s := rfl
  change ((ν ⊗ₘ (gaussianAffineRows d v).comap (fun j => w (m,j))
      (measurable_of_countable _)).map Prod.swap) (Prod.mk m ⁻¹' (e ⁻¹' s)) = _
  rw [Measure.map_apply measurable_swap (measurable_prodMk_left (he hs)), hswap,
    Measure.compProd_apply (hm hs)]
  rfl

open Lean in
run_cmd do
  for decl in #[``bookStateIndexEquiv, ``idealBookState_reorder] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
