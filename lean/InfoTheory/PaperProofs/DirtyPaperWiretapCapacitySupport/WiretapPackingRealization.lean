import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapIdealPacking
import Mathlib.Probability.Kernel.Composition.WithDensity

/-! The physical conditional-output experiment is the ideal packing law. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {U V I : Type*} [MeasurableSpace U] [MeasurableSpace V] [Fintype I]

/-- Generating the observation from the chosen codeword's conditional law
gives exactly the density-tilted product law used by the packing bound. -/
theorem idealPackingLaw_of_kernel (μ : Measure U) [IsProbabilityMeasure μ]
    (ν : Measure V) [IsProbabilityMeasure ν] (K : Kernel U V) [IsMarkovKernel K]
    {f : V × U → ℝ} (hf : Measurable f)
    (hK : ∀ x, K x = ν.withDensity (fun y => ENNReal.ofReal (exp (f (y,x)))))
    (i : I) :
    ((Measure.pi fun _ : I => μ) ⊗ₘ K.comap (Function.eval i) (measurable_pi_apply i)).map
      Prod.swap = idealPackingLaw μ ν f i := by
  let β := Measure.pi fun _ : I => μ
  let L := fun (w : I → U) (y : V) => ENNReal.ofReal (exp (f (y,w i)))
  have hL : Measurable (Function.uncurry L) :=
    hf.exp.ennreal_ofReal.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
  have he : K.comap (Function.eval i) (measurable_pi_apply i) =
      (Kernel.const (I → U) ν).withDensity L := by
    ext1 w
    rw [Kernel.comap_apply, Kernel.withDensity_apply _ hL, Kernel.const_apply]
    exact hK (w i)
  letI : IsMarkovKernel ((Kernel.const (I → U) ν).withDensity L) := he ▸ inferInstance
  have h := Measure.compProd_withDensity (μ := β) (κ := Kernel.const (I → U) ν) hL
  rw [Measure.compProd_const] at h
  change ((β ⊗ₘ K.comap (Function.eval i) (measurable_pi_apply i)).map Prod.swap) = _
  rw [he, h]
  ext s hs
  rw [Measure.map_apply measurable_swap hs, withDensity_apply _ (measurable_swap hs),
    idealPackingLaw, withDensity_apply _ hs]
  have hF : Measurable (fun p : V × (I → U) => ENNReal.ofReal (exp (f (p.1,p.2 i)))) :=
    hf.exp.ennreal_ofReal.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  exact (Measure.measurePreserving_swap (μ := β) (ν := ν)).setLIntegral_comp_preimage hs hF

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``idealPackingLaw_of_kernel
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "idealPackingLaw_of_kernel depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
