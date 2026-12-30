import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentShiftCanonical
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectedTin
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
/-- Data processing bounds the entropy loss under a linear projection by the noise entropy loss. -/
theorem projected_independent_shift_entropy {Γ : Type*} [MeasurableSpace Γ] [StandardBorelSpace Γ]
    {d r : ℕ} (μ : Measure Γ) [IsProbabilityMeasure μ]
    (ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν]
    (b : Γ → Fin d → ℝ) (hb : Measurable b)
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (hν : ∀ i, Integrable (fun x => (x i)^2) ν)
    (hT : ∀ i, Integrable (fun z => (z.2 i)^2) (conditionalTranslate (μ.prod ν) b))
    (hKν : klDiv ν (vectorGaussian (0 : Fin d → ℝ) 1) ≠ ⊤)
    (hKT : conditionalReferenceKL (conditionalTranslate (μ.prod ν) b)
      (vectorGaussian (0 : Fin d → ℝ) 1) ≠ ⊤)
    (hνp : ∀ i, Integrable (fun x => (x i)^2) (ν.map L))
    (hTp : ∀ i, Integrable (fun z => (z.2 i)^2)
      (conditionalTranslate (μ.prod (ν.map L)) (fun γ => L (b γ))))
    (hKνp : klDiv (ν.map L) (vectorGaussian (0 : Fin r → ℝ) 1) ≠ ⊤)
    (hKTp : conditionalReferenceKL (conditionalTranslate (μ.prod (ν.map L)) (fun γ => L (b γ)))
      (vectorGaussian (0 : Fin r → ℝ) 1) ≠ ⊤) :
    let T := conditionalTranslate (μ.prod ν) b
    let U := conditionalTranslate (μ.prod (ν.map L)) (fun γ => L (b γ))
    canonicalDensityEntropy volume U.snd + canonicalDensityEntropy volume ν ≤
      canonicalDensityEntropy volume T.snd + canonicalDensityEntropy volume (ν.map L) := by
  have hL : Measurable L := L.continuous_of_finiteDimensional.measurable
  haveI : IsProbabilityMeasure (ν.map L) := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  let T := conditionalTranslate (μ.prod ν) b
  let U := conditionalTranslate (μ.prod (ν.map L)) (fun γ => L (b γ))
  have hmap : Measurable (fun z : Γ × (Fin d → ℝ) => (z.1,z.2+b z.1)) := by fun_prop
  haveI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).mpr inferInstance
  have heq : T.map (Prod.map id L) = U := by
    have hp := Measure.map_prod_map μ ν measurable_id hL
    rw [Measure.map_id] at hp
    dsimp [T,U,conditionalTranslate]
    rw [Measure.map_map (measurable_id.prodMap hL) hmap, hp,
      Measure.map_map (by fun_prop) (measurable_id.prodMap hL)]
    congr 1
    funext z
    simp [Prod.map,Function.comp_def, map_add]
  have hi := independent_shift_information_canonical μ ν b hb hν hT hKν hKT
  have hip := independent_shift_information_canonical μ (ν.map L) (fun γ => L (b γ))
    (hL.comp hb) hνp hTp hKνp hKTp
  have hle := jointMutualInformation_map_le T measurable_id hL
  rw [heq] at hle
  have hfinite : jointMutualInformation T ≠ ⊤ := by
    apply ne_top_of_le_ne_top hKT
    exact jointMutualInformation_le_klDiv_prod T (vectorGaussian (0 : Fin d → ℝ) 1)
  have hreal := ENNReal.toReal_mono hfinite hle
  change (jointMutualInformation T).toReal = _ at hi
  change (jointMutualInformation U).toReal = _ at hip
  change canonicalDensityEntropy volume U.snd + canonicalDensityEntropy volume ν ≤
    canonicalDensityEntropy volume T.snd + canonicalDensityEntropy volume (ν.map L)
  linarith
open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``projected_independent_shift_entropy).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "projected_independent_shift_entropy depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
