import InfoTheory.PaperProofs.MimoIcConstantDofSupport.IndependentNoiseEntropy

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

/-- Entropy cannot decrease when an independent noise is added in any
additive coordinates measurably equivalent to finite real coordinates. -/
theorem equiv_independent_noise_entropy_ge {Γ E : Type*} [MeasurableSpace Γ] [StandardBorelSpace Γ]
    [MeasurableSpace E] [Add E] {d : ℕ}
    (e : (Fin d → ℝ) ≃ᵐ E) (hadd : Measurable (fun z : E × E => z.1 + z.2))
    (headd : ∀ x y : E, e.symm (x+y) = e.symm x + e.symm y)
    (μ : Measure Γ) [IsProbabilityMeasure μ] (ν : Measure E) [IsProbabilityMeasure ν]
    (b : Γ → E) (hb : Measurable b)
    (hν : ∀ i, Integrable (fun x => (x i)^2) (ν.map e.symm))
    (hT : ∀ i, Integrable (fun z => (z.2 i)^2)
      (((μ.prod ν).map (fun z => (z.1,z.2+b z.1))).map (Prod.map id e.symm)))
    (hKν : klDiv (ν.map e.symm) (vectorGaussian (0 : Fin d → ℝ) 1) ≠ ⊤)
    (hKT : conditionalReferenceKL
      (((μ.prod ν).map (fun z => (z.1,z.2+b z.1))).map (Prod.map id e.symm))
      (vectorGaussian (0 : Fin d → ℝ) 1) ≠ ⊤) :
    canonicalDensityEntropy (volume.map e) ν ≤
      canonicalDensityEntropy (volume.map e) (((μ.prod ν).map (fun z => (z.1,z.2+b z.1))).snd) := by
  let T := (μ.prod ν).map (fun z => (z.1,z.2+b z.1))
  let V := ν.map e.symm
  let U := T.map (Prod.map id e.symm)
  have hmap : Measurable (fun z : Γ × E => (z.1,z.2+b z.1)) :=
    measurable_fst.prodMk (hadd.comp (measurable_snd.prodMk (hb.comp measurable_fst)))
  haveI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hmap.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure V := (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure U := (Measure.isProbabilityMeasure_map_iff
    (measurable_id.prodMap e.symm.measurable).aemeasurable).mpr inferInstance
  have heq : U = conditionalTranslate (μ.prod V) (fun γ => e.symm (b γ)) := by
    have hp := Measure.map_prod_map μ ν measurable_id e.symm.measurable
    rw [Measure.map_id] at hp
    dsimp [U,T,V,conditionalTranslate]
    rw [Measure.map_map (measurable_id.prodMap e.symm.measurable) hmap, hp,
      Measure.map_map (by fun_prop) (measurable_id.prodMap e.symm.measurable)]
    congr 1
    funext z
    simp [Prod.map,Function.comp_def,headd]
  have hi := independent_shift_information_canonical μ V (fun γ => e.symm (b γ))
    (e.symm.measurable.comp hb) hν (by rw [← heq]; exact hT) hKν (by rw [← heq]; exact hKT)
  rw [← heq] at hi
  have hn : 0 ≤ (jointMutualInformation U).toReal := ENNReal.toReal_nonneg
  have hs : U.snd = T.snd.map e.symm := by
    dsimp [U]
    rw [Measure.snd, Measure.map_map measurable_snd (measurable_id.prodMap e.symm.measurable),
      Measure.snd, Measure.map_map e.symm.measurable measurable_snd]
    rfl
  have hv : V.map e = ν := by dsimp [V]; rw [Measure.map_map e.measurable e.symm.measurable]; simp
  have ht : U.snd.map e = T.snd := by rw [hs,Measure.map_map e.measurable e.symm.measurable]; simp
  have hcν := canonicalDensityEntropy_map_equiv (volume : Measure (Fin d → ℝ)) V e
  have hcT := canonicalDensityEntropy_map_equiv (volume : Measure (Fin d → ℝ)) U.snd e
  rw [hv] at hcν
  rw [ht] at hcT
  rw [hcν,hcT]
  linarith [hi,hn]

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``equiv_independent_noise_entropy_ge).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "equiv_independent_noise_entropy_ge depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
