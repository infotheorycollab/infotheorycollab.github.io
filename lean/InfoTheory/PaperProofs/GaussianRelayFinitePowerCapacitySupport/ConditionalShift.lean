import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.DirectInformation

/-! Translating an observation by an auxiliary-measurable function does not
change its conditional mutual information. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
open MimoIcConstantDof
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

private theorem shift_given (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : Ω → Γ) (y : Ω → ℝ) (hr : Measurable r) (hy : Measurable y) (b : Γ → ℝ) (hb : Measurable b)
    (hKL : conditionalReferenceKL (μ.map (fun p ↦ (r p,y p))) (gaussianReal 0 1) ≠ ⊤)
    (hi : Integrable (fun p ↦ y p ^ 2) μ)
    (hs : Integrable (fun p ↦ (y p + b (r p))^2) μ) :
    conditionalReferenceKL (μ.map (fun p ↦ (r p,y p + b (r p)))) (gaussianReal 0 1) ≠ ⊤ ∧
    observationEntropy μ r (fun p ↦ y p + b (r p)) = observationEntropy μ r y := by
  let P := μ.map (fun p ↦ (r p,y p))
  let f (p : Γ × ℝ) := (p.1,p.2 + b p.1)
  have hm := hr.prodMk hy
  have hf : Measurable f := measurable_fst.prodMk (measurable_snd.add (hb.comp measurable_fst))
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have h := conditional_unitGaussian_entropy_translate P b hb hKL
    ((integrable_map_measure (measurable_snd.pow_const 2).aestronglyMeasurable hm.aemeasurable).mpr hi)
    ((integrable_map_measure ((measurable_snd.comp hf).pow_const 2).aestronglyMeasurable hm.aemeasurable).mpr hs)
  change conditionalReferenceKL (P.map f) _ ≠ ⊤ ∧ conditionalReferenceEntropy (P.map f) _ _ = _ at h
  unfold P at h
  rw [Measure.map_map hf hm] at h
  exact h

theorem information_shift_given (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → ℝ) (r : Ω → Γ) (y : Ω → ℝ)
    (hx : Measurable x) (hr : Measurable r) (hy : Measurable y) (b : Γ → ℝ) (hb : Measurable b)
    (hKL : conditionalReferenceKL (μ.map (fun p ↦ ((r p,x p),y p))) (gaussianReal 0 1) ≠ ⊤)
    (hi : Integrable (fun p ↦ y p ^ 2) μ)
    (hs : Integrable (fun p ↦ (y p + b (r p))^2) μ) :
    conditionalMutualInformation μ x (fun p ↦ y p + b (r p)) r =
      conditionalMutualInformation μ x y r := by
  let Q := gaussianReal 0 1
  let u p := (r p,x p)
  have hu : Measurable u := hr.prodMk hx
  have hk := coarsen_conditioning μ u y hu hy Q Prod.fst measurable_fst hKL
  have h1 := shift_given μ r y hr hy b hb hk hi hs
  have h2 := shift_given μ u y hu hy (fun t ↦ b t.1) (hb.comp measurable_fst) hKL hi hs
  have hL := conditionalMutualInformation_eq_reference_entropy_difference μ x
    (fun p ↦ y p + b (r p)) r hx (hy.add (hb.comp hr)) hr Q unitGaussianCost h2.1
  have hR := conditionalMutualInformation_eq_reference_entropy_difference μ x y r hx hy hr Q
    unitGaussianCost hKL
  apply (ENNReal.toReal_eq_toReal_iff' hL.1 hR.1).mp
  rw [hL.2,hR.2]
  exact congrArg₂ (· - ·) h1.2 h2.2

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
