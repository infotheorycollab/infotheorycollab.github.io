import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianIdealBookState
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.IdealBinObservation

/-! The ideal book's message-output law has exactly the covered bin rows. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ

/-- In a fixed ideal book the conditional output of each message is the
soft-covering mixture for its actual uniform bin. -/
theorem idealMessageObservation_covered {M N Y : Type*} [Fintype M] [MeasurableSpace M]
    [MeasurableSingletonClass M] [MeasurableSpace N] [MeasurableSpace Y] {n m : ℕ}
    (hm : 0 < m) (U : Measure M) [IsProbabilityMeasure U]
    (ν : Measure (Fin m)) [IsProbabilityMeasure ν] (hν : ∀ i, ν {i} = (m : ℝ≥0∞)⁻¹)
    (d : ℝ) (v : NNReal) (σ : Measure N) [IsProbabilityMeasure σ]
    {f : (V n × V n) × N → Y} (hf : Measurable f) (N₀ : Measure Y)
    (L : Y × V n → ℝ) (hL : Measurable L) (hL₀ : ∀ y x, 0 ≤ L (y,x))
    (hrow : ∀ x, conditionalNoiseKernel (gaussianAffineRows d v) σ f x =
      N₀.withDensity (fun y => ENNReal.ofReal (L (y,x))))
    (w : M × Fin m → V n) :
    let ideal := (U ⊗ₘ idealBookStateKernel ν d v w).map MeasurableEquiv.prodAssoc.symm
    let observe := fun p : (((M × V n) × Fin m) × N) =>
      (p.1.1.1,f ((w (p.1.1.1,p.1.2),p.1.1.2),p.2))
    ∃ K : Kernel M Y, IsMarkovKernel K ∧ (ideal.prod σ).map observe = U ⊗ₘ K ∧
      ∀ j, K j = coveredOutput N₀ L (fun i => w (j,i)) := by
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  intro ideal observe
  let state := idealBookStateKernel ν d v w
  let g := fun p : (M × (V n × Fin m)) × N => f ((w (p.1.1,p.1.2.2),p.1.2.1),p.2)
  have hg : Measurable g := hf.comp
    ((((measurable_of_countable w).comp (by fun_prop)).prodMk (by fun_prop)).prodMk (by fun_prop))
  let K := conditionalNoiseKernel state σ g
  have hK : IsMarkovKernel K := conditionalNoiseKernel_markov state σ hg
  refine ⟨K,hK,?_,?_⟩
  · have h := Measure.map_prod_map (U ⊗ₘ state) σ MeasurableEquiv.prodAssoc.symm.measurable
      (measurable_id : Measurable (id : N → N))
    rw [Measure.map_id] at h
    have hObs : Measurable observe :=
      ((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk (hf.comp
        ((((measurable_of_countable w).comp (by fun_prop)).prodMk (by fun_prop)).prodMk (by fun_prop)))
    change ((((U ⊗ₘ state).map MeasurableEquiv.prodAssoc.symm).prod σ).map observe) = _
    rw [h, Measure.map_map hObs (MeasurableEquiv.prodAssoc.symm.measurable.prodMap measurable_id)]
    exact conditionalNoiseKernel_joint U state σ hg
  · intro j
    change conditionalNoiseKernel state σ g j = _
    rw [conditionalNoiseKernel_apply state σ hg]
    exact idealBinObservation_covered hm ν hν (gaussianAffineRows d v) σ hf N₀ L hL hL₀ hrow
      (fun i => w (j,i))

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``idealMessageObservation_covered
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "idealMessageObservation_covered depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
