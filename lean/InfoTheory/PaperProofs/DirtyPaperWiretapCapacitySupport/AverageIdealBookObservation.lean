import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.IdealBookReceiver
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BookEventAverage
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.IdealSelectedWord

/-! Integration of fixed-book events in the ideal physical experiment. -/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ

variable {M J N Y : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J]
    [MeasurableSpace N] [MeasurableSpace Y] {n : ℕ}

/-- Measurability and the averaged probability of any ideal fixed-book event,
including decoder error and peak-power outage. -/
theorem idealBookObservation_average (U : Measure M) [IsProbabilityMeasure U]
    (ν : Measure J) [IsProbabilityMeasure ν] (d : ℝ) (v : NNReal)
    (W : Measure (M × J → V n)) [IsProbabilityMeasure W]
    (σ : Measure N) [IsProbabilityMeasure σ] {f : (V n × V n) × N → Y} (hf : Measurable f)
    {s : Set (((M × J) × (M × J → V n)) × Y)} (hs : MeasurableSet s) :
    let δ := fun w : M × J → V n =>
      let ideal := (U ⊗ₘ idealBookStateKernel ν d v w).map MeasurableEquiv.prodAssoc.symm
      let obs := fun p : (((M × V n) × J) × N) =>
        ((p.1.1.1,p.1.2),f ((w (p.1.1.1,p.1.2),p.1.1.2),p.2))
      ((ideal.prod σ).map obs).real {p | ((p.1,w),p.2) ∈ s}
    Integrable δ W ∧
      (∫ w, δ w ∂W) = (((U.prod ν).prod W) ⊗ₘ
        (conditionalNoiseKernel (gaussianAffineRows d v) σ f).comap _ measurable_selectedWord).real s := by
  intro δ
  let K := conditionalNoiseKernel (gaussianAffineRows d v) σ f
  let R := K.comap _ (measurable_selectedWord (J := M × J) (U := V n))
  haveI : IsMarkovKernel K := conditionalNoiseKernel_markov _ _ hf
  haveI : IsMarkovKernel R := inferInstanceAs (IsMarkovKernel
    (K.comap _ (measurable_selectedWord (J := M × J) (U := V n))))
  let Obs := fun w : M × J → V n => (U.prod ν) ⊗ₘ K.comap w (measurable_of_countable w)
  have hδ (w : M × J → V n) : δ w = (Obs w).real {p | ((p.1,w),p.2) ∈ s} := by
    dsimp only [δ, Obs, K]
    rw [idealBookReceiver_law U ν d v w σ hf]
  have hR (w : M × J → V n) :
      R.comap (fun i => (i,w)) measurable_prodMk_right = K.comap w (measurable_of_countable w) := by
    ext1 i
    simp [R, Kernel.comap_apply]
  have h := bookEvent_average (U.prod ν) W R hs
  have hFun : (fun c => (U.prod ν ⊗ₘ R.comap (fun i => (i,c)) measurable_prodMk_right).real
      {p | ((p.1,c),p.2) ∈ s}) = δ := by
    funext c
    rw [hR]
    exact (hδ c).symm
  dsimp only at h
  rwa [hFun] at h

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``idealBookObservation_average
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "idealBookObservation_average depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
