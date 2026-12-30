import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OperationalInformation

/-! Conditioning the symbol information on finer side information. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem measurable_fading_symbol_information {T : Type*} [MeasurableSpace T]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (P : Kernel T ℂ) [IsMarkovKernel P] :
    Measurable (fun t => fadingAuxiliaryInformation μ ((P t).map (fun x => (x,x)))) := by
  let W := fadingReceiverKernel μ
  let Q := W ∘ₖ P
  let g (z : T × ℂ) := klDiv (W z.2) (Q z.1)
  have hg : Measurable g :=
    measurable_coherentKernelKL (W.comap Prod.snd measurable_snd) (Q.comap Prod.fst measurable_fst)
  have he (t : T) : fadingAuxiliaryInformation μ ((P t).map (fun x => (x,x))) =
      ∫⁻ x, g (t,x) ∂P t := by
    have h := fading_relativeInformation_chain μ (P t) (Q t)
    rw [show fadingReceiverKernel μ ∘ₘ P t = Q t from rfl, klDiv_self, zero_add] at h
    exact h.symm
  simp_rw [he]
  exact hg.lintegral_kernel_prod_right' (κ := P)

private theorem conditioned_symbol_mixture {T S : Type*} [MeasurableSpace T] [MeasurableSpace S]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (π : Measure S) [IsProbabilityMeasure π]
    (K : Kernel S T) [IsMarkovKernel K] (P : Kernel T ℂ) [IsMarkovKernel P] :
    fadingConditionalInformation μ (K ∘ₘ π) P ≤ fadingConditionalInformation μ π (P ∘ₖ K) := by
  unfold fadingConditionalInformation
  rw [Measure.lintegral_bind K.aemeasurable (measurable_fading_symbol_information μ P).aemeasurable]
  apply lintegral_mono
  intro s
  change fadingConditionalInformation μ (K s) P ≤
    fadingAuxiliaryInformation μ ((P ∘ₘ K s).map (fun x => (x,x)))
  rw [fading_information_chain]
  exact le_add_self

/-- Discarding side information increases the mean coherent information of
a posterior symbol. The side observation comes from the input, and the
fresh coherent channel is independently applied to the selected symbol. -/
theorem fading_posterior_refinement {X T S : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T] [MeasurableSpace S]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν]
    (R : Kernel X T) [IsMarkovKernel R] (D : Kernel T S) [IsMarkovKernel D]
    (x : X → ℂ) (hx : Measurable x) :
    fadingConditionalInformation μ (R ∘ₘ ν) ((R†ν).map x) ≤
    fadingConditionalInformation μ ((D ∘ₖ R) ∘ₘ ν) (((D ∘ₖ R)†ν).map x) := by
  let P := (R†ν).map x
  let hP : IsMarkovKernel P := Kernel.IsMarkovKernel.map _ hx
  have h := conditioned_symbol_mixture μ (D ∘ₘ R ∘ₘ ν) (D†(R ∘ₘ ν)) P
  rw [posterior_comp_self] at h
  refine h.trans (le_of_eq ?_)
  rw [← Measure.comp_assoc]
  unfold fadingConditionalInformation P
  rw [← Kernel.map_comp]
  apply lintegral_congr_ae
  filter_upwards [posterior_comp (μ := ν) (κ := R) (η := D)] with s hs
  simp only [Kernel.map_apply _ hx, hs]

open Lean in
run_cmd do
  for result in #[``measurable_fading_symbol_information, ``fading_posterior_refinement] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
