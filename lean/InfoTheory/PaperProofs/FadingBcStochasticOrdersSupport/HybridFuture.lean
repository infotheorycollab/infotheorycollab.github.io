import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.PosteriorRefinement
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.BlockKernels
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.HybridConditional
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.IndependentOutput

/-! Coherent information increments with the past removed from the hybrid. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {n : ℕ}
local notation "Word" => Fin (n+1) → ℂ
local notation "Observation" => Fin (n+1) → CoherentOutput
local notation "Rest" => Fin n → CoherentOutput

/-- The actual past of receiver one and future of receiver two given a word.
The coordinate at i is omitted. -/
noncomputable def fadingSideKernel (μ₁ μ₂ : Measure ℂ) (i : Fin (n+1)) :
    Kernel Word Rest :=
  (fadingHybridWordKernel μ₁ μ₂ i.val).map (Prod.fst ∘ fadingHybridOutputSplit i)

instance (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (i : Fin (n+1)) : IsMarkovKernel (fadingSideKernel μ₁ μ₂ i) :=
  Kernel.IsMarkovKernel.map _ (measurable_fst.comp (fadingHybridOutputSplit i).measurable)

def fadingMaskRest (i : Fin (n+1)) (y : Rest) : Rest :=
  fun j => if (i.succAbove j).val < i.val then 0 else y j

theorem fadingMaskRest_measurable (i : Fin (n+1)) : Measurable (fadingMaskRest i) := by
  apply Measurable.of_eval
  intro j
  unfold fadingMaskRest
  split_ifs <;> fun_prop

/-- Remove the past by replacing its coordinates with deterministic zeros. -/
noncomputable def fadingFutureKernel (μ₁ μ₂ : Measure ℂ) (i : Fin (n+1)) :
    Kernel Word Rest :=
  Kernel.deterministic (fadingMaskRest i) (fadingMaskRest_measurable i) ∘ₖ fadingSideKernel μ₁ μ₂ i

instance (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (i : Fin (n+1)) : IsMarkovKernel (fadingFutureKernel μ₁ μ₂ i) := by
  unfold fadingFutureKernel
  infer_instance

variable {B : ℕ}

/-- Posterior of the selected symbol given the weak user's message and
the current past/future observation. K is the word kernel conditional on M₂. -/
noncomputable def fadingAuxiliaryPosterior (K : Kernel (Fin B) Word) [IsMarkovKernel K]
    (R : Kernel Word Rest) [IsMarkovKernel R] (i : Fin (n+1)) :
    Kernel (Fin B × Rest) ℂ :=
  ⟨fun z => ((R†(K z.1)).map (fun x => x i)) z.2,
    measurable_from_prod_countable_right fun b =>
      ((R†(K b)).map (fun x => x i)).measurable⟩

instance (K : Kernel (Fin B) Word) [IsMarkovKernel K]
    (R : Kernel Word Rest) [IsMarkovKernel R] (i : Fin (n+1)) :
    IsMarkovKernel (fadingAuxiliaryPosterior K R i) := by
  constructor
  intro z
  let h : IsMarkovKernel ((R†(K z.1)).map (fun x => x i)) :=
    Kernel.IsMarkovKernel.map _ (measurable_pi_apply i)
  exact (inferInstance : IsProbabilityMeasure (((R†(K z.1)).map (fun x => x i)) z.2))

/-- The posterior mixture gives the actual i-th symbol of the randomized code. -/
theorem fadingAuxiliaryPosterior_input (π : Measure (Fin B)) [IsProbabilityMeasure π]
    (K : Kernel (Fin B) Word) [IsMarkovKernel K] (R : Kernel Word Rest) [IsMarkovKernel R]
    (i : Fin (n+1)) :
    fadingAuxiliaryPosterior K R i ∘ₘ (π ⊗ₘ (R ∘ₖ K)) = (K ∘ₘ π).map (fun x => x i) := by
  let p := fun x : Word => x i
  have hp : Measurable p := measurable_pi_apply i
  have h (b : Fin B) : (R†(K b)).map p ∘ₘ (R ∘ₘ K b) = (K b).map p := by
    rw [← Kernel.deterministic_comp_eq_map hp, ← Measure.comp_assoc, posterior_comp_self,
      Measure.deterministic_comp_eq_map hp]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.lintegral_compProd ((fadingAuxiliaryPosterior K R i).measurable_coe hs),
    Measure.map_apply hp hs, Measure.bind_apply (hp hs) (Kernel.aemeasurable _)]
  apply lintegral_congr
  intro b
  have hh := congrArg (fun m : Measure ℂ => m s) (h b)
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.map_apply hp hs] at hh
  exact hh

/-- Conditioning on the pair (M₂, Tᵢ) averages the posterior information
over the message rows. -/
theorem fadingAuxiliaryPosterior_rows (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (π : Measure (Fin B)) [IsProbabilityMeasure π]
    (K : Kernel (Fin B) Word) [IsMarkovKernel K] (R : Kernel Word Rest) [IsMarkovKernel R]
    (i : Fin (n+1)) :
    fadingConditionalInformation μ (π ⊗ₘ (R ∘ₖ K)) (fadingAuxiliaryPosterior K R i) =
      ∫⁻ b, fadingConditionalInformation μ (R ∘ₘ K b) ((R†(K b)).map (fun x => x i)) ∂π := by
  unfold fadingConditionalInformation
  rw [Measure.lintegral_compProd (measurable_fading_symbol_information μ (fadingAuxiliaryPosterior K R i))]
  rfl

/-- For the actual auxiliary (M₂, Y₁ past, Y₂ future), discarding the
past can only increase residual weak-receiver symbol information. -/
theorem fadingAuxiliaryPosterior_future (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (π : Measure (Fin B)) [IsProbabilityMeasure π]
    (K : Kernel (Fin B) Word) [IsMarkovKernel K] (i : Fin (n+1)) :
    let R := fadingSideKernel μ₁ μ₂ i
    let F := fadingFutureKernel μ₁ μ₂ i
    fadingConditionalInformation μ₂ (π ⊗ₘ (R ∘ₖ K)) (fadingAuxiliaryPosterior K R i) ≤
      fadingConditionalInformation μ₂ (π ⊗ₘ (F ∘ₖ K)) (fadingAuxiliaryPosterior K F i) := by
  intro R F
  rw [fadingAuxiliaryPosterior_rows, fadingAuxiliaryPosterior_rows]
  apply lintegral_mono
  intro b
  exact fading_posterior_refinement μ₂ (K b) R
    (Kernel.deterministic (fadingMaskRest i) (fadingMaskRest_measurable i))
    (fun x => x i) (measurable_pi_apply i)

open Lean in
run_cmd do
  for result in #[``fadingMaskRest_measurable, ``fadingAuxiliaryPosterior_input, ``fadingAuxiliaryPosterior_rows,
      ``fadingAuxiliaryPosterior_future] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
