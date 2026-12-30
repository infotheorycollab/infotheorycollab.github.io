import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ConditionalNoise
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.CoveringMixture

/-! The output marginal of a fixed bin in the physical ideal experiment. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {X G N Y : Type*} [MeasurableSpace X] [MeasurableSpace G]
    [MeasurableSpace N] [MeasurableSpace Y]

/-- Applying the physical receiver to a uniform bin entry and its
conditional state gives the soft-covering output mixture for that bin. -/
theorem idealBinObservation_covered {m : ℕ} (hm : 0 < m) (U : Measure (Fin m))
    [IsProbabilityMeasure U] (hU : ∀ i, U {i} = (m : ℝ≥0∞)⁻¹)
    (K : Kernel X G) [IsMarkovKernel K] (N₀ : Measure N) [IsProbabilityMeasure N₀]
    {f : (X × G) × N → Y} (hf : Measurable f) (ν : Measure Y) (L : Y × X → ℝ)
    (hL : Measurable L) (hn : ∀ y x, 0 ≤ L (y,x))
    (hrow : ∀ x, conditionalNoiseKernel K N₀ f x = ν.withDensity (fun y => ENNReal.ofReal (L (y,x))))
    (w : Fin m → X) :
    (((U ⊗ₘ K.comap w (measurable_of_countable w)).map Prod.swap).prod N₀).map
      (fun p => f ((w p.1.2,p.1.1),p.2)) = coveredOutput ν L w := by
  let κ := K.comap w (measurable_of_countable w)
  let W := conditionalNoiseKernel K N₀ f
  have : IsMarkovKernel W := conditionalNoiseKernel_markov K N₀ hf
  let obs := fun p : (G × Fin m) × N => f ((w p.1.2,p.1.1),p.2)
  let obs' := fun p : (Fin m × G) × N => f ((w p.1.1,p.1.2),p.2)
  have hw := measurable_of_countable w
  have ho : Measurable obs := hf.comp
    (((hw.comp (measurable_snd.comp measurable_fst)).prodMk
      (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  have ho' : Measurable obs' := hf.comp
    (((hw.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hswap := Measure.map_prod_map (U ⊗ₘ κ) N₀
    (measurable_swap : Measurable (Prod.swap : Fin m × G → G × Fin m)) measurable_id
  rw [Measure.map_id] at hswap
  have hcond : conditionalNoiseKernel κ N₀ obs' = W.comap w hw := by
    ext1 i
    rw [conditionalNoiseKernel_apply κ N₀ ho', Kernel.comap_apply, Kernel.comap_apply]
    exact (conditionalNoiseKernel_apply K N₀ hf (w i)).symm
  change (((U ⊗ₘ κ).map Prod.swap).prod N₀).map obs = _
  rw [hswap, Measure.map_map ho (measurable_swap.prodMap measurable_id)]
  change ((U ⊗ₘ κ).prod N₀).map obs' = _
  let keep := fun p : (Fin m × G) × N => (p.1.1,obs' p)
  have hk : Measurable keep := (measurable_fst.comp measurable_fst).prodMk ho'
  have h := conditionalNoiseKernel_joint U κ N₀ ho'
  change ((U ⊗ₘ κ).prod N₀).map keep = U ⊗ₘ conditionalNoiseKernel κ N₀ obs' at h
  rw [hcond] at h
  have he : obs' = Prod.snd ∘ keep := rfl
  rw [he, ← Measure.map_map measurable_snd hk, h]
  exact coveredOutput_eq_kernel_mixture hm U hU ν L hL hn W hrow w

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``idealBinObservation_covered
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "idealBinObservation_covered depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
