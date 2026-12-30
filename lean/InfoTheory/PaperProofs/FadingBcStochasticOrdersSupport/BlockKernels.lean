import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OutputChainRule
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.OperationalPower

/-! Measurable physical block kernels for arbitrary input laws, including
the switched receiver observations used in the converse. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

variable {n : ℕ}

private noncomputable def blockObservation
    (p : (Fin n → ℂ) × (Fin n → ℂ × ℂ)) : Fin n → CoherentOutput :=
  fun i => ((p.2 i).1, (p.2 i).1*p.1 i+(p.2 i).2)

private theorem blockObservation_measurable :
    Measurable (blockObservation (n := n)) := by
  unfold blockObservation
  fun_prop

/-- Independent fading and Gaussian noise across coordinates, mapped to
the coherent channel output at the supplied block input. -/
noncomputable def fadingWordReceiverKernel (μ : Fin n → Measure ℂ) :
    Kernel (Fin n → ℂ) (Fin n → CoherentOutput) :=
  ((Kernel.id : Kernel (Fin n → ℂ) (Fin n → ℂ)) ×ₖ
    Kernel.const _ (Measure.pi fun i => (μ i).prod circularNoise)).map blockObservation

instance (μ : Fin n → Measure ℂ) [∀ i, IsProbabilityMeasure (μ i)] :
    IsMarkovKernel (fadingWordReceiverKernel μ) := by
  unfold fadingWordReceiverKernel
  exact Kernel.IsMarkovKernel.map _ blockObservation_measurable

/-- Each word is observed through the printed memoryless coherent
product channel, independently at every coordinate. -/
theorem fadingWordReceiverKernel_apply (μ : Fin n → Measure ℂ)
    [∀ i, IsProbabilityMeasure (μ i)] (x : Fin n → ℂ) :
    fadingWordReceiverKernel μ x = Measure.pi (fun i => fadingReceiverKernel (μ i) (x i)) := by
  unfold fadingWordReceiverKernel
  rw [Kernel.map_apply _ blockObservation_measurable, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map blockObservation_measurable
    measurable_prodMk_left]
  let f (i : Fin n) (hz : ℂ × ℂ) : CoherentOutput := (hz.1,hz.1*x i+hz.2)
  have hf (i : Fin n) : Measurable (f i) := by unfold f; fun_prop
  letI (i : Fin n) : IsProbabilityMeasure (((μ i).prod circularNoise).map (f i)) :=
    (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
  change (Measure.pi fun i => (μ i).prod circularNoise).map
      (fun p i => f i (p i)) = _
  rw [Measure.pi_map_pi (μ := fun i => (μ i).prod circularNoise) (f := f) (fun i => (hf i).aemeasurable)]
  congr 1
  funext i
  rw [fadingReceiverKernel_apply] <;> rfl

/-- The two-receiver channel for a block, with independent noises and
fading at the receivers. -/
noncomputable def fadingBroadcastWordKernel (μ₁ μ₂ : Measure ℂ) :
    Kernel (Fin n → ℂ) ((Fin n → CoherentOutput) × (Fin n → CoherentOutput)) :=
  fadingWordReceiverKernel (fun _ => μ₁) ×ₖ fadingWordReceiverKernel (fun _ => μ₂)

instance (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsMarkovKernel (fadingBroadcastWordKernel (n := n) μ₁ μ₂) := by
  unfold fadingBroadcastWordKernel
  infer_instance

theorem fadingBroadcastWordKernel_apply (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (x : Fin n → ℂ) :
    fadingBroadcastWordKernel μ₁ μ₂ x = fadingBroadcastBlockLaw μ₁ μ₂ x := by
  rw [fadingBroadcastWordKernel, Kernel.prod_apply, fadingWordReceiverKernel_apply,
    fadingWordReceiverKernel_apply] <;> rfl

/-- A switched hybrid is a measurable Markov kernel of the actual word,
so it also applies to a continuously randomized encoder. -/
noncomputable def fadingHybridWordKernel (μ₁ μ₂ : Measure ℂ)
    (k : ℕ) : Kernel (Fin n → ℂ) (Fin n → CoherentOutput) :=
  fadingWordReceiverKernel (fun i => if i.val < k then μ₁ else μ₂)

private instance hybridGainProbability (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (k : ℕ) (i : Fin n) :
    IsProbabilityMeasure (if i.val < k then μ₁ else μ₂) := by
  split_ifs <;> infer_instance

instance (μ₁ μ₂ : Measure ℂ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (k : ℕ) : IsMarkovKernel (fadingHybridWordKernel (n := n) μ₁ μ₂ k) := by
  unfold fadingHybridWordKernel
  infer_instance

theorem fadingHybridWordKernel_apply (μ₁ μ₂ : Measure ℂ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (k : ℕ) (x : Fin n → ℂ) :
    fadingHybridWordKernel μ₁ μ₂ k x = fadingHybridBlockLaw μ₁ μ₂ k x := by
  rw [fadingHybridWordKernel, fadingWordReceiverKernel_apply] <;> rfl

open Lean in
run_cmd do
  for result in #[``fadingWordReceiverKernel_apply, ``fadingBroadcastWordKernel_apply,
      ``fadingHybridWordKernel_apply] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
