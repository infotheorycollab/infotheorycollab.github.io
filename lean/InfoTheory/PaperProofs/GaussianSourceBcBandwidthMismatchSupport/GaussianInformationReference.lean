import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.JointPush
import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.Transport
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Comparing joint information with divergence from a product reference. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Joint information and the output marginal divergence split the
relative entropy to a product with the same input marginal. -/
theorem jointInformation_add_outputDivergence_eq {A B : Type*} [MeasurableSpace A]
    [StandardBorelSpace A] [Nonempty A] [MeasurableSpace B]
    (J : Measure (A × B)) [IsProbabilityMeasure J] (R : Measure B) [IsProbabilityMeasure R] :
    klDiv J (J.fst.prod J.snd) + klDiv J.snd R = klDiv J (J.fst.prod R) := by
  let e : A × B ≃ᵐ B × A := MeasurableEquiv.prodComm
  let K := J.map e
  haveI : IsProbabilityMeasure K :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have hK : K.fst = J.snd := by
    change (J.map e).map Prod.fst = J.map Prod.snd
    rw [Measure.map_map measurable_fst e.measurable]
    rfl
  have hSwap (Q : Measure B) [IsProbabilityMeasure Q] :
      (J.fst.prod Q).map e = Q.prod J.fst := Measure.measurePreserving_swap.map_eq
  have hRel (Q : Measure B) [IsProbabilityMeasure Q] :
      klDiv J (J.fst.prod Q) = klDiv K (Q.prod J.fst) := by
    rw [← hSwap Q]
    exact (GaussianDhtAffineBridge.klDiv_map_measurableEquiv J (J.fst.prod Q) e).symm
  rw [hRel J.snd, hRel R, ← hK]
  let C := K.condKernel
  have hC : K.fst ⊗ₘ C = K := Measure.disintegrate K C
  have hSplit : klDiv K (R.prod J.fst) =
      klDiv K.fst R + klDiv K (K.fst.prod J.fst) := by
    have h := klDiv_compProd_eq_add K.fst R C (Kernel.const B J.fst)
    rw [hC, Measure.compProd_const, Measure.compProd_const] at h
    exact h
  rw [hSplit, add_comm]

/-- Among product references with the correct input marginal, the true
output marginal minimizes the joint relative entropy. -/
theorem jointInformation_le_independentReference {A B : Type*} [MeasurableSpace A]
    [StandardBorelSpace A] [Nonempty A] [MeasurableSpace B]
    (J : Measure (A × B)) [IsProbabilityMeasure J] (R : Measure B) [IsProbabilityMeasure R] :
    klDiv J (J.fst.prod J.snd) ≤ klDiv J (J.fst.prod R) := by
  calc
    _ ≤ klDiv J (J.fst.prod J.snd) + klDiv J.snd R := le_self_add
    _ = _ := jointInformation_add_outputDivergence_eq J R

/-- If a channel depends on the input only through `f`, observing the full
input does not add to the mutual information with the channel output. -/
theorem jointInformation_compProd_comap {A X Y : Type*} [MeasurableSpace A]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    (μ : Measure A) [IsProbabilityMeasure μ] (K : Kernel X Y) [IsMarkovKernel K]
    {f : A → X} (hf : Measurable f) :
    let J := μ ⊗ₘ K.comap f hf
    let J' := μ.map f ⊗ₘ K
    klDiv J (J.fst.prod J.snd) = klDiv J' (J'.fst.prod J'.snd) := by
  haveI : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let M := K ∘ₘ μ.map f
  have hOutput : K.comap f hf ∘ₘ μ = M := by
    exact (Measure.bind_map hf.aemeasurable (Kernel.measurable K).aemeasurable).symm
  dsimp only
  rw [Measure.fst_compProd, Measure.snd_compProd, hOutput, ← Measure.compProd_const,
    GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral,
    Measure.fst_compProd, Measure.snd_compProd, ← Measure.compProd_const,
    GaussianDhtAffineBridge.klDiv_common_marginal_eq_lintegral]
  simp only [Kernel.comap_apply, Kernel.const_apply]
  change (∫⁻ x, klDiv (K (f x)) M ∂μ) = ∫⁻ y, klDiv (K y) M ∂μ.map f
  exact (lintegral_map (by
    simpa only [Kernel.const_apply] using GaussianDhtAffineBridge.measurable_conditional_kl K
      (Kernel.const X M)) hf).symm

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
