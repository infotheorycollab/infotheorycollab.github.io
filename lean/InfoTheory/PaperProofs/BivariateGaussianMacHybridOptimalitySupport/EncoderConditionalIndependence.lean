import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConditionalAuxiliary
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.PrivateGrouping
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConditionalCorrelation

/-! The conditional cross moment of arbitrary randomized Gaussian MAC encoders. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

open InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
  (condExp_comp_of_measurePreserving)

private abbrev MacPrivatePair (n : ℕ) (R : Fin 2 → Type*) (i : Fin 2) :=
  MacBlock n × R i

/-- Encoder (i) evaluated on its common Gaussian coordinate and private pair. -/
private def privateEncoderCoord {n : ℕ} {R : Fin 2 → Type*}
    [∀ i, MeasurableSpace (R i)] (code : RandomizedGaussianMacCode n R)
    (ρ : ℝ) (i : Fin 2) (k : Fin n) (x : MacBlock n × MacPrivatePair n R i) : ℝ :=
  code.encode i (Real.sqrt ρ • x.1 + Real.sqrt (b ρ) • x.2.1, x.2.2) k

private theorem privateEncoderCoord_measurable {n : ℕ} {R : Fin 2 → Type*}
    [∀ i, MeasurableSpace (R i)] (code : RandomizedGaussianMacCode n R)
    (ρ : ℝ) (i : Fin 2) (k : Fin n) :
    Measurable (privateEncoderCoord code ρ i k) := by
  have hFirst : Measurable (fun x : MacBlock n × MacPrivatePair n R i =>
      Real.sqrt ρ • x.1 + Real.sqrt (b ρ) • x.2.1) := by fun_prop
  have hInput := (code.measurable_encode i).comp
    (hFirst.prodMk (measurable_snd.comp measurable_snd))
  exact ((measurable_pi_apply k).comp (WithLp.measurable_ofLp 2 (Fin n → ℝ))).comp hInput

/-- The conditional cross moment of the actual code factors given the common
Gaussian block, even when the private seed spaces differ. -/
theorem macRandomized_input_conditional_product {n : ℕ} {R : Fin 2 → Type*}
    [∀ i, MeasurableSpace (R i)] (seedLaw : ∀ i, Measure (R i))
    [∀ i, IsProbabilityMeasure (seedLaw i)] (code : RandomizedGaussianMacCode n R)
    (ρ : ℝ) (k : Fin n)
    (hLeft : MemLp (fun z => code.input ρ 0 z k) 2 (macRandomizedLaw n seedLaw))
    (hRight : MemLp (fun z => code.input ρ 1 z k) 2 (macRandomizedLaw n seedLaw)) :
    let μ := macRandomizedLaw n seedLaw
    let m := MeasurableSpace.comap (fun z : MacLatents n × MacSeeds R => z.1 0) inferInstance
    let X := fun z => code.input ρ 0 z k
    let Y := fun z => code.input ρ 1 z k
    μ[X * Y | m] =ᵐ[μ] μ[X | m] * μ[Y | m] := by
  intro μ
  dsimp only
  let G := stdGaussian (MacBlock n)
  let U := G.prod (seedLaw 0)
  let V := G.prod (seedLaw 1)
  let ν := G.prod (U.prod V)
  let C := macPrivateGrouping (n := n) (R := R)
  let f := privateEncoderCoord code ρ 0 k
  let g := privateEncoderCoord code ρ 1 k
  let P : MacPrivateSample n R → ℝ := fun x => f (x.1, x.2.1)
  let Q : MacPrivateSample n R → ℝ := fun x => g (x.1, x.2.2)
  have hC : MeasurePreserving C μ ν := macPrivateGrouping_preserving seedLaw
  have hf := privateEncoderCoord_measurable code ρ 0 k
  have hg := privateEncoderCoord_measurable code ρ 1 k
  have hPm : Measurable P := hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hQm : Measurable Q := hg.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hP : MemLp P 2 ν := by
    rw [← hC.map_eq, memLp_map_measure_iff hPm.aestronglyMeasurable hC.aemeasurable]
    exact hLeft
  have hQ : MemLp Q 2 ν := by
    rw [← hC.map_eq, memLp_map_measure_iff hQm.aestronglyMeasurable hC.aemeasurable]
    exact hRight
  have hPQ : Integrable (P * Q) ν := memLp_one_iff_integrable.mp (hP.mul hQ)
  have hObserve :
      MeasurableSpace.comap (Prod.fst : MacPrivateSample n R → MacBlock n) inferInstance ≤
        (inferInstance : MeasurableSpace (MacPrivateSample n R)) := measurable_fst.comap_le
  have hCond := condExp_private_product hf hg hP hQ
  have hLift := hC.quasiMeasurePreserving.ae_eq_comp hCond
  have hLiftP := condExp_comp_of_measurePreserving hC hObserve (hP.integrable one_le_two)
  have hLiftQ := condExp_comp_of_measurePreserving hC hObserve (hQ.integrable one_le_two)
  have hLiftPQ := condExp_comp_of_measurePreserving hC hObserve hPQ
  simp only [MeasurableSpace.comap_comp] at hLiftP hLiftQ hLiftPQ
  filter_upwards [hLift, hLiftP, hLiftQ, hLiftPQ] with z h hPz hQz hPQz
  change μ[(P * Q) ∘ C | MeasurableSpace.comap (Prod.fst ∘ C) inferInstance] z =
    (μ[P ∘ C | MeasurableSpace.comap (Prod.fst ∘ C) inferInstance] *
      μ[Q ∘ C | MeasurableSpace.comap (Prod.fst ∘ C) inferInstance]) z
  rw [hPQz, Pi.mul_apply, hPz, hQz]
  exact h

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
