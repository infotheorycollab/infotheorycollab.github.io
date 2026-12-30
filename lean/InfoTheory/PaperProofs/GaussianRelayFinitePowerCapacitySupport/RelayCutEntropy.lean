import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.RelayMixedHistory
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.BlockEntropyCoarsening

/-! The two block entropy bounds used in the relay Lagrangian. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity.RelayCode

open InfoTheory MimoIcConstantDof

variable {n M : ℕ}

/-- The destination block entropy is bounded by the sum of its marginal entropies.
The relay block entropy is bounded by the sum of its entropies given each relay input. -/
theorem relay_cut_block_entropy_bounds (code : RelayCode n M) (a b : ℝ) (hM : 0 < M)
    {P₁ P₂ : ℝ} (hPow : code.RespectsPowers a P₁ P₂) :
    let Q := gaussianReal 0 1
    let W := awgnNoise n 1
    let μ := (uniformFin hM).toMeasure.prod (W.prod W)
    let relay (p : Fin M × OutputPair n) := code.relayOutput a p.1 p.2.1
    let dest (p : Fin M × OutputPair n) := code.destinationOutput a b p.1 p.2.1 p.2.2
    let H (f : (Fin M × OutputPair n) → Fin n → ℝ) :=
      (∫ y, ∑ i, unitGaussianCost (y i) ∂(μ.map f)) - (klDiv (μ.map f) W).toReal
    H dest ≤ (∑ i : Fin n, conditionalReferenceEntropy (μ.map (fun p : Fin M × OutputPair n ↦
        ((), dest p i))) Q unitGaussianCost) ∧
    H relay ≤ ∑ i : Fin n, conditionalReferenceEntropy (μ.map (fun p : Fin M × OutputPair n ↦
        (code.relayInput a p.1 p.2.1 i, relay p i))) Q unitGaussianCost := by
  intro Q W μ relay dest H
  let both (p : Fin M × OutputPair n) := code.outputs a b p.1 p.2
  have hBoth : Measurable both := code.measurable_outputs_on_message a b
  have hr : Measurable relay := measurable_fst.comp hBoth
  have hd : Measurable dest := measurable_snd.comp hBoth
  have hKL : klDiv (μ.map both) (W.prod W) ≠ ⊤ := code.outputs_marginal_kl_finite a b hM hPow
  have hProjectedKL (leg : OutputPair n → Fin n → ℝ) (hLeg : Measurable leg)
      (hRef : (W.prod W).map leg = W) : klDiv (μ.map (leg ∘ both)) W ≠ ⊤ := by
    have h := klDiv_map_le (μ.map both) (W.prod W) hLeg
    rw [Measure.map_map hLeg hBoth, hRef] at h
    exact ne_top_of_le_ne_top hKL h
  have hRKL : klDiv (μ.map relay) W ≠ ⊤ := hProjectedKL Prod.fst measurable_fst Measure.fst_prod
  have hDKL : klDiv (μ.map dest) W ≠ ⊤ := hProjectedKL Prod.snd measurable_snd Measure.snd_prod
  have hMoment (leg : OutputPair n → Fin n → ℝ) (hLeg : Measurable leg)
      (hPer : ∀ i m, Integrable (fun z : OutputPair n ↦ (leg z i) ^ 2) (code.outputsLaw a b m))
      (i : Fin n) : Integrable (fun z : Fin n → ℝ ↦ unitGaussianCost (z i)) (μ.map (leg ∘ both)) := by
    have hInt := code.outputs_marginal_integrable a b hM (fun z : OutputPair n ↦ (leg z i) ^ 2)
      (((measurable_pi_apply i).comp hLeg).pow_const 2) (hPer i)
    have hCost := integrable_unitGaussianCost hInt
    have hmeas : Measurable (fun z : Fin n → ℝ ↦ unitGaussianCost (z i)) :=
      measurable_unitGaussianCost.comp (measurable_pi_apply i)
    exact (integrable_map_measure hmeas.aestronglyMeasurable (hLeg.comp hBoth).aemeasurable).mpr hCost
  have hRI (i : Fin n) : Integrable (fun z : Fin n → ℝ ↦ unitGaussianCost (z i)) (μ.map relay) :=
    hMoment Prod.fst measurable_fst (fun i m ↦ (code.outputsLaw_coordinate_squares_integrable a b m hPow i).1) i
  have hDI (i : Fin n) : Integrable (fun z : Fin n → ℝ ↦ unitGaussianCost (z i)) (μ.map dest) :=
    hMoment Prod.snd measurable_snd (fun i m ↦ (code.outputsLaw_coordinate_squares_integrable a b m hPow i).2) i
  have : IsProbabilityMeasure (μ.map relay) := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map dest) := (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).mpr inferInstance
  refine ⟨?_, ?_⟩
  · refine (block_entropy_le_of_history_function (μ.map dest) Q unitGaussianCost measurable_unitGaussianCost
      hDI hDKL (fun _ _ ↦ ()) (fun _ ↦ measurable_const)).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    have hPick : Measurable (fun p : Fin n → ℝ ↦ ((), p i)) :=
      measurable_const.prodMk (measurable_pi_apply i)
    exact Measure.map_map hPick hd
  · refine (block_entropy_le_of_history_function (μ.map relay) Q unitGaussianCost measurable_unitGaussianCost
      hRI hRKL code.relay code.measurable_relay).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    have hPick : Measurable (fun p : Fin n → ℝ ↦
        (code.relay i (fun j : Fin i.val ↦ p ⟨j.val, j.isLt.trans i.isLt⟩), p i)) :=
      ((code.measurable_relay i).comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)).prodMk
        (measurable_pi_apply i)
    exact Measure.map_map hPick hr

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity.RelayCode
