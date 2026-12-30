import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.RelayJointEntropy
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.BlockEntropyCoarsening

/-! The exact message information identity before the coordinate estimates. -/
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity.RelayCode
open InfoTheory MimoIcConstantDof

variable {n M : ℕ}

theorem joint_information_finite {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] (P : Measure (X × Y)) [IsProbabilityMeasure P] (Q : Measure Y)
    [IsProbabilityMeasure Q] (h : conditionalReferenceKL P Q ≠ ⊤) :
    jointMutualInformation P ≠ ⊤ := by
  have eq : jointMutualInformation P + klDiv P.snd Q = conditionalReferenceKL P Q :=
    jointMutualInformation_add_klDiv_output P Q
  rw [← eq] at h
  exact (ENNReal.add_ne_top.mp h).1

set_option maxHeartbeats 1500000 in
theorem relay_message_entropy (code : RelayCode n M) (a b : ℝ) (hM : 0 < M)
    {P₁ P₂ : ℝ} (hPow : code.RespectsPowers a P₁ P₂) :
    let W := awgnNoise n 1
    let μ := (uniformFin hM).toMeasure.prod (W.prod W)
    let relay (p : Fin M × OutputPair n) := code.relayOutput a p.1 p.2.1
    let dest (p : Fin M × OutputPair n) := code.destinationOutput a b p.1 p.2.1 p.2.2
    let U := μ.map (fun p ↦ ((p.1, dest p), relay p))
    let H := (∫ y, ∑ i, unitGaussianCost (y i) ∂(μ.map dest)) - (klDiv (μ.map dest) W).toReal
    let I := jointMutualInformation (μ.map (fun p ↦ (p.1, dest p)))
    I ≠ ⊤ ∧ I.toReal = H + conditionalReferenceEntropy U W (blockReferenceCost unitGaussianCost)
      - (n : ℝ) * (Real.log (2 * Real.pi) + 1) := by
  intro W μ relay dest U H I
  let ξ := (uniformFin hM).toMeasure
  let J := μ.map (fun p ↦ (p.1, relay p, dest p))
  let J' := μ.map (fun p ↦ (p.1, dest p, relay p))
  have hm := code.measurable_outputs_on_message a b
  have hr : Measurable relay := measurable_fst.comp hm
  have hd : Measurable dest := measurable_snd.comp hm
  have hU : Measurable (fun p : Fin M × OutputPair n ↦ ((p.1, dest p), relay p)) :=
    (measurable_fst.prodMk hd).prodMk hr
  have : IsProbabilityMeasure U := (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.prodMk (hr.prodMk hd)).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure J' :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.prodMk (hd.prodMk hr)).aemeasurable).mpr inferInstance
  have hJfst : J.fst = ξ := by
    rw [show J = μ.map (fun p ↦ (p.1, relay p, dest p)) from rfl,
      Measure.fst_map_prodMk₀ measurable_fst.aemeasurable (hr.prodMk hd).aemeasurable]
    exact Measure.fst_prod
  have hJ : conditionalReferenceKL J (W.prod W) ≠ ⊤ := by
    rw [conditionalReferenceKL, hJfst]
    exact code.joint_outputsLaw_kl_finite a b hM hPow
  let e : OutputPair n ≃ᵐ OutputPair n := MeasurableEquiv.prodComm
  have he : (W.prod W).map e = W.prod W := Measure.prod_swap
  have hJ'Map : J.map (Prod.map id e) = J' := by
    dsimp only [J]
    rw [Measure.map_map (measurable_id.prodMap e.measurable) (measurable_fst.prodMk (hr.prodMk hd))]
    rfl
  have hJ' : conditionalReferenceKL J' (W.prod W) ≠ ⊤ := by
    rw [← hJ'Map, ← he, conditionalReferenceKL_output_equiv]
    exact hJ
  have hUMap : J'.map (MeasurableEquiv.prodAssoc.symm :
      Fin M × OutputPair n ≃ᵐ (Fin M × (Fin n → ℝ)) × (Fin n → ℝ)) = U := by
    dsimp only [J']
    rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (measurable_fst.prodMk (hd.prodMk hr))]
    rfl
  let c := (blockReferenceCost unitGaussianCost : (Fin n → ℝ) → ℝ)
  have hc : Measurable c := Finset.measurable_sum _ fun i _ ↦
    measurable_unitGaussianCost.comp (measurable_pi_apply i)
  have hEntropy : conditionalReferenceEntropy J' (W.prod W) (fun p ↦ c p.1 + c p.2) =
      (n : ℝ) * (Real.log (2 * Real.pi) + 1) := by
    have hSwap := conditionalReferenceEntropy_output_equiv J (W.prod W)
      (fun p ↦ c p.1 + c p.2) ((hc.comp measurable_fst).add (hc.comp measurable_snd)) e
    have hEq : (fun p : OutputPair n ↦ c p.1 + c p.2) ∘ e.symm =
        (fun p : OutputPair n ↦ c p.1 + c p.2) := by funext p; exact add_comm _ _
    rw [hEq, hJ'Map, he] at hSwap
    exact hSwap.trans (code.relay_joint_conditional_entropy a b hM hPow)
  have hMk := measurable_fst.prodMk (hd.prodMk hr)
  have hD : Integrable (fun p : Fin M × OutputPair n ↦ c p.2.1) J' := by
    apply (integrable_map_measure (hc.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable
      hMk.aemeasurable).mpr
    exact code.outputs_marginal_integrable a b hM (fun p ↦ c p.2) (hc.comp measurable_snd)
      (fun m ↦ integrable_finsetSum _ fun i _ ↦
        integrable_unitGaussianCost (code.outputsLaw_coordinate_squares_integrable a b m hPow i).2)
  have hR : Integrable (fun p : Fin M × OutputPair n ↦ c p.2.2) J' := by
    apply (integrable_map_measure (hc.comp (measurable_snd.comp measurable_snd)).aestronglyMeasurable
      hMk.aemeasurable).mpr
    exact code.outputs_marginal_integrable a b hM (fun p ↦ c p.1) (hc.comp measurable_fst)
      (fun m ↦ integrable_finsetSum _ fun i _ ↦
        integrable_unitGaussianCost (code.outputsLaw_coordinate_squares_integrable a b m hPow i).1)
  have hMap : J'.map (fun p ↦ (p.1, p.2.1)) = μ.map (fun p ↦ (p.1, dest p)) := by
    unfold J'
    rw [Measure.map_map (show Measurable (fun p : Fin M × OutputPair n ↦ (p.1, p.2.1)) by fun_prop) hMk]
    rfl
  have h := message_information_eq_two_output_entropy J' W W c c hc hc hD hR hJ'
  dsimp only at h
  rw [hMap, hUMap, hEntropy, Measure.snd_map_prodMk₀ measurable_fst.aemeasurable hd.aemeasurable] at h
  exact h

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity.RelayCode
