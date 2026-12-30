import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.RelayMixedHistory
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.BlockEntropyCoarsening

/-! The relay block entropy given the message and destination block. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity.RelayCode

open InfoTheory MimoIcConstantDof

variable {n M : ℕ}

private def relayPastCoarsening (code : RelayCode n M) (i : Fin n)
    (p : (Fin M × (Fin n → ℝ)) × (Fin i.val → ℝ)) : ℝ × RelayAuxiliary n :=
  (code.source p.1.1 i, i,
    fun j ↦ if hj : j < i then p.2 ⟨j.val, hj⟩ else 0,
    fun j ↦ if i < j then p.1.2 j else 0)

private theorem measurable_relayPastCoarsening (code : RelayCode n M) (i : Fin n) :
    Measurable (code.relayPastCoarsening i) := by
  unfold relayPastCoarsening
  apply ((measurable_of_countable (fun m ↦ code.source m i)).comp
    (measurable_fst.comp measurable_fst)).prodMk
  apply measurable_const.prodMk
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro j
    by_cases hj : j < i
    · simp only [dif_pos hj]
      exact (measurable_pi_apply (⟨j.val, hj⟩ : Fin i.val)).comp measurable_snd
    · simp only [dif_neg hj]
      exact measurable_const
  · apply measurable_pi_iff.mpr
    intro j
    by_cases hj : i < j
    · simp only [hj, ite_true]
      exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
    · simp only [hj, ite_false]
      exact measurable_const

/-- The relay block conditioned on the message and destination observations is
bounded by the sum of the relay coordinates conditioned on source input and mixed history. -/
theorem relay_tail_entropy_le (code : RelayCode n M) (a b : ℝ) (hM : 0 < M)
    {P₁ P₂ : ℝ} (hPow : code.RespectsPowers a P₁ P₂) :
    let Q := gaussianReal 0 1
    let W := awgnNoise n 1
    let μ := (uniformFin hM).toMeasure.prod (W.prod W)
    let relay (p : Fin M × OutputPair n) := code.relayOutput a p.1 p.2.1
    let dest (p : Fin M × OutputPair n) := code.destinationOutput a b p.1 p.2.1 p.2.2
    let U := μ.map (fun p ↦ ((p.1, dest p), relay p))
    (conditionalReferenceEntropy U W (blockReferenceCost unitGaussianCost) ≤ ∑ i : Fin n,
      conditionalReferenceEntropy (μ.map (fun (p : Fin M × OutputPair n) ↦
        ((code.source p.1 i, code.sampleAuxiliary a b (i, p.1, p.2.1, p.2.2)), relay p i))) Q unitGaussianCost) ∧
      ∀ i : Fin n, conditionalReferenceKL (μ.map (fun (p : Fin M × OutputPair n) ↦
        ((code.source p.1 i, code.sampleAuxiliary a b (i, p)), relay p i))) Q ≠ ⊤ := by
  intro Q W μ relay dest U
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
  have hUKL : conditionalReferenceKL U W ≠ ⊤ := by
    have h := conditionalReferenceKL_pair_chain J' W W
    rw [hUMap] at h
    exact (ENNReal.add_ne_top.mp (h ▸ hJ')).2
  have hCost (i : Fin n) : Integrable (fun p : (Fin M × (Fin n → ℝ)) × (Fin n → ℝ) ↦
      unitGaussianCost (p.2 i)) U := by
    have hmarg := code.outputs_marginal_integrable a b hM (fun y : OutputPair n ↦ (y.1 i) ^ 2)
      (((measurable_pi_apply i).comp measurable_fst).pow_const 2)
      (fun m ↦ (code.outputsLaw_coordinate_squares_integrable a b m hPow i).1)
    have hC : Measurable (fun p : (Fin M × (Fin n → ℝ)) × (Fin n → ℝ) ↦ unitGaussianCost (p.2 i)) :=
      measurable_unitGaussianCost.comp ((measurable_pi_apply i).comp measurable_snd)
    exact (integrable_map_measure hC.aestronglyMeasurable hU.aemeasurable).mpr (integrable_unitGaussianCost hmarg)
  have hMap (i : Fin n) :
      (blockPastJoint U i).map (Prod.map (code.relayPastCoarsening i) id) =
      μ.map (fun p ↦ ((code.source p.1 i, code.sampleAuxiliary a b (i, p)), relay p i)) := by
    dsimp only [U]
    rw [blockPastJoint, Measure.map_map (by fun_prop) hU,
      Measure.map_map ((code.measurable_relayPastCoarsening i).prodMap measurable_id) (by fun_prop)]
    congr 1
  constructor
  · have h := conditional_block_entropy_le_of_coarsening U Q unitGaussianCost measurable_unitGaussianCost
      hCost hUKL (code.relayPastCoarsening) (code.measurable_relayPastCoarsening)
    simp_rw [hMap] at h
    exact h
  · intro i
    rw [← hMap]
    have : IsProbabilityMeasure (blockPastJoint U i) := by
      unfold blockPastJoint
      exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    exact ne_top_of_le_ne_top (blockPastJoint_referenceKL_finite U Q hUKL i)
      (conditionalReferenceKL_coarsen _ _ _ (code.measurable_relayPastCoarsening i))


end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity.RelayCode
