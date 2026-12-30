import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.RelayCutEntropy
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.RelayTailEntropy
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.RelayMixedAuxiliary
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.RelayMessageEntropy
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.TimeCoarsening

/-! Single-letter conditional entropies in the block Lagrangian. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
open InfoTheory MimoIcConstantDof

def observationEntropy {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (ν : Measure Ω) (f : Ω → Γ) (y : Ω → ℝ) : ℝ :=
  conditionalReferenceEntropy (ν.map (fun p ↦ (f p, y p))) (gaussianReal 0 1) unitGaussianCost

theorem mutualInformation_joint {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] (ν : Measure Ω) (x : Ω → X) (y : Ω → Y) (hx : Measurable x)
    (hy : Measurable y) :
    mutualInformation ν x y = jointMutualInformation (ν.map (fun p ↦ (x p, y p))) := by
  unfold jointMutualInformation mutualInformation
  change _ = klDiv (ν.map (fun p ↦ (x p, y p))) ((ν.map (fun p ↦ (x p, y p))).fst.prod (ν.map (fun p ↦ (x p, y p))).snd)
  rw [Measure.fst_map_prodMk₀ hx.aemeasurable hy.aemeasurable,
    Measure.snd_map_prodMk₀ hx.aemeasurable hy.aemeasurable]

namespace RelayCode

set_option maxHeartbeats 2000000 in
theorem relay_time_bounds {n M : ℕ} (hn : 0 < n) (hM : 0 < M) (code : RelayCode n M)
    {a b P₁ P₂ w : ℝ} (hp : code.RespectsPowers a P₁ P₂) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    let ν := samplingLaw hn hM
    let msg : SamplingSpace n M → Fin M := fun p ↦ p.2.1
    let x : SamplingSpace n M → ℝ := fun p ↦ code.source (msg p) p.1
    let xr : SamplingSpace n M → ℝ := fun p ↦ code.relayInput a (msg p) p.2.2.1 p.1
    let yr : SamplingSpace n M → ℝ := fun p ↦ code.relayOutput a (msg p) p.2.2.1 p.1
    let yn : SamplingSpace n M → (Fin n → ℝ) :=
      fun p ↦ code.destinationOutput a b (msg p) p.2.2.1 p.2.2.2
    let y : SamplingSpace n M → ℝ := fun p ↦ yn p p.1
    let v := code.sampleAuxiliary a b
    let H := (Real.log (2 * Real.pi) + 1) / 2
    let tail := observationEntropy ν (fun p ↦ (x p, v p)) yr
    mutualInformation ν msg yn ≠ ⊤ ∧
    conditionalReferenceKL (ν.map (fun p ↦ ((x p, v p), yr p))) (gaussianReal 0 1) ≠ ⊤ ∧
    (mutualInformation ν msg yn).toReal / n ≤
      (1 - w) * (observationEntropy ν (fun _ ↦ ()) y - H) +
      w * (observationEntropy ν xr yr - H) +
      w * ((observationEntropy ν v y - H) - (observationEntropy ν v yr - tail)) -
      (1 - w) * (H - tail) := by
  intro ν msg x xr yr yn y v H tail
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let W := awgnNoise n 1
  let μ := (uniformFin hM).toMeasure.prod (W.prod W)
  let Q := gaussianReal 0 1
  let R (p : Fin M × OutputPair n) := code.relayOutput a p.1 p.2.1
  let D (p : Fin M × OutputPair n) := code.destinationOutput a b p.1 p.2.1 p.2.2
  let Y (i : Fin n) (p : Fin M × OutputPair n) := D p i
  let T (i : Fin n) (p : Fin M × OutputPair n) := R p i
  let V (i : Fin n) (p : Fin M × OutputPair n) := v (i, p)
  let X (i : Fin n) (p : Fin M × OutputPair n) := x (i, p)
  let B (i : Fin n) (p : Fin M × OutputPair n) := xr (i, p)
  let L (f : (Fin M × OutputPair n) → Fin n → ℝ) :=
    (∫ z, ∑ j, unitGaussianCost (z j) ∂(μ.map f)) - (klDiv (μ.map f) W).toReal
  have hm := code.measurable_outputs_on_message a b
  have hd : Measurable D := measurable_snd.comp hm
  have hy (i) : Measurable (Y i) := (measurable_pi_apply i).comp hd
  have ht (i) : Measurable (T i) := (measurable_pi_apply i).comp (measurable_fst.comp hm)
  have hv (i) : Measurable (V i) := (code.measurable_sampleAuxiliary a b).comp measurable_prodMk_left
  have hx (i) : Measurable (X i) := (measurable_of_countable (fun m ↦ code.source m i)).comp measurable_fst
  have hb (i) : Measurable (B i) := measurable_from_prod_countable_right fun m ↦
    (code.measurable_relayInput a m i).comp measurable_fst
  have hiY (i) : Integrable (fun p ↦ unitGaussianCost (Y i p)) μ :=
    integrable_unitGaussianCost (code.outputs_marginal_integrable a b hM (fun p ↦ p.2 i ^ 2)
      (((measurable_pi_apply i).comp measurable_snd).pow_const 2)
      (fun m ↦ (code.outputsLaw_coordinate_squares_integrable a b m hp i).2))
  have hiT (i) : Integrable (fun p ↦ unitGaussianCost (T i p)) μ :=
    integrable_unitGaussianCost (code.outputs_marginal_integrable a b hM (fun p ↦ p.1 i ^ 2)
      (((measurable_pi_apply i).comp measurable_fst).pow_const 2)
      (fun m ↦ (code.outputsLaw_coordinate_squares_integrable a b m hp i).1))
  have hMix : (L D - L R = ∑ i, (observationEntropy μ (V i) (Y i) - observationEntropy μ (V i) (T i))) ∧
      ∀ i, conditionalReferenceKL (μ.map (fun p ↦ (V i p, Y i p))) Q ≠ ⊤ ∧
        conditionalReferenceKL (μ.map (fun p ↦ (V i p, T i p))) Q ≠ ⊤ := by
    cases n with
    | zero => omega
    | succ k => exact code.relay_mixed_history_entropy_with_auxiliary a b hM hp
  obtain ⟨hCutD, hCutR⟩ := code.relay_cut_block_entropy_bounds a b hM hp
  obtain ⟨hTail, hTailKL⟩ := code.relay_tail_entropy_le a b hM hp
  obtain ⟨hFin, hMI⟩ := code.relay_message_entropy a b hM hp
  have hMsg : mutualInformation ν msg yn = jointMutualInformation (μ.map (fun p ↦ (p.1, D p))) := by
    rw [mutualInformation_joint ν msg yn (measurable_fst.comp measurable_snd) (hd.comp measurable_snd)]
    have hS : ν.map Prod.snd = μ := Measure.snd_prod
    rw [← hS, Measure.map_map (measurable_fst.prodMk hd) measurable_snd]
    rfl
  have hD := time_coarsening hn μ (fun _ _ ↦ ()) Y (fun _ ↦ measurable_const) hy Q
    unitGaussianCost measurable_unitGaussianCost hiY
    (fun i ↦ coarsen_conditioning μ (V i) (Y i) (hv i) (hy i) Q (fun _ ↦ ()) measurable_const (hMix.2 i).1)
  have hR := time_coarsening hn μ B T hb ht Q unitGaussianCost measurable_unitGaussianCost hiT
    (fun i ↦ by
      have h := coarsen_conditioning μ (V i) (T i) (hv i) (ht i) Q code.relayInputFromAuxiliary
        code.measurable_relayInputFromAuxiliary (hMix.2 i).2
      have eq (p) : code.relayInputFromAuxiliary (V i p) = B i p :=
        (code.relay_input_eq_of_auxiliary a b (i, p)).symm
      simp_rw [eq] at h
      exact h)
  have hY := time_coarsening hn μ V Y hv hy Q unitGaussianCost measurable_unitGaussianCost hiY
    (fun i ↦ (hMix.2 i).1)
  have hT := time_coarsening hn μ V T hv ht Q unitGaussianCost measurable_unitGaussianCost hiT
    (fun i ↦ (hMix.2 i).2)
  have hXV := time_coarsening hn μ (fun i p ↦ (X i p, V i p)) T
    (fun i ↦ (hx i).prodMk (hv i)) ht Q unitGaussianCost measurable_unitGaussianCost hiT hTailKL
  rw [hMsg]
  refine ⟨hFin, hXV.1, lagrangian_from_entropy_decomposition hn hw (destinationBlock := L D)
    (relayBlock := L R) (relayTail := conditionalReferenceEntropy
      (μ.map (fun p ↦ ((p.1, D p), R p))) W (blockReferenceCost unitGaussianCost)) ?_ ?_ ?_ ?_ ?_⟩
  · rw [show H + H = Real.log (2 * Real.pi) + 1 by unfold H; ring]
    exact hMI
  · exact (div_le_div_of_nonneg_right hCutD (Nat.cast_nonneg _)).trans hD.2.1
  · exact (div_le_div_of_nonneg_right hCutR (Nat.cast_nonneg _)).trans hR.2.1
  · rw [hMix.1, Finset.sum_sub_distrib, sub_div]
    exact congrArg₂ (· - ·) (hY.2.2 Prod.fst measurable_fst (fun _ _ ↦ rfl))
      (hT.2.2 Prod.fst measurable_fst (fun _ _ ↦ rfl))
  · exact (div_le_div_of_nonneg_right hTail (Nat.cast_nonneg _)).trans hXV.2.1

end RelayCode
end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
