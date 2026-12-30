import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.RelayMixedHistory
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.MixedHistoryAuxiliary

/-! The code-level mixed entropy identity with the printed auxiliary. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity.RelayCode

open InfoTheory MimoIcConstantDof

variable {n M : ℕ}

/-- The mixed-history telescope written with the padded auxiliary, together
with the finite reference costs of both observations conditioned on it. -/
theorem relay_mixed_history_entropy_with_auxiliary (code : RelayCode (n + 1) M)
    (a b : ℝ) (hM : 0 < M) {P₁ P₂ : ℝ} (hPow : code.RespectsPowers a P₁ P₂) :
    let Q := gaussianReal 0 1
    let B := (awgnNoise (n + 1) 1).prod (awgnNoise (n + 1) 1)
    let μ := (uniformFin hM).toMeasure.prod B
    let relay (p : Fin M × OutputPair (n + 1)) := code.relayOutput a p.1 p.2.1
    let dest (p : Fin M × OutputPair (n + 1)) := code.destinationOutput a b p.1 p.2.1 p.2.2
    let auxiliary (i : Fin (n + 1)) (p : Fin M × OutputPair (n + 1)) := code.sampleAuxiliary a b (i, p.1, p.2.1, p.2.2)
    let H (f : (Fin M × OutputPair (n + 1)) → Fin (n + 1) → ℝ) :=
      (∫ y, ∑ j, unitGaussianCost (y j) ∂(μ.map f)) - (klDiv (μ.map f) (awgnNoise (n + 1) 1)).toReal
    (H dest - H relay = ∑ i : Fin (n + 1),
      (conditionalReferenceEntropy (μ.map (fun p ↦ (auxiliary i p, dest p i))) Q unitGaussianCost -
        conditionalReferenceEntropy (μ.map (fun p ↦ (auxiliary i p, relay p i))) Q unitGaussianCost)) ∧
    (∀ i, conditionalReferenceKL (μ.map (fun p ↦ (auxiliary i p, dest p i))) Q ≠ ⊤ ∧
      conditionalReferenceKL (μ.map (fun p ↦ (auxiliary i p, relay p i))) Q ≠ ⊤) := by
  intro Q B μ relay dest auxiliary H
  let ν (k : ℕ) := μ.map (mixedBlockOutput relay dest k)
  have hm := code.measurable_outputs_on_message a b
  have hr : Measurable relay := measurable_fst.comp hm
  have hd : Measurable dest := measurable_snd.comp hm
  have hMeas (k : ℕ) : Measurable (mixedBlockOutput relay dest k) := by
    apply measurable_pi_iff.mpr
    intro j
    unfold mixedBlockOutput
    by_cases hj : j.val < k
    · simp only [hj, ite_true]
      exact (measurable_pi_apply j).comp hr
    · simp only [hj, ite_false]
      exact (measurable_pi_apply j).comp hd
  have hKL (k : ℕ) : klDiv (ν k) (Measure.pi (fun _ : Fin (n + 1) ↦ Q)) ≠ ⊤ :=
    mixed_block_kl_finite μ relay dest hr hd Q (code.outputs_marginal_kl_finite a b hM hPow) k
  have hRest (i : Fin (n + 1)) (p : Fin M × OutputPair (n + 1)) (j : Fin n) :
      mixedBlockOutput relay dest (i.val + 1) p (i.succAbove j) = mixedBlockRest relay dest i p j := by
    have hNe : (i.succAbove j).val ≠ i.val := fun h ↦ Fin.succAbove_ne i j (Fin.ext h)
    have hCut : (i.succAbove j).val < i.val + 1 ↔ (i.succAbove j).val < i.val := by omega
    simp [mixedBlockRest, mixedBlockOutput, hCut]
  have hKernels (i : Fin (n + 1)) :
      conditionalReferenceKL (μ.map (fun p ↦ (mixedBlockRest relay dest i p, dest p i))) Q ≠ ⊤ ∧
        conditionalReferenceKL (μ.map (fun p ↦ (mixedBlockRest relay dest i p, relay p i))) Q ≠ ⊤ := by
    haveI : ∀ k : ℕ, IsProbabilityMeasure (ν k) := fun k ↦
      (Measure.isProbabilityMeasure_map_iff (hMeas k).aemeasurable).mpr inferInstance
    have hCoord (k : ℕ) := block_coordinate_referenceKL_finite i Q (ν k) (hKL k)
    have hSplit : Measurable (fun z : Fin (n + 1) → ℝ ↦ (fun j ↦ z (i.succAbove j), z i)) :=
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i.succAbove j)).prodMk (measurable_pi_apply i)
    constructor
    · have h := hCoord i.val
      dsimp only [ν] at h
      rw [Measure.map_map hSplit (hMeas _)] at h
      convert h using 3
      funext p
      refine Prod.ext rfl ?_
      simp [mixedBlockOutput]
    · have h := hCoord (i.val + 1)
      dsimp only [ν] at h
      rw [Measure.map_map hSplit (hMeas _)] at h
      convert h using 3
      funext p
      exact Prod.ext (funext (fun j ↦ (hRest i p j).symm)) (by simp [mixedBlockOutput])
  have hWithAux (i : Fin (n + 1)) (y : (Fin M × OutputPair (n + 1)) → ℝ) (hy : Measurable y)
      (hFin : conditionalReferenceKL (μ.map (fun p ↦ (mixedBlockRest relay dest i p, y p))) Q ≠ ⊤) :
      conditionalReferenceEntropy (μ.map (fun p ↦ (mixedBlockRest relay dest i p, y p))) Q unitGaussianCost =
        conditionalReferenceEntropy (μ.map (fun p ↦ (auxiliary i p, y p))) Q unitGaussianCost :=
    (mixed_auxiliary_entropy_and_finiteness μ relay dest i hr hd y hy Q unitGaussianCost hFin).2
  refine ⟨?_, ?_⟩
  · refine (code.relay_mixed_history_entropy a b hM hPow).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg₂ (· - ·) (hWithAux i _ ((measurable_pi_apply i).comp hd) (hKernels i).1)
      (hWithAux i _ ((measurable_pi_apply i).comp hr) (hKernels i).2)
  · intro i
    exact ⟨(mixed_auxiliary_entropy_and_finiteness μ relay dest i hr hd _ ((measurable_pi_apply i).comp hd)
        Q unitGaussianCost (hKernels i).1).1,
      (mixed_auxiliary_entropy_and_finiteness μ relay dest i hr hd _ ((measurable_pi_apply i).comp hr)
        Q unitGaussianCost (hKernels i).2).1⟩

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity.RelayCode
