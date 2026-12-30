import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarMemorylessSigns
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.SscOperationCount
import Mathlib.MeasureTheory.Measure.Real

/-! A block-error bound from the independent BMS laws at the visited Rate-1 nodes. -/

open scoped BigOperators
open MeasureTheory Set

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- All genie-aided hard decisions have strictly positive likelihood after alignment. -/
def alignedSuccess : {m : ℕ} → PrunedCircuit m → LikelihoodDifference m → Prop
  | _, .zero _, _ => True
  | _, .wires _, y => ∀ i, 0 < y i
  | _, .mixed left right, y =>
    alignedSuccess left (likelihoodMinus y) ∧ alignedSuccess right (likelihoodPlus y (fun _ => false))

private theorem likelihoodMinus_measurable (m : ℕ) :
    Measurable (likelihoodMinus : LikelihoodDifference (m + 1) → LikelihoodDifference m) :=
  measurable_pi_iff.mpr fun _ => (measurable_pi_apply _).mul (measurable_pi_apply _)

private theorem likelihoodPlusZero_measurable (m : ℕ) :
    Measurable (fun y : LikelihoodDifference (m + 1) => likelihoodPlus y (fun _ => false)) := by
  apply measurable_pi_iff.mpr
  intro i
  have h : Measurable (fun p : ℝ × ℝ => normalizePlus p.1 p.2) := by unfold normalizePlus; fun_prop
  change Measurable ((fun p : ℝ × ℝ => normalizePlus p.1 p.2) ∘
    (fun y : LikelihoodDifference (m + 1) => (y (Fin.cons false i), y (Fin.cons true i))))
  have hL : Measurable (fun y : LikelihoodDifference (m + 1) => y (Fin.cons false i)) := measurable_pi_apply _
  have hR : Measurable (fun y : LikelihoodDifference (m + 1) => y (Fin.cons true i)) := measurable_pi_apply _
  exact h.comp (hL.prodMk hR)

private theorem alignedSuccess_measurable {m : ℕ} (c : PrunedCircuit m) :
    MeasurableSet {y | alignedSuccess c y} := by
  induction c with
  | zero => simp [alignedSuccess]
  | wires m =>
    have hs : {y | alignedSuccess (.wires m) y} = ⋂ i : Word m, (Function.eval i) ⁻¹' Ioi (0 : ℝ) := by
      ext y
      simp [alignedSuccess]
    rw [hs]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioi
  | @mixed m left right ihL ihR =>
    change MeasurableSet ((likelihoodMinus ⁻¹' {y | alignedSuccess left y}) ∩
      ((fun y => likelihoodPlus y (fun _ => false)) ⁻¹' {y | alignedSuccess right y}))
    exact ((likelihoodMinus_measurable m) ihL).inter ((likelihoodPlusZero_measurable m) ihR)

theorem geniePositive_iff_alignedSuccess {m : ℕ} (c : PrunedCircuit m) (x : BecMessage c)
    (y : LikelihoodDifference m) :
    geniePositive c x y ↔ alignedSuccess c (alignLikelihood (becEncodeMessage c x) y) := by
  induction c with
  | zero => rfl
  | wires => rfl
  | mixed left right ihL ihR =>
    simp only [geniePositive, alignedSuccess, becEncodeMessage, ← likelihoodMinus_align, ← likelihoodPlus_align]
    exact and_congr (ihL _ _) (ihR _ _)

/-- The overlap at each maximal Rate-1 node is below the common threshold. -/
def activeNodeOverlapBelow : {m : ℕ} → PrunedCircuit m → ProbabilityMeasure OverlapLabel → ℝ → Prop
  | _, .zero _, _, _ => True
  | _, .wires _, μ, τ => mixtureOverlap μ ≤ τ
  | _, .mixed left right, μ, τ =>
    activeNodeOverlapBelow left (minusOverlapMixture μ) τ ∧ activeNodeOverlapBelow right (plusOverlapMixture μ) τ

private theorem memorylessSigns_signError {μ : ProbabilityMeasure OverlapLabel} {m : ℕ} (i : Word m) :
    (memorylessSigns (signedBscMeasure μ).toMeasure m).real ((Function.eval i) ⁻¹' Iic (0 : ℝ)) ≤ mixtureOverlap μ := by
  have hmap : (memorylessSigns (signedBscMeasure μ).toMeasure m).map (Function.eval i) =
      (signedBscMeasure μ).toMeasure :=
    (measurePreserving_eval (fun _ : Word m => (signedBscMeasure μ).toMeasure) i).map_eq
  simp only [measureReal_def]
  rw [← Measure.map_apply (measurable_pi_apply i) measurableSet_Iic, hmap]
  exact signedBscMeasure_nonpositive_le_overlap μ

theorem memorylessSigns_genieFailure_le {m : ℕ} (c : PrunedCircuit m) (μ : ProbabilityMeasure OverlapLabel)
    (τ : ℝ) (h : activeNodeOverlapBelow c μ τ) :
    (memorylessSigns (signedBscMeasure μ).toMeasure m).real {y | ¬alignedSuccess c y} ≤
      (c.sscSignChecks : ℝ) * τ := by
  classical
  induction c generalizing μ with
  | zero => simp [alignedSuccess, PrunedCircuit.sscSignChecks]
  | wires m =>
    have hset : {y | ¬alignedSuccess (.wires m) y} = ⋃ i : Word m, (Function.eval i) ⁻¹' Iic (0 : ℝ) := by
      ext y
      simp [alignedSuccess, not_forall]
    rw [hset]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc
      _ ≤ ∑ _i : Word m, τ := Finset.sum_le_sum fun i _ => (memorylessSigns_signError i).trans h
      _ = _ := by simp [PrunedCircuit.sscSignChecks, nsmul_eq_mul]
  | @mixed m left right ihL ihR =>
    let law := memorylessSigns (signedBscMeasure μ).toMeasure (m + 1)
    let B₀ := {y | ¬alignedSuccess left y}
    let B₁ := {y | ¬alignedSuccess right y}
    have hset : {y | ¬alignedSuccess (.mixed left right) y} =
        (likelihoodMinus ⁻¹' B₀) ∪ ((fun y => likelihoodPlus y (fun _ => false)) ⁻¹' B₁) := by
      ext y
      simp only [mem_ofPred_eq, alignedSuccess, mem_union, mem_preimage, B₀, B₁, not_and_or]
    have hL : law.real (likelihoodMinus ⁻¹' B₀) = (memorylessSigns
        (signedBscMeasure (minusOverlapMixture μ)).toMeasure m).real B₀ := by
      have hs : MeasurableSet B₀ := (alignedSuccess_measurable left).compl
      simp only [measureReal_def]
      rw [← Measure.map_apply (likelihoodMinus_measurable m) hs]
      rw [show law.map likelihoodMinus = _ from memorylessSigns_minus μ m]
    have hR : law.real ((fun y => likelihoodPlus y (fun _ => false)) ⁻¹' B₁) = (memorylessSigns
        (signedBscMeasure (plusOverlapMixture μ)).toMeasure m).real B₁ := by
      have hs : MeasurableSet B₁ := (alignedSuccess_measurable right).compl
      simp only [measureReal_def]
      rw [← Measure.map_apply (likelihoodPlusZero_measurable m) hs]
      rw [show law.map (fun y => likelihoodPlus y (fun _ => false)) = _ from memorylessSigns_plus μ m]
    rw [hset]
    refine (measureReal_union_le _ _).trans ?_
    calc
      _ = _ := by rw [hL, hR]
      _ ≤ (left.sscSignChecks : ℝ) * τ + (right.sscSignChecks : ℝ) * τ := add_le_add (ihL _ h.1) (ihR _ h.2)
      _ = _ := by simp [PrunedCircuit.sscSignChecks, Nat.cast_add, add_mul]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
