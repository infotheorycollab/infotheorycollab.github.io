import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBinaryEstimator
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPSolverExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveDualPostprocess

/-! # Execute the rational estimator with the cited binary LP machine -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory
open scoped BigOperators

namespace RationalTwoWayInput

/-- Execute every subprogram with its finite machine fuel and decode its exact rational reply. -/
def solveByMachine (I : RationalTwoWayInput) (solver : KhachiyanBinarySolver) : ℚ :=
  if hk : 0 < I.k then
    if hl : 0 < I.l then
      if I.k = 1 ∧ I.l = 1 then 0
      else
        letI : Nonempty (Fin I.k) := ⟨⟨0, hk⟩⟩
        letI : Nonempty (Fin I.l) := ⟨⟨0, hl⟩⟩
        (rationalDualPostprocess (I.k * I.l : ℕ) (cutSetApproximation I.tolerance I.p)
          I.penaltyCutoff I.Dmax I.tolerance I.interiorBudget
          (fun lam => (solver.execute (I.programAt lam)).getD 0)).value
    else 0
  else 0

theorem solveByMachine_eq (I : RationalTwoWayInput) (solver : KhachiyanBinarySolver)
    (hk : 0 < I.k) (hl : 0 < I.l)
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (hd₁ : ∀ x x', 0 ≤ I.d₁ x x') (hd₂ : ∀ y y', 0 ≤ I.d₂ y y')
    (hz₁ : ∀ x, I.d₁ x x = 0) (hz₂ : ∀ y, I.d₂ y y = 0)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ1 : I.tolerance ≤ 1) :
    I.solveByMachine solver = I.solve solver := by
  simp only [solveByMachine, solve, dif_pos hk, dif_pos hl]
  split_ifs with hsingle
  · rfl
  have hdim : 1 ≤ (I.k - 1) + (I.l - 1) := by omega
  letI : Nonempty (Fin I.k) := ⟨⟨0, hk⟩⟩
  letI : Nonempty (Fin I.l) := ⟨⟨0, hl⟩⟩
  rw [rationalDualPostprocess_value]
  unfold rationalDualEstimate
  refine Finset.sup'_congr _ rfl fun g hg => ?_
  obtain ⟨hF, hB, _⟩ := I.programAt_correct solver hk hl hdim hP0 hP1 hd₁ hd₂ hz₁ hz₂ hD hγ hγ1 g hg
  simp only [solver.execute_eq _ hF hB, Option.getD_some]

end RationalTwoWayInput

/-- The finite binary-input estimator using the finite-step LP machine implementation. -/
def executeRateBinary (solver : KhachiyanBinarySolver) (bits : List Bool) : Option (List Bool) :=
  match RationalTwoWayInput.decodeBinary bits with
  | some (I, []) => some (encodeRational (I.solveByMachine solver))
  | _ => none

/-- The output of executing the binary estimator encodes a rational within the input tolerance. -/
theorem executeRateBinary_error (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l)
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (hd₁ : ∀ x x', 0 ≤ I.d₁ x x') (hd₂ : ∀ y y', 0 ≤ I.d₂ y y')
    (hz₁ : ∀ x, I.d₁ x x = 0) (hz₂ : ∀ y, I.d₂ y y = 0)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ1 : I.tolerance ≤ 1) :
    letI : Nonempty (Fin I.k) := ⟨⟨0, hk⟩⟩
    letI : Nonempty (Fin I.l) := ⟨⟨0, hl⟩⟩
    let P := probDistOfRationals I.p hP0 hP1
    let d₁ : Fin I.k → Fin I.k → ℝ := fun x x' => I.d₁ x x'
    let d₂ : Fin I.l → Fin I.l → ℝ := fun y y' => I.d₂ y y'
    ∃ q : ℚ, executeRateBinary solver I.binaryEncoding = some (encodeRational q) ∧
      |(q : ℝ) - rSumStar P d₁ d₂ ((I.D.1 : ℝ), (I.D.2 : ℝ))| ≤ (I.tolerance : ℝ) := by
  have h := I.decodeBinary_encode []
  rw [List.append_nil] at h
  refine ⟨I.solve solver, ?_, I.solve_error solver hk hl hP0 hP1 hd₁ hd₂ hz₁ hz₂ hD hγ hγ1⟩
  simp [executeRateBinary, h, I.solveByMachine_eq solver hk hl hP0 hP1 hd₁ hd₂ hz₁ hz₂ hD hγ hγ1]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
