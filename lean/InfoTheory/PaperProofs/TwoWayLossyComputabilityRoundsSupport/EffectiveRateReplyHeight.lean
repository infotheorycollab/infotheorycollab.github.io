import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReplyReduce
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRatePostprocessBudget
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinOriginalClockPieces

/-! # Common reducer height from the binary size and the verified Bernstein grid scale -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyReduce

open InfoTheory RationalRegisters.BernsteinTiming
open RationalRegisters.BernsteinFieldProgram (requestCoefficientPolynomial requestCoefficientPolynomial_eval)
open scoped BigOperators

theorem height_of_grid (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] {S : ℕ} (mesh : I.GridMeshBound S)
    (hk : 0 < I.k) (hl : 0 < I.l) (hd : 1 ≤ (I.k - 1) + (I.l - 1))
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (hd₁ : ∀ x x', 0 ≤ I.d₁ x x') (hd₂ : ∀ y y', 0 ≤ I.d₂ y y')
    (hz₁ : ∀ x, I.d₁ x x = 0) (hz₂ : ∀ y, I.d₂ y y = 0)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ1 : I.tolerance ≤ 1) :
    Height solver I (I.gridFoldOperandHeight solver S) := by
  obtain ⟨hp, _, _, _, _, ht⟩ := I.binaryInput_heights
  have hK : BernsteinRatHeight (multiplier I) (I.k * I.l) :=
    BernsteinRatHeight.natCast Nat.lt_two_pow_self.le
  have hCP := cutSetApproximation_height hγ hp ht
  simp only [Fintype.card_fin] at hCP
  have hs₁ := (Nat.le_succ _).trans mesh.axis₁
  have hs₂ := (Nat.le_succ _).trans mesh.axis₂
  have zero : (0, 0) ∈ I.penaltyGrid := (RationalTwoWayInput.solverRequestPoints_mem (I := I)).mp List.mem_cons_self
  obtain ⟨_, _, _, hD₁, hD₂⟩ := I.gridOperand_heights zero hs₁ hs₂
  let B := I.binaryEncoding.length
  let source := I.k * I.l + residualEntropyHeight I.k I.l (B + 5) (B + I.k * I.l)
  let operand := I.gridOperandHeight S
  let reply := I.gridReplyHeightCap solver S
  have hBody : source + operand ≤ I.gridFoldOperandHeight solver S := Nat.le_add_right (source + operand) reply
  have hSource : source ≤ I.gridFoldOperandHeight solver S := (Nat.le_add_right source operand).trans hBody
  have hOperand : operand ≤ I.gridFoldOperandHeight solver S := (Nat.le_add_left operand source).trans hBody
  have hMultiplier : I.k * I.l ≤ source := Nat.le_add_right _ _
  have hReplyWidth : reply ≤ I.gridFoldOperandHeight solver S := Nat.le_add_left reply (source + operand)
  refine ⟨hK.mono (hMultiplier.trans hSource), hCP.mono hSource,
    hD₁.mono hOperand, hD₂.mono hOperand, ?_⟩
  intro p hp
  have pg := (RationalTwoWayInput.solverRequestPoints_mem (I := I)).mp hp
  obtain ⟨h₁, h₂, _⟩ := I.gridOperand_heights pg hs₁ hs₂
  have hReply := mesh.reply_height_bound solver hk hl hd hP0 hP1 hd₁ hd₂ hz₁ hz₂ hD hγ hγ1 pg
  exact ⟨h₁.mono hOperand, h₂.mono hOperand, hReply.mono hReplyWidth⟩

private noncomputable def residualClock (k l : ℕ) (precision B : Poly) : Poly :=
  MvPolynomial.C (k * l + k + l) * (precision + 2 * (MvPolynomial.C (k + l + 1) * (B + 1)) + 5) + 3

private theorem residualClock_eval (x : Fin 2 → ℕ) (k l : ℕ) (precision B : Poly) :
    MvPolynomial.eval x (residualClock k l precision B) =
      residualEntropyHeight k l (MvPolynomial.eval x precision) (MvPolynomial.eval x B) := by
  simp [residualClock, residualEntropyHeight]

/-- The common reducer word-height cap is polynomial in the binary length and mesh scale. -/
noncomputable def heightClock (solver : KhachiyanBinarySolver) (k l : ℕ) (S B : Poly) : Poly :=
  let d := (k - 1) + (l - 1)
  let K := MvPolynomial.C (k * l)
  let operands := 2 * S + 26 * (B + K + 1) + 82
  let w := requestCoefficientPolynomial k l operands S
  let v := S ^ d
  let r := 2 * v + v * (1 + 2 * v)
  let bits := 2 * (v + r) + 2 + (v + r * (v + 1)) * w
  let steps := MvPolynomial.C solver.prefactor * (v + r + w + 1) ^ solver.degree
  K + residualClock k l (B + 5) (B + K) + operands +
    (bits + steps * MvPolynomial.C (tm2PushBound solver.machine.tm))

theorem heightClock_eval (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (x : Fin 2 → ℕ) (S B : Poly) (hB : MvPolynomial.eval x B = I.binaryEncoding.length) :
    MvPolynomial.eval x (heightClock solver I.k I.l S B) =
      I.gridFoldOperandHeight solver (MvPolynomial.eval x S) := by
  simp [heightClock, residualClock_eval, requestCoefficientPolynomial_eval, hB,
    RationalTwoWayInput.gridFoldOperandHeight, RationalTwoWayInput.gridOperandHeight,
    RationalTwoWayInput.gridReplyHeightCap, RationalTwoWayInput.gridInputTapeCap,
    RationalTwoWayInput.gridSolverStepCap, RationalTwoWayInput.gridProgramBitWidth,
    RationalTwoWayInput.gridProgramVariables, RationalTwoWayInput.gridProgramRows]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyReduce
