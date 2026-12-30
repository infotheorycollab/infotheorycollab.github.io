import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerThresholds
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterSequence

/-! # Execute the fixed zero-face threshold candidate on canonical rational registers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerThresholds

open RationalRegisters

/-- A height cap for fixed-length straight-line arithmetic. The exponential
factor counts the fixed number of instructions, not the input bit length. -/
theorem shortSequenceFits {R : Type} [DecidableEq R] (code : List (Instruction R))
    (start : RegisterState R) {H B : ℕ}
    (hBank : ∀ r, BernsteinRatHeight (start.bank r) H)
    (hHeld : ∀ side, (start.held side).length ≤ 4 * H + 7)
    (hBudget : 2 ^ code.length * (H + 1) ≤ B) :
    Routine.validTrace (fun i s => s.next i) (Fits B) code start := by
  induction code generalizing H start with
  | nil => simp [Routine.validTrace]
  | cons i more ih =>
    have hHB : H ≤ B := by
      have h := Nat.mul_le_mul_right (H + 1) (Nat.one_le_two_pow (n := (i :: more).length))
      simp only [Nat.one_mul] at h
      exact (Nat.le_succ H).trans (h.trans hBudget)
    have hx := hBank i.left
    have hy := hBank i.right
    have hDst := hBank i.destination
    refine ⟨⟨hx.mono hHB, hy.mono hHB, hDst.mono hHB, fun side => (hHeld side).trans (by omega)⟩, ?_⟩
    have hOutput : BernsteinRatHeight (i.op.eval (start.bank i.left) (start.bank i.right)) (2 * H + 1) := by
      have operands : AtanhArithmeticStep.InputsFit H ⟨i.op, start.bank i.left, start.bank i.right⟩ := ⟨hx, hy⟩
      simpa only [AtanhArithmeticStep.value, two_mul] using operands.value
    have hNext : ∀ r, BernsteinRatHeight ((start.next i).bank r) (2 * H + 1) := by
      intro r
      change BernsteinRatHeight (i.execute start.bank r) _
      by_cases hr : r = i.destination
      · subst r
        rw [Instruction.execute_destination]
        exact hOutput
      · rw [Instruction.execute_other i start.bank hr]
        exact (hBank r).mono (by omega)
    have hNextHeld : ∀ side, ((start.next i).held side).length ≤ 4 * (2 * H + 1) + 7 := by
      intro side
      cases side
      · change (encodeRational (start.bank i.left)).length ≤ _
        rw [encodeRational_length]
        exact (hx.mono (by omega : H ≤ 2 * H + 1)).bitLength_le
      · change (encodeRational (start.bank i.right)).length ≤ _
        rw [encodeRational_length]
        exact (hy.mono (by omega : H ≤ 2 * H + 1)).bitLength_le
    refine ih (start.next i) hNext hNextHeld ?_
    calc
      2 ^ more.length * (2 * H + 1 + 1) = 2 ^ (i :: more).length * (H + 1) := by
        simp only [List.length_cons, pow_succ]
        ring
      _ ≤ B := hBudget

private theorem loaded_height (K pmin dmin cap γ : ℚ) (J H : ℕ)
    (hK : BernsteinRatHeight K H) (hp : BernsteinRatHeight pmin H)
    (hd : BernsteinRatHeight dmin H) (hCap : BernsteinRatHeight cap H)
    (hγ : BernsteinRatHeight γ H) (hJ : BernsteinRatHeight (J : ℚ) H) :
    ∀ r, BernsteinRatHeight (loaded K pmin dmin cap γ J r) (H + 3) := by
  intro r
  have hH : H ≤ H + 3 := Nat.le_add_right _ _
  have h3 : 3 ≤ H + 3 := Nat.le_add_left _ _
  cases r
  · exact hK.mono hH
  · exact hp.mono hH
  · exact hd.mono hH
  · exact hCap.mono hH
  · exact hγ.mono hH
  · exact hJ.mono hH
  all_goals
    apply BernsteinRatHeight.mono _ h3
    simp [loaded, BernsteinRatHeight]

/-- The exact arithmetic calculation of the relaxation candidate takes thirteen
compiled binary instructions, with a common width linear in the input height. -/
def candidateInTime (solver : KhachiyanBinarySolver) (K pmin dmin cap γ : ℚ) (J H : ℕ)
    (hK : BernsteinRatHeight K H) (hp : BernsteinRatHeight pmin H)
    (hd : BernsteinRatHeight dmin H) (hCap : BernsteinRatHeight cap H)
    (hγ : BernsteinRatHeight γ H) (hJ : BernsteinRatHeight (J : ℚ) H) :
    let start := RegisterState.loaded (loaded K pmin dmin cap γ J)
    (routine solver instructions).Runs (memory solver start) (memory solver (sequenceResult instructions start))
      (13 * stepBudget solver (8192 * (H + 4)) + 1) := by
  let start := RegisterState.loaded (loaded K pmin dmin cap γ J)
  have hTrace : Routine.validTrace (fun i s => s.next i) (Fits (8192 * (H + 4))) instructions start :=
    shortSequenceFits instructions start
      (loaded_height K pmin dmin cap γ J H hK hp hd hCap hγ hJ)
      (fun _ => Nat.zero_le _)
      (by rw [instructions_length]; rfl)
  simpa only [instructions_length] using sequenceInPolynomialTime solver instructions start hTrace

theorem candidateBank (K pmin dmin cap γ : ℚ) (J : ℕ) :
    (sequenceResult instructions (RegisterState.loaded (loaded K pmin dmin cap γ J))).bank =
      result K pmin dmin cap γ J :=
  sequenceResult_bank _ _

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerThresholds
