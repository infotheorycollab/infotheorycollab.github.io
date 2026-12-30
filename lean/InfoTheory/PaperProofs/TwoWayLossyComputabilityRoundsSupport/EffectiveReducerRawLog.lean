import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerAtanhPair
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerLogRatios

/-! # Compose the timed atanh expansions with exact base-two ratios -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerRawLog

open RationalRegisters

abbrev Register := ReducerAtanhLoop.Register ⊕ (ReducerAtanhLoop.Register ⊕ Unit)

abbrev first : ReducerAtanhLoop.Register ↪ Register := Function.Embedding.inl
abbrev second : ReducerAtanhLoop.Register ↪ Register :=
  Function.Embedding.inl.trans Function.Embedding.inr

theorem first_ne_second (r s : ReducerAtanhLoop.Register) : first r ≠ second s := Sum.inl_ne_inr

/-- The logarithm ratio routine reads the endpoint fields exactly where the
series machines produce them. No intermediate arithmetic words are copied. -/
def ratioFields : ReducerLogRatios.Register ↪ Register where
  toFun
    | .reduction => .inr (.inr ())
    | .lower => first .sum
    | .upper => first .term
    | .lowerTwo => second .sum
    | .tailTwo => second .term
  inj' := by intro r s h; cases r <;> cases s <;> cases h <;> rfl

/-- The normalized mantissa, exact counter, and term count are canonical input fields. -/
def inputBank (q n : ℚ) (terms : ℕ) : Register → ℚ
  | .inl r => ReducerAtanhLoop.inputBank q terms r
  | .inr (.inl r) => ReducerAtanhLoop.inputBank 2 terms r
  | .inr (.inr ()) => n

def routine (solver : KhachiyanBinarySolver) : Routine (Alphabet solver Register) :=
  (ReducerAtanhPair.routine solver first second).followedBy
    (RoutineTapeEmbedding.routine (registerWiring solver ratioFields) (RationalRegisters.routine solver ReducerLogRatios.instructions))

private noncomputable def expansions (q n : ℚ) (terms : ℕ) (held : Bool → List Bool) : RegisterState Register :=
  ReducerAtanhPair.result first second ⟨inputBank q n terms, held⟩ q 2 terms

private def ratioState (q n : ℚ) (terms : ℕ) (held : Bool → List Bool) : RegisterState ReducerLogRatios.Register :=
  ReducerLogRatios.result n (atanhLogLower terms q) (atanhLogTail terms q)
    (atanhLogLower terms 2) (atanhLogTail terms 2) held

/-- Shared bank after both series and the six exact ratio operations. -/
noncomputable def result (q n : ℚ) (terms : ℕ) (held : Bool → List Bool) : RegisterState Register :=
  let middle := expansions q n terms held
  installed ratioFields middle.bank (ratioState q n terms middle.held)

@[simp] theorem result_lower (q n : ℚ) (terms : ℕ) (held : Bool → List Bool) :
    (result q n terms held).bank (ratioFields .lower) =
    atanhLogLower terms q / (atanhLogLower terms 2 + atanhLogTail terms 2) - n := by
  simp [result, ratioState]

@[simp] theorem result_upper (q n : ℚ) (terms : ℕ) (held : Bool → List Bool) :
    (result q n terms held).bank (ratioFields .upper) =
    (atanhLogLower terms q + atanhLogTail terms q) / atanhLogLower terms 2 - n := by
  simp [result, ratioState]

private theorem compatibleRatios (q n : ℚ) (terms : ℕ) (held : Bool → List Bool) (r : ReducerLogRatios.Register) :
    (expansions q n terms held).bank (ratioFields r) =
      ReducerLogRatios.input n (atanhLogLower terms q) (atanhLogTail terms q)
        (atanhLogLower terms 2) (atanhLogTail terms 2) r := by
  cases r
  · exact ReducerAtanhPair.result_other first second ⟨inputBank q n terms, held⟩ q 2 terms
      (by simp [first, ratioFields]) (by simp [second, ratioFields])
  · exact (ReducerAtanhPair.result_first first second ⟨inputBank q n terms, held⟩ q 2 terms .sum
      first_ne_second).trans (ReducerAtanhLoop.result_sum q terms)
  · exact (ReducerAtanhPair.result_first first second ⟨inputBank q n terms, held⟩ q 2 terms .term
      first_ne_second).trans (ReducerAtanhLoop.result_tail q terms)
  · exact (ReducerAtanhPair.result_second first second ⟨inputBank q n terms, held⟩ q 2 terms .sum).trans
      (ReducerAtanhLoop.result_sum 2 terms)
  · exact (ReducerAtanhPair.result_second first second ⟨inputBank q n terms, held⟩ q 2 terms .term).trans
      (ReducerAtanhLoop.result_tail 2 terms)

def ratioHeight (B terms : ℕ) : ℕ :=
  ReducerAtanhLoop.visitHeight B terms + atanhTermHeight B terms + (4 * B + 6)

/-- The actual ratio stages run in polynomial time in the initial word width
and the common truncation count. Their output is ready for outward rounding. -/
noncomputable def inTime (solver : KhachiyanBinarySolver) {q n : ℚ} {B : ℕ}
    (hq : BernsteinRatHeight q B) (hn : BernsteinRatHeight n B) (h₂ : BernsteinRatHeight 2 B)
    (terms : ℕ) (held : Bool → List Bool)
    (hHeld : ∀ side, (held side).length ≤ 4 * ReducerAtanhLoop.visitHeight B terms + 7) :
    (routine solver).Runs (memory solver ⟨inputBank q n terms, held⟩) (memory solver (result q n terms held))
      ((ReducerAtanhPair.clockBound solver B terms + ReducerAtanhPair.clockBound solver B terms) +
        (6 * stepBudget solver (64 * (ratioHeight B terms + 1)) + 1)) := by
  let RHeight := ratioHeight B terms
  let start : RegisterState Register := ⟨inputBank q n terms, held⟩
  let middle := expansions q n terms held
  have hLo {p : ℚ} (hp : BernsteinRatHeight p B) : BernsteinRatHeight (atanhLogLower terms p) RHeight :=
    (atanhPartialSum_height hp (show terms ≤ terms by rfl)).mono (by
      unfold RHeight ratioHeight ReducerAtanhLoop.visitHeight
      have hm : terms * (atanhTermHeight B terms + 1) ≤ (terms + 1) * (atanhTermHeight B terms + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_succ terms)
      omega)
  have hTail {p : ℚ} (hp : BernsteinRatHeight p B) : BernsteinRatHeight (atanhLogTail terms p) RHeight :=
    (atanhLogTail_height hp terms).mono (by unfold RHeight ratioHeight; omega)
  have hN : BernsteinRatHeight n RHeight := hn.mono (by unfold RHeight ratioHeight; omega)
  have hMiddle : ∀ side, (middle.held side).length ≤ 4 * RHeight + 7 := by
    intro side
    have hb := ReducerAtanhPair.held_after h₂ terms side
    unfold RHeight ratioHeight
    exact hb.trans (by omega)
  have hSeries := ReducerAtanhPair.inTime solver first second first_ne_second start hq h₂ terms
    (fun _ => rfl) (fun _ => rfl) hHeld
  have hRatios := registerRunFromInTime solver ratioFields (RationalRegisters.routine solver ReducerLogRatios.instructions)
    middle (ReducerLogRatios.ratiosInTime solver n (atanhLogLower terms q) (atanhLogTail terms q)
      (atanhLogLower terms 2) (atanhLogTail terms 2) middle.held hN (hLo hq) (hTail hq) (hLo h₂) (hTail h₂) hMiddle)
    (compatibleRatios q n terms held) rfl
  simpa only [routine, result, ratioState, start, middle, RHeight] using Routine.followedByInTime _ _ hSeries hRatios

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerRawLog
