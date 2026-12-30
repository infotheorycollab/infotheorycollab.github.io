import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalTotals
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinBoxFields

/-! # Compute the exact rational Bernstein majorant right-hand side -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminal

open ReducerEntropyLayout (sum)

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l : ℕ}

structure Layout (k l : ℕ) (R : Type) where
  totals : Register k l ↪ R
  finish : BernsteinBoxFields.Register ↪ R
  joint : finish .joint = totals (entropy (sum 0))
  col : finish .columnEntropy = totals (entropy (sum 1))
  row : finish .rowEntropy = totals (entropy (sum 2))
  left : finish .loss₁ = totals lossLeft
  right : finish .loss₂ = totals lossRight

private def finishCode : List (Instruction BernsteinBoxFields.Register) :=
  BernsteinBoxFields.rewardCode ++ BernsteinBoxFields.rhsCode .majorant

def rhsRoutine (solver : KhachiyanBinarySolver) (a : Layout k l R) (ix : Fin k) (iy : Fin l) : Routine (Alphabet solver R) :=
  (RoutineTapeEmbedding.routine (registerWiring solver a.totals) (routine solver ix iy)).followedBy
    (RoutineTapeEmbedding.routine (registerWiring solver a.finish) (RationalRegisters.routine solver finishCode))

noncomputable def totalsOnBank (a : Layout k l R) (s : RegisterState R) (ix : Fin k) (iy : Fin l) (H bits : ℕ) :
    RegisterState R :=
  installed a.totals s.bank (output (read a.totals s) ix iy H bits)

noncomputable def rhsOutput (a : Layout k l R) (s : RegisterState R) (ix : Fin k) (iy : Fin l) (H bits : ℕ) :
    RegisterState R :=
  let z := totalsOnBank a s ix iy H bits
  installed a.finish z.bank (sequenceResult finishCode (read a.finish z))

def finishWrites : List BernsteinBoxFields.Register := [.reward, .productWork, .rankDifference, .output]

omit [Fintype R] in
theorem rhsOutput_other (a : Layout k l R) (s : RegisterState R) (ix : Fin k) (iy : Fin l) (H bits : ℕ)
    (r : R) (outsideTotals : r ∉ Set.range a.totals) (outsideWrites : r ∉ finishWrites.map a.finish) :
    (rhsOutput a s ix iy H bits).bank r = s.bank r := by
  let z := totalsOnBank a s ix iy H bits
  have totals : z.bank r = s.bank r := installed_other a.totals _ _ outsideTotals
  change (installed a.finish z.bank (sequenceResult finishCode (read a.finish z))).bank r = _
  by_cases used : r ∈ Set.range a.finish
  · obtain ⟨x, rfl⟩ := used
    rw [installed_at]
    have keep : x ∉ finishWrites := fun h => outsideWrites (List.mem_map_of_mem h)
    have localEq : (sequenceResult finishCode (read a.finish z)).bank x = (read a.finish z).bank x := by
      apply sequenceResult_other
      intro op h hit
      apply keep
      have written : op.destination ∈ finishWrites := by
        simp only [finishCode, BernsteinBoxFields.rewardCode, BernsteinBoxFields.rhsCode, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact hit.symm ▸ written
    exact localEq.trans totals
  · rw [installed_other a.finish _ _ used]
    exact totals

def rhsWidth (solver : KhachiyanBinarySolver) (k l B H bits : ℕ) : ℕ :=
  let C := B + (budgets solver k l B H bits).2
  C + listHeight 11 C

def rhsTime (solver : KhachiyanBinarySolver) (k l B H bits : ℕ) : ℕ :=
  let z := budgets solver k l B H bits
  z.1 + (11 * stepBudget solver (listHeight 11 (B + z.2)) + 1)

structure FinishInputs (a : Layout k l R) (s : RegisterState R) (ε : ℚ) (penalty : ℚ × ℚ) : Prop where
  two : s.bank (a.finish .two) = 2
  eps : s.bank (a.finish .epsilon) = ε
  eight : s.bank (a.finish .eight) = 8
  pen₁ : s.bank (a.finish .penalty₁) = penalty.1
  pen₂ : s.bank (a.finish .penalty₂) = penalty.2

omit [DecidableEq R] [Fintype R] in
private theorem finish_exact [Nonempty (Fin k)] [Nonempty (Fin l)] (a : Layout k l R)
    (z : RegisterState R) (v : RegisterState (Register k l)) (w : Fin k → Fin l → ℚ)
    (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ) (penalty : ℚ × ℚ) (ε : ℚ) (bits : ℕ)
    (h : Totals v w dx dy bits) (fromTotals : ∀ r, z.bank (a.totals r) = v.bank r)
    (load : FinishInputs a z ε penalty) :
    (sequenceResult finishCode (read a.finish z)).bank .output =
      -(terminalRewardUpper bits w dx dy penalty + ε / 8) := by
  let localState := read a.finish z
  have atJoint : localState.bank .joint = finiteEntropyUpper bits (rationalJoint w) := by
    change z.bank (a.finish .joint) = _
    rw [a.joint, fromTotals, h.joint]
  have atCol : localState.bank .columnEntropy = finiteEntropyLower bits (rationalCol w) := by
    change z.bank (a.finish .columnEntropy) = _
    rw [a.col, fromTotals, h.col]
  have atRow : localState.bank .rowEntropy = finiteEntropyLower bits (rationalRow w) := by
    change z.bank (a.finish .rowEntropy) = _
    rw [a.row, fromTotals, h.row]
  have atLeft : localState.bank .loss₁ = rationalBayesLoss1 w dx := by
    change z.bank (a.finish .loss₁) = _
    rw [a.left, fromTotals, h.bayesLeft]
  have atRight : localState.bank .loss₂ = rationalBayesLoss2 w dy := by
    change z.bank (a.finish .loss₂) = _
    rw [a.right, fromTotals, h.bayesRight]
  have reward := BernsteinBoxFields.terminal_reward_exact localState bits w dx dy penalty load.two
    atJoint atCol atRow atLeft atRight load.pen₁ load.pen₂
  let earned := sequenceResult BernsteinBoxFields.rewardCode localState
  have unchanged (r : BernsteinBoxFields.Register) (hr : r ≠ .reward) (hs : r ≠ .productWork) :
      earned.bank r = localState.bank r := by
    simp [earned, BernsteinBoxFields.rewardCode, sequenceResult_bank, Instruction.execute, AtanhOperation.eval,
      Function.update_of_ne, hr, hs]
  have eps : earned.bank .epsilon = ε := (unchanged _ (by decide) (by decide)).trans load.eps
  have eight : earned.bank .eight = 8 := (unchanged _ (by decide) (by decide)).trans load.eight
  have earnedReward : earned.bank .reward = terminalRewardUpper bits w dx dy penalty := reward
  have stage : (sequenceResult (BernsteinBoxFields.rhsCode .majorant) earned).bank .output =
      -(terminalRewardUpper bits w dx dy penalty + ε / 8) := by
    simp [BernsteinBoxFields.rhsCode, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, eps, eight,
      earnedReward, add_comm]
  simpa only [finishCode, sequenceResult, List.foldl_append, earned, localState] using stage

noncomputable def rhsInTime [Nonempty (Fin k)] [Nonempty (Fin l)] (solver : KhachiyanBinarySolver)
    (a : Layout k l R) (ix : Fin k) (iy : Fin l) (s : RegisterState R) (w : Fin k → Fin l → ℚ)
    (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ) (penalty : ℚ × ℚ) (ε : ℚ) {B H : ℕ}
    (input : Inputs (read a.totals s) w dx dy H (binaryPrecision (ε / 64))) (fit : BankFits B s)
    (hTerms : binaryPrecision (ε / 64) + 2 ≤ H)
    (massBounds : ∀ q, BernsteinRatHeight (BernsteinTerminalEntropy.mass w q) H ∧
      0 ≤ BernsteinTerminalEntropy.mass w q ∧ BernsteinTerminalEntropy.mass w q ≤ 1)
    (finish : FinishInputs a (totalsOnBank a s ix iy H (binaryPrecision (ε / 64))) ε penalty) :
    let bits := binaryPrecision (ε / 64)
    (rhsRoutine solver a ix iy).Runs (memory solver s) (memory solver (rhsOutput a s ix iy H bits))
      (rhsTime solver k l B H bits) ×
      PLift (BankFits (rhsWidth solver k l B H bits) (rhsOutput a s ix iy H bits) ∧
        (rhsOutput a s ix iy H bits).bank (a.finish .output) =
          -(terminalRewardUpperFor ε w dx dy penalty + ε / 8)) := by
  let bits := binaryPrecision (ε / 64)
  let acc := output (read a.totals s) ix iy H bits
  let z := totalsOnBank a s ix iy H bits
  let v := read a.finish z
  have totals := inTime solver ix iy (read a.totals s) w dx dy input (read_fits _ _ fit) hTerms massBounds
  have allFit : BankFits (B + (budgets solver k l B H bits).2) z :=
    install_fits a.totals s acc fit totals.2.down.1
  have liftedTotals := registerRunFromInTime solver a.totals (routine solver ix iy) s totals.1 (fun _ => rfl) rfl
  have finishFit := read_fits a.finish z allFit
  have finishRun := fixedListInTime solver finishCode v finishFit
  have liftedFinish := registerRunFromInTime solver a.finish (RationalRegisters.routine solver finishCode)
    z finishRun (fun _ => rfl) rfl
  have combined := Routine.followedByInTime _ _ liftedTotals liftedFinish
  have finalFit := install_fits a.finish z _ allFit (fixedList_bounds finishCode v finishFit).2
  have len : finishCode.length = 11 := rfl
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · simpa only [rhsRoutine, rhsOutput, rhsTime, len, bits, z, v, totalsOnBank, acc] using combined
  · simpa only [rhsWidth, rhsOutput, len, bits, z, v, totalsOnBank, acc] using finalFit
  · change (installed a.finish z.bank (sequenceResult finishCode v)).bank (a.finish .output) = _
    rw [installed_at]
    exact finish_exact a z acc w dx dy penalty ε bits totals.2.down.2
      (fun r => installed_at a.totals s.bank acc r) finish

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminal
