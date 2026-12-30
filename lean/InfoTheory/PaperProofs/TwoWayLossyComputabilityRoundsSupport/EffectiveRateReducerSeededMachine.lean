import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReducerFinalMachine

/-! # The finite reducer started by the zero-penalty reply -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReducerController

open StateTransition Turing RateReducerVisit

def seed (K CP : ℚ) (D : ℚ × ℚ) (zeroReply : ℚ) : RateReducerVisit :=
  ⟨K, CP, D, (0, 0), zeroReply, none⟩

/-- Canonical words of the prepared source constants. Penalty and reply fields
are populated by the finite frame reader. -/
def preparedWords (K CP : ℚ) (D : ℚ × ℚ) : RateVisitField → List Bool
  | .multiplier => encodeRational K
  | .cutSet => encodeRational CP
  | .targetOne => encodeRational D.1
  | .targetTwo => encodeRational D.2
  | .penaltyOne | .penaltyTwo | .reply | .previous => encodeRational 0

private theorem seed_fields (K CP : ℚ) (D : ℚ × ℚ) (zeroReply : ℚ) :
    RateReducerFieldLoader.loadVisitWords (preparedWords K CP D)
      (encodeRational 0) (encodeRational 0) (encodeRational zeroReply) =
      (seed K CP D zeroReply).encodedFields := by
  funext f
  change Function.update (Function.update (Function.update (preparedWords K CP D) .penaltyOne
    (encodeRational 0)) .penaltyTwo (encodeRational 0)) .reply (encodeRational zeroReply) f = _
  cases f <;> simp [preparedWords, seed, RateReducerVisit.encodedFields, RateReducerVisit.field, Function.update]

/-- The machine's seeded exact fold agrees with the existing estimator for
the dispatcher order and the explicit zero-penalty first reply. -/
theorem seededUpdate_eq_postprocess (K CP M0 Dmax γ : ℚ) (D : ℚ × ℚ)
    (optimum : ℚ × ℚ → ℚ) :
    ((rationalDualReplyList M0 Dmax γ D optimum).foldl nextVisit
      (seed K CP D (optimum (0, 0)))).update =
        (rationalDualPostprocess K CP M0 Dmax γ D optimum).value :=
  repeatedUpdate_exact (seed K CP D (optimum (0, 0))) _
    (rationalDualCandidate K CP D ((0, 0), optimum (0, 0))) rfl

private theorem zero_height (H : ℕ) : BernsteinRatHeight (0 : ℚ) H :=
  (show BernsteinRatHeight (0 : ℚ) 0 by simp [BernsteinRatHeight]).mono (Nat.zero_le H)

private theorem preparedWords_width (K CP : ℚ) (D : ℚ × ℚ) (H : ℕ)
    (hK : BernsteinRatHeight K H) (hCP : BernsteinRatHeight CP H)
    (hD₁ : BernsteinRatHeight D.1 H) (hD₂ : BernsteinRatHeight D.2 H) (f : RateVisitField) :
    (preparedWords K CP D f).length ≤ 4 * (7 * H + 3) + 7 := by
  have hH : H ≤ 7 * H + 3 := by omega
  cases f <;> simp only [preparedWords, encodeRational_length]
  · exact (hK.mono hH).bitLength_le
  · exact (hCP.mono hH).bitLength_le
  · exact (hD₁.mono hH).bitLength_le
  · exact (hD₂.mono hH).bitLength_le
  all_goals exact (zero_height (7 * H + 3)).bitLength_le

abbrev SeededLabel (solver : KhachiyanBinarySolver) :=
  Label false solver ⊕ (suffixMachine solver).Λ

abbrev SeededLocal (solver : KhachiyanBinarySolver) :=
  Local false solver × (suffixMachine solver).σ

/-- An exact zero-seed visit followed by the guarded suffix program. -/
def seededProgram (solver : KhachiyanBinarySolver) :
    SeededLabel solver → TM2.Stmt (Alphabet solver) (SeededLabel solver) (SeededLocal solver) :=
  SharedTapeCall.program (program false solver false) (suffixMachine solver).m
    (some (suffixMachine solver).main) none

def seededMachine (solver : KhachiyanBinarySolver) : FinTM2 :=
  letI := solver.machine.tm.kFin
  letI := solver.machine.tm.kDecidableEq
  letI := (visitMachine false solver).ΛFin
  letI := (visitMachine false solver).σFin
  letI := (accumulatorMove false solver).ΛFin
  letI := (accumulatorMove false solver).σFin
  letI := (suffixMachine solver).ΛFin
  letI := (suffixMachine solver).σFin
  { K := Track solver
    k₀ := .inl (.inr true)
    k₁ := .inl (.inl (.inl .previous))
    Γ := Alphabet solver
    Λ := SeededLabel solver
    main := .inl (.inl (.penaltyOne, .clear))
    σ := SeededLocal solver
    initialState := ((none, ((visitMachine false solver).initialState, none)),
      (suffixMachine solver).initialState)
    m := seededProgram solver }

theorem seededMachine_finiteAlphabet (solver : KhachiyanBinarySolver)
    (finite : ∀ k, Finite (solver.machine.tm.Γ k)) (k : (seededMachine solver).K) :
    Finite ((seededMachine solver).Γ k) :=
  suffixMachine_finiteAlphabet solver finite k

set_option maxHeartbeats 800000 in
/-- The complete prepared reducer runs an exact seed visit, each remaining
framed visit, and cleanup before halting on the canonical final maximum. -/
def seededReducerInTime (solver : KhachiyanBinarySolver) (K CP : ℚ) (D : ℚ × ℚ)
    (zeroReply : ℚ) (replies : List RationalDualReply) (H : ℕ)
    (hK : BernsteinRatHeight K H) (hCP : BernsteinRatHeight CP H)
    (hD₁ : BernsteinRatHeight D.1 H) (hD₂ : BernsteinRatHeight D.2 H)
    (hSeed : BernsteinRatHeight zeroReply H)
    (hReplies : ∀ r ∈ replies, BernsteinRatHeight r.1.1 H ∧ BernsteinRatHeight r.1.2 H ∧
      BernsteinRatHeight r.2 H) :
    letI := solver.machine.tm.kDecidableEq
    let B := 4 * (7 * H + 3) + 7
    let v := seed K CP D zeroReply
    let all := ((0, 0), zeroReply) :: replies
    EvalsToInTime (seededMachine solver).step
      (SharedTapeCall.firstConfig (some (suffixMachine solver).main) (suffixMachine solver).initialState
        (initial false solver (preparedWords K CP D)
          (RateReducerFieldLoader.inputStreams (metadataFrames all) (replyFrames all))))
      (some (haltList (seededMachine solver) (encodeRational (replies.foldl nextVisit v).update)))
      ((232 * B + 284 + solver.prefactor * (B + 13) ^ solver.degree) +
        (replies.length * (232 * B + 285 + solver.prefactor * (B + 13) ^ solver.degree) +
          (7 * (B + 1) + 2))) := by
  letI := solver.machine.tm.kDecidableEq
  let B := 4 * (7 * H + 3) + 7
  let v := seed K CP D zeroReply
  let tail := RateReducerFieldLoader.inputStreams (metadataFrames replies) (replyFrames replies)
  have noPrevious : ∀ q ∈ v.previous, BernsteinRatHeight q (7 * H + 3) := by simp [v, seed]
  have seedWidth := fold_field_width (v := v) hK hCP hD₁ hD₂ (zero_height H) (zero_height H) hSeed noPrevious
  have seedHeight := update_height
    (score_height (v := v) hK hCP hD₁ hD₂ (zero_height H) (zero_height H) hSeed) noPrevious
  have resultWidth : (encodeRational v.update).length ≤ B := by
    rw [encodeRational_length]
    exact seedHeight.bitLength_le
  have first := loadAndVisitInTime v solver false (preparedWords K CP D)
    (metadataFrames replies) (replyFrames replies) B (by omega)
    (preparedWords_width K CP D H hK hCP hD₁ hD₂) seedWidth resultWidth (seed_fields K CP D zeroReply)
  have rest := suffixMachineInTime solver v replies H hK hCP hD₁ hD₂ hReplies seedHeight
    (nextWords_width v B seedWidth resultWidth)
  have startSuffix : guardConfiguration solver (nextWords v) tail =
      (⟨some (suffixMachine solver).main, (suffixMachine solver).initialState,
        (finished v solver tail false).stk⟩ : (suffixMachine solver).Cfg) := by
    have hTapes : (guardConfiguration solver (nextWords v) tail).stk =
        (finished v solver tail false).stk :=
      (congrArg TM2.Cfg.stk (nextInitial v solver tail)).symm
    calc
      guardConfiguration solver (nextWords v) tail =
          (⟨some (suffixMachine solver).main, (suffixMachine solver).initialState,
            (guardConfiguration solver (nextWords v) tail).stk⟩ :
              TM2.Cfg (Alphabet solver) (LoopLabel solver) (LoopLocal solver)) := rfl
      _ = _ := congrArg (fun tapes =>
        (⟨some (suffixMachine solver).main, (suffixMachine solver).initialState, tapes⟩ :
          TM2.Cfg (Alphabet solver) (LoopLabel solver) (LoopLocal solver))) hTapes
  erw [startSuffix] at rest
  have run := SharedTapeCall.thenSharedInTime (program false solver false) (suffixMachine solver).m
    (suffixMachine solver).main none (suffixMachine solver).initialState rfl first rest
  have endConfiguration : SharedTapeCall.secondConfig none (finished v solver tail false).var
      (haltList (suffixMachine solver) (encodeRational (replies.foldl nextVisit v).update)) =
        haltList (seededMachine solver) (encodeRational (replies.foldl nextVisit v).update) := rfl
  erw [endConfiguration] at run
  have hMetadata : metadataFrames (((0, 0), zeroReply) :: replies) =
      (encodeRational 0).map some ++ none :: ((encodeRational 0).map some ++ none :: metadataFrames replies) := by
    simp [metadataFrames, List.append_assoc]
  have hReply : replyFrames (((0, 0), zeroReply) :: replies) =
      (encodeRational zeroReply).map some ++ none :: replyFrames replies := by
    simp [replyFrames, List.append_assoc]
  simp only [hMetadata, hReply]
  exact run

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReducerController
