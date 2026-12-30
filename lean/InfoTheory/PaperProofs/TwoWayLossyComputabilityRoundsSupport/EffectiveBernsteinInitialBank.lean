import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinSourceSlope
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinSourceWidth
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceEncodedHeight

/-! # Complete the canonical Bernstein arithmetic bank from the loaded source -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (persistent)
open BernsteinFieldBank.Prefix
open LPFieldProducer
open TimedTransducer
open SourceRationalTemplate (fieldValue)

private abbrev lengthSlot (k l : ℕ) := BernsteinTerminalSetup.sourceHeight (physicalTerminal k l)
private abbrev rewardSlot (k l : ℕ) := persistent (core (physicalFields k l)) .rewardUpper
private abbrev unitSlot (k l : ℕ) := persistent (core (physicalFields k l)) .one

private def inputSlot {k l : ℕ} (r : PhysicalBank k l) : Prop :=
  r ∈ Set.range (sourceAddress k l) ∨ r = lengthSlot k l ∨ r = slopeSlot k l

private noncomputable def initialKeys (k l : ℕ) : List (PhysicalBank k l) := by
  classical
  exact (Finset.univ : Finset (PhysicalBank k l)).toList.filter (fun r => decide (¬ inputSlot r))

private theorem mem_initialKeys {k l : ℕ} (r : PhysicalBank k l) : r ∈ initialKeys k l ↔ ¬ inputSlot r := by
  classical
  simp [initialKeys]

private theorem initialKeys_nodup (k l : ℕ) : (initialKeys k l).Nodup := by
  classical
  exact (Finset.nodup_toList _).filter _

private def initialLiteral (k l : ℕ) (r : PhysicalBank k l) : ℚ :=
  if r = rewardSlot k l then Nat.clog 2 (k * l) else if r = unitSlot k l then 1 else 0

private noncomputable def seededValue (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (r : PhysicalBank I.k I.l) : ℚ := by
  classical
  exact if h : ∃ i, sourceAddress I.k I.l i = r then fieldValue I h.choose
    else if r = lengthSlot I.k I.l then I.binaryEncoding.length
    else if r = slopeSlot I.k I.l then SourceSlopeLP.slope I hk hl
    else initialLiteral I.k I.l r

noncomputable def initialBank (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    RegisterState (PhysicalBank I.k I.l) := RegisterState.loaded (seededValue I hk hl)

@[simp] theorem initialBank_source (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) (i : SourceRationalTemplate.RationalField I.k I.l) :
    (initialBank I hk hl).bank (sourceAddress I.k I.l i) = fieldValue I i := by
  classical
  have h : ∃ j, sourceAddress I.k I.l j = sourceAddress I.k I.l i := ⟨i, rfl⟩
  simp only [initialBank, RegisterState.loaded, seededValue, dite_eq_left h, (sourceAddress I.k I.l).injective h.choose_spec]

@[simp] theorem initialBank_length (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    (initialBank I hk hl).bank (lengthSlot I.k I.l) = (I.binaryEncoding.length : ℚ) := by
  have noAddress : ¬ ∃ i, sourceAddress I.k I.l i = lengthSlot I.k I.l := by
    rintro ⟨i, eq⟩
    change Sum.inl _ = Sum.inr _ at eq
    cases eq
  simp [initialBank, RegisterState.loaded, seededValue, noAddress]

@[simp] theorem initialBank_slope (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    (initialBank I hk hl).bank (slopeSlot I.k I.l) = SourceSlopeLP.slope I hk hl := by
  have noAddress : ¬ ∃ i, sourceAddress I.k I.l i = slopeSlot I.k I.l :=
    fun ⟨i, eq⟩ => slope_outside_sourceAddress I.k I.l i eq
  have notLength : slopeSlot I.k I.l ≠ lengthSlot I.k I.l := Sum.inl_ne_inr
  simp [initialBank, RegisterState.loaded, seededValue, noAddress, notLength]

private theorem initialBank_literal (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    {r : PhysicalBank I.k I.l} (h : ¬ inputSlot r) : (initialBank I hk hl).bank r = initialLiteral I.k I.l r := by
  simp only [inputSlot, Set.mem_range, not_or] at h
  simp [initialBank, RegisterState.loaded, seededValue, h.1, h.2.1, h.2.2]

@[simp] theorem initialBank_reward (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    (initialBank I hk hl).bank (rewardSlot I.k I.l) = (Nat.clog 2 (I.k * I.l) : ℚ) := by
  classical
  have outside : ¬ inputSlot (rewardSlot I.k I.l) := by
    rintro (⟨i, hit⟩ | bad | bad)
    · exact constant_outside_sourceAddress I.k I.l .rewardUpper (by decide) i hit
    · cases bad
    · cases bad
  simp [initialBank_literal I hk hl outside, initialLiteral]

@[simp] theorem initialBank_one (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    (initialBank I hk hl).bank (unitSlot I.k I.l) = 1 := by
  classical
  have outside : ¬ inputSlot (unitSlot I.k I.l) := by
    rintro (⟨i, hit⟩ | bad | bad)
    · exact constant_outside_sourceAddress I.k I.l .one (by decide) i hit
    · cases bad
    · cases bad
  have h : unitSlot I.k I.l ≠ rewardSlot I.k I.l := by rintro ⟨⟩
  simp [initialBank_literal I hk hl outside, initialLiteral, h]

/-- All loaded words fit the affine bit height computed from the actual binary length. -/
theorem initialBank_fits (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) (slack : ℕ) :
    BankFits (sourceWidth I.k I.l slack I.binaryEncoding.length) (initialBank I hk hl) := by
  classical
  let B := sourceWidth I.k I.l slack I.binaryEncoding.length
  have length_le : I.binaryEncoding.length ≤ B := by unfold B; rw [sourceWidth_formula]; omega
  have alphabet_le : I.k * I.l ≤ B := by unfold B; rw [sourceWidth_formula]; omega
  apply BankFits.loaded
  intro r
  change BernsteinRatHeight ((initialBank I hk hl).bank r) B
  by_cases live : inputSlot r
  · rcases live with ⟨i, rfl⟩ | rfl | rfl
    · rw [initialBank_source]
      exact (I.inputPayloadHeight (by unfold fieldValue; exact List.getElem_mem _)).mono length_le
    · rw [initialBank_length]
      exact (BernsteinRatHeight.natCast (B := I.binaryEncoding.length) Nat.lt_two_pow_self.le).mono length_le
    · rw [initialBank_slope]
      exact sourceSlope_fits_width I hk hl slack
  · rw [initialBank_literal I hk hl live]
    unfold initialLiteral
    split_ifs
    · exact (BernsteinRatHeight.natCast (B := I.k * I.l) ((Nat.clog_le_of_le_pow
          (Nat.lt_two_pow_self (n := I.k * I.l)).le).trans Nat.lt_two_pow_self.le)).mono alphabet_le
    · exact BernsteinRatHeight.one.mono (Nat.zero_le _)
    · exact BernsteinRatHeight.zero.mono (Nat.zero_le _)

private theorem prepared_live_word (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    {r : PhysicalBank I.k I.l} (h : inputSlot r) :
    slopePreparedFinish solver I hk hl (.inr (.inl (slot r))) = encodeRational ((initialBank I hk hl).bank r) := by
  have readOnly {a : PhysicalBank I.k I.l} (hs : a ≠ slopeSlot I.k I.l) :
      slopePreparedFinish solver I hk hl (.inr (.inl (slot a))) = sourceLoadFinish solver I (.inr (.inl (slot a))) := by
    apply slopePreparedFinish_preserves
    · rintro j ⟨⟩
    · rintro b ⟨⟩
    · intro he
      exact hs (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj he))))
  rcases h with ⟨i, rfl⟩ | rfl | rfl
  · rw [readOnly (slope_outside_sourceAddress I.k I.l i), sourceLoadFinish_canonical, initialBank_source]
    rfl
  · have separate : lengthSlot I.k I.l ≠ slopeSlot I.k I.l := Sum.inr_ne_inl
    rw [readOnly separate, sourceLoadFinish_length, initialBank_length]
  · rw [slopePreparedFinish_slope, initialBank_slope]

private theorem prepared_unused_word (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    {r : PhysicalBank I.k I.l} (h : ¬ inputSlot r) : slopePreparedFinish solver I hk hl (.inr (.inl (slot r))) = [] := by
  simp only [inputSlot, Set.mem_range, not_or] at h
  rw [slopePreparedFinish_preserves solver I hk hl]
  · apply sourceLoadFinish_unused
    · exact fun i eq => h.1 ⟨i, eq.symm⟩
    · exact h.2.1
  · rintro j ⟨⟩
  · rintro b ⟨⟩
  · intro eq
    exact h.2.2 (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj eq))))

private theorem prepared_nonregister (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (t : Stack solver (PhysicalBank I.k I.l)) (outside : ∀ r, t ≠ slot r) :
    slopePreparedFinish solver I hk hl (.inr (.inl t)) = memory solver (initialBank I hk hl) t := by
  have blank {j : Stack solver (PhysicalBank I.k I.l)} (hReg : ∀ r, j ≠ slot r)
      (hSolver : ∀ i, (.inr (.inl j) : SourceTrack solver I.k I.l) ≠ .inr (solverTrack solver i)) :
      slopePreparedFinish solver I hk hl (.inr (.inl j)) = [] := by
    apply (slopePreparedFinish_preserves solver I hk hl _ hSolver (fun b h => Sum.inl_ne_inr (Sum.inr.inj h))
      (fun h => hReg _ (Sum.inl.inj (Sum.inr.inj h)))).trans
    exact sourceLoadFinish_nonregister solver I j hReg
  rcases t with ((a | (j | ⟨⟩)) | (r | ⟨⟩))
  · rcases a with b | (b | ⟨⟩) <;> first | cases b <;> exact blank (fun _ h => by cases h) (fun _ h => by cases h) |
      exact blank (fun _ h => by cases h) (fun _ h => by cases h)
  · change _ = isolatedStack solver.machine.tm solver.machine.tm.k₁ [] j
    rw [slopePreparedFinish_tracks]
    exact congrFun (isolatedStack_nil solver.machine.tm solver.machine.tm.k₁).symm j
  · exact blank (fun _ h => by cases h) (fun _ h => by cases h)
  · exact (outside r rfl).elim
  · exact blank (fun _ h => by cases h) (fun _ h => by cases h)

private def initialWiring (solver : KhachiyanBinarySolver) (k l : ℕ) :
    RoutineTapeEmbedding.Layout (Alphabet solver (PhysicalBank k l)) (SourceAlphabet solver k l) where
  tape := Function.Embedding.inl.trans Function.Embedding.inr
  alphabet _ := Equiv.refl _

private noncomputable def beforeLiteralLoad (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    ∀ j, List (Alphabet solver (PhysicalBank I.k I.l) j) := fun j => slopePreparedFinish solver I hk hl (.inr (.inl j))

private theorem initialLiteralResult (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    ReducerLiteralInstall.sequenceResult solver (initialLiteral I.k I.l) (initialKeys I.k I.l) (beforeLiteralLoad solver I hk hl) =
      memory solver (initialBank I hk hl) := by
  classical
  funext t
  by_cases address : ∃ r, t = slot r
  · obtain ⟨r, rfl⟩ := address
    rw [memory_slot]
    by_cases live : inputSlot r
    · rw [ReducerLiteralInstall.sequence_other _ _ _ _ (fun j hj eq =>
          ((mem_initialKeys j).1 hj) (show inputSlot j from (Sum.inl.inj (Sum.inr.inj eq)) ▸ live))]
      exact prepared_live_word solver I hk hl live
    · rw [ReducerLiteralInstall.sequence_at _ _ _ _ (initialKeys_nodup I.k I.l) ((mem_initialKeys r).2 live)
        (prepared_unused_word solver I hk hl live), initialBank_literal I hk hl live]
  · rw [ReducerLiteralInstall.sequence_other _ _ _ _ (fun r _ h => address ⟨r, h⟩)]
    exact prepared_nonregister solver I hk hl t (fun r h => address ⟨r, h⟩)

noncomputable def initialBankRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (SourceAlphabet solver k l) :=
  RoutineTapeEmbedding.routine (initialWiring solver k l)
    (ReducerLiteralInstall.sequence solver (initialLiteral k l) (initialKeys k l))

noncomputable def initialBankFinish (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    SourceTapes solver I.k I.l :=
  RoutineTapeEmbedding.tapes (initialWiring solver I.k I.l) (slopePreparedFinish solver I hk hl) (memory solver (initialBank I hk hl))

/-- The initialized bank and blank serializer tapes are physically ready for
the arithmetic and matrix stream routine. -/
theorem initialBankFinish_store (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (j : Stack solver (PhysicalBank I.k I.l) ⊕ Bool) :
    initialBankFinish solver I hk hl (.inr j) = store solver (initialBank I hk hl) [] j := by
  rcases j with j | b
  · change RoutineTapeEmbedding.tapes (initialWiring solver I.k I.l) _ _
      ((initialWiring solver I.k I.l).tape j) = _
    rw [RoutineTapeEmbedding.tapes_at]
    exact List.map_id _
  · unfold initialBankFinish
    rw [RoutineTapeEmbedding.tapes_other]
    · cases b <;> exact slopePreparedFinish_stream solver I hk hl _
    · rintro ⟨j, h⟩
      cases h

noncomputable def initialBankTime (k l : ℕ) : ℕ := (initialKeys k l).length + 1

/-- Install alphabet-dependent literals and canonical zeroes only in fresh slots;
all loaded source tables, the measured length, and the exact slope are retained. -/
noncomputable def initialBankInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    (initialBankRoutine solver I.k I.l).Runs (slopePreparedFinish solver I hk hl) (initialBankFinish solver I hk hl)
      (initialBankTime I.k I.l) := by
  have start : RoutineTapeEmbedding.tapes (initialWiring solver I.k I.l) (slopePreparedFinish solver I hk hl)
      (beforeLiteralLoad solver I hk hl) = slopePreparedFinish solver I hk hl := by
    apply RoutineTapeEmbedding.tapes_eq_of_compatible
    intro j
    exact (List.map_id _).symm
  have localRun := ReducerLiteralInstall.sequenceInTime solver (initialLiteral I.k I.l) (initialKeys I.k I.l)
    (beforeLiteralLoad solver I hk hl)
  rw [initialLiteralResult] at localRun
  have run := RoutineTapeEmbedding.inTime (initialWiring solver I.k I.l) _ (slopePreparedFinish solver I hk hl) localRun
  rw [start] at run
  exact run

/-- The same measured height is written on a canonical register and bounds the
source words and all fixed alphabet-dependent literals. -/
def initialWidth (k l length : ℕ) : ℕ := sourceWidth k l (fieldLiteralWidth k l + 1) length

private def installWidthCode (k l : ℕ) : List (Instruction (PhysicalBank k l)) :=
  let a := (physicalHeight k l).arithmetic
  [⟨.mul, a .output, a .one, a .left⟩]

noncomputable def initialWidthState (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    RegisterState (PhysicalBank I.k I.l) :=
  let a := (physicalHeight I.k I.l).arithmetic
  let c := sourceWidthCoefficients I.k I.l (fieldLiteralWidth I.k I.l + 1)
  sequenceResult (installWidthCode I.k I.l) (BernsteinAffineHeight.result a c (initialBank I hk hl))

def initialWidthRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (Alphabet solver (PhysicalBank k l)) :=
  let a := (physicalHeight k l).arithmetic
  let c := sourceWidthCoefficients k l (fieldLiteralWidth k l + 1)
  (BernsteinAffineHeight.routine solver a c).followedBy (routine solver (installWidthCode k l))

def initialWidthTime (solver : KhachiyanBinarySolver) (k l length : ℕ) : ℕ :=
  let B := initialWidth k l length
  let c := sourceWidthCoefficients k l (fieldLiteralWidth k l + 1)
  BernsteinAffineHeight.budget solver c B + (stepBudget solver (listHeight 1 B) + 1)

theorem initialWidth_loaded (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    BernsteinAffineHeight.Loaded (physicalHeight I.k I.l).arithmetic (initialBank I hk hl) I.binaryEncoding.length 0 := by
  constructor
  · exact initialBank_length I hk hl
  · let r := (physicalHeight I.k I.l).arithmetic .right
    have noSource : ¬ inputSlot r := by
      change ¬ inputSlot ((physicalHeight I.k I.l).arithmetic .right)
      rintro (⟨i, bad⟩ | bad | bad) <;> cases bad
    have notReward : r ≠ rewardSlot I.k I.l := Sum.inr_ne_inl
    have notUnit : r ≠ unitSlot I.k I.l := Sum.inr_ne_inl
    exact (initialBank_literal I hk hl noSource).trans (by simp [initialLiteral, notReward, notUnit])
  · exact initialBank_one I hk hl

noncomputable def initialWidthInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    let B := initialWidth I.k I.l I.binaryEncoding.length
    let s := initialWidthState I hk hl
    (initialWidthRoutine solver I.k I.l).Runs (memory solver (initialBank I hk hl)) (memory solver s)
      (initialWidthTime solver I.k I.l I.binaryEncoding.length) ×
    PLift (BankFits B s ∧ s.bank (lengthSlot I.k I.l) = (B : ℚ)) := by
  intro B s
  let a := (physicalHeight I.k I.l).arithmetic
  let slack := fieldLiteralWidth I.k I.l + 1
  let c := sourceWidthCoefficients I.k I.l slack
  let t := BernsteinAffineHeight.result a c (initialBank I hk hl)
  have startFits : BankFits B (initialBank I hk hl) := initialBank_fits I hk hl slack
  have initial := initialWidth_loaded I hk hl
  have stage := sourceWidthInTime solver a I.k I.l slack (initialBank I hk hl) startFits
  have fit : BankFits B t := sourceWidth_fit initial I.k I.l slack startFits le_rfl
  have final := fixedListInTime solver (installWidthCode I.k I.l) t fit
  have out : t.bank (a .output) = (B : ℚ) := sourceWidth_exact initial I.k I.l slack
  have one : t.bank (a .one) = 1 := by
    apply (BernsteinAffineHeight.result_preserves a c (initialBank I hk hl) ?_).trans initial.one
    change a .one ∉ BernsteinAffineHeight.destinations a
    simp [BernsteinAffineHeight.destinations, BernsteinAffineHeight.literalDestinations, a.injective.eq_iff]
  have bank : s.bank = Function.update t.bank (a .left) (B : ℚ) := by
    simp [s, initialWidthState, installWidthCode, t, a, c, slack, sequenceResult_bank, Instruction.execute,
      AtanhOperation.eval, out, one]
  have held : s.held = RationalPrimitiveTemplate.operands (encodeRational (B : ℚ)) (encodeRational 1) := by
    simp [s, initialWidthState, installWidthCode, t, a, c, slack, sequenceResult, RegisterState.next, out, one]
  refine ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · have len : (installWidthCode I.k I.l).length = 1 := rfl
    simpa only [initialWidthRoutine, initialWidthTime, initialWidthState, len, Nat.one_mul, B, s, t, a, c, slack] using
      Routine.followedByInTime _ _ stage final
  · intro r
    rw [bank]
    by_cases eq : r = a .left
    · subst r
      rw [Function.update_self]
      exact BernsteinRatHeight.natCast Nat.lt_two_pow_self.le
    · rw [Function.update_of_ne eq]
      exact fit.values r
  · intro side
    rw [held]
    have hb : BernsteinRatHeight (B : ℚ) B := BernsteinRatHeight.natCast Nat.lt_two_pow_self.le
    have ho : BernsteinRatHeight 1 B := BernsteinRatHeight.one.mono (Nat.zero_le _)
    cases side
    · simpa [RationalPrimitiveTemplate.operands, encodeRational_length, bernsteinRatBitLength] using hb.bitLength_le
    · simpa [RationalPrimitiveTemplate.operands, encodeRational_length, bernsteinRatBitLength] using ho.bitLength_le
  · rw [bank]
    exact Function.update_self _ _ _

theorem initialWidth_preserves (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    {r : PhysicalBank I.k I.l} (outside : r ∉ fieldHeightWrites (physicalHeight I.k I.l)) (notWidth : r ≠ lengthSlot I.k I.l) :
    (initialWidthState I hk hl).bank r = (initialBank I hk hl).bank r := by
  let a := (physicalHeight I.k I.l).arithmetic
  let c := sourceWidthCoefficients I.k I.l (fieldLiteralWidth I.k I.l + 1)
  let t := BernsteinAffineHeight.result a c (initialBank I hk hl)
  have unchanged : (sequenceResult (installWidthCode I.k I.l) t).bank r = t.bank r := by
    have separate : r ≠ (physicalHeight I.k I.l).arithmetic .left := notWidth
    simp [installWidthCode, sequenceResult_bank, Instruction.execute, Function.update_of_ne separate]
  exact unchanged.trans (BernsteinAffineHeight.result_preserves a c _ (fun h => outside (List.mem_cons_of_mem _ h)))

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
