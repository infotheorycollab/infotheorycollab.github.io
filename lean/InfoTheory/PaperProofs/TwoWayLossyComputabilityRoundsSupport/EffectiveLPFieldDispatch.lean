import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowModeDispatch
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPFlatFieldExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerRegisterBounds

/-! # Dispatch a decoded LP field to the objective, coefficient, or RHS routine -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldDispatch

open BernsteinRowContinuation (Mode GuardWords dispatch dispatchBudget dispatchInTime)

variable {R : Type} [DecidableEq R] [Fintype R]

structure Layout (R : Type) where
  addressing : LPFlatField.Layout R
  guard : Mode ↪ R
  literal : Mode → R
  noTagAlias : ∀ m, guard m ≠ addressing.address .tag
  noLiteralAlias : ∀ m j, guard m ≠ literal j

private def subtractMode (layout : Layout R) (m : Mode) : Instruction R :=
  ⟨.sub, layout.addressing.address .tag, layout.literal m, layout.guard m⟩

def guardCode (layout : Layout R) : List (Instruction R) := Mode.all.map (subtractMode layout)

def ready (layout : Layout R) (s : RegisterState R) : RegisterState R :=
  sequenceResult (guardCode layout) s

omit [Fintype R] in
theorem guard_other (layout : Layout R) (s : RegisterState R) (r : R) (h : ∀ m, r ≠ layout.guard m) :
    (ready layout s).bank r = s.bank r := by
  unfold ready
  apply sequenceResult_other
  intro inst hi
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hi
  exact h m

omit [Fintype R] in
theorem guard_words (layout : Layout R) (s : RegisterState R) (active : Mode)
    (tag : s.bank (layout.addressing.address .tag) = (active.number : ℚ))
    (literals : ∀ m, s.bank (layout.literal m) = (m.number : ℚ)) :
    GuardWords layout.guard (ready layout s) active := by
  intro m
  cases m <;>
    simp [ready, guardCode, Mode.all, sequenceResult_bank, subtractMode, Instruction.execute, AtanhOperation.eval,
      Function.update_of_ne, (fun i => (layout.noTagAlias i).symm), (fun i j => (layout.noLiteralAlias i j).symm),
      layout.guard.injective.eq_iff, tag, literals]

private def branchOf {solver : KhachiyanBinarySolver}
    (objective coefficient rhs : Routine (Alphabet solver R)) : Mode → Routine (Alphabet solver R)
  | .box => objective
  | .plain => coefficient
  | .left => rhs
  | .right => Routine.idle (Alphabet solver R)

private def budgetOf (objective coefficient rhs : ℕ) : Mode → ℕ
  | .box => objective
  | .plain => coefficient
  | .left => rhs
  | .right => 1

def routine (solver : KhachiyanBinarySolver) (layout : Layout R)
    (objective coefficient rhs : Routine (Alphabet solver R)) : Routine (Alphabet solver R) :=
  (LPFlatField.decoderRoutine solver layout.addressing).followedBy
    ((RationalRegisters.routine solver (guardCode layout)).followedBy
      (dispatch solver layout.guard (branchOf objective coefficient rhs)))

def width (H : ℕ) : ℕ := listHeight 4 (LPFlatField.tagHeight H)

def time (solver : KhachiyanBinarySolver) (B H objective coefficient rhs : ℕ) : ℕ :=
  LPFlatField.decoderTime solver B H +
    ((4 * stepBudget solver (width H) + 1) + dispatchBudget (budgetOf objective coefficient rhs))

omit [DecidableEq R] [Fintype R] in
theorem tag_lt {w : LPFlatField.Words} {cols rows : ℕ} (h : w.Within cols rows) : w.tag < 3 := by
  rcases w with ⟨tag, row, col⟩
  cases tag with
  | zero => exact (by decide : 0 < 3)
  | succ tag =>
    cases tag with
    | zero => exact (by decide : 1 < 3)
    | succ tag =>
      cases tag with
      | zero => exact (by decide : 2 < 3)
      | succ tag => exact False.elim h

structure Branch (solver : KhachiyanBinarySolver) (layout : Layout R) (lp : EncodedRationalLP)
    (objective coefficient rhs : Routine (Alphabet solver R)) (output : R) (retained : RegisterState R → Prop)
    (H W tobj tcoef trhs : ℕ) where
  result : LPFlatField.Words → RegisterState R → RegisterState R
  run : ∀ w (s : RegisterState R), w.Within lp.numVariables lp.numConstraints →
    LPFlatField.Outputs layout.addressing s w → GuardWords layout.guard s (Mode.ofNumber w.tag) →
    BankFits (width H) s → retained s →
    (branchOf objective coefficient rhs (Mode.ofNumber w.tag)).Runs (memory solver s) (memory solver (result w s))
      (budgetOf tobj tcoef trhs (Mode.ofNumber w.tag))
  exact_result : ∀ w (s : RegisterState R), w.Within lp.numVariables lp.numConstraints →
    LPFlatField.Outputs layout.addressing s w → GuardWords layout.guard s (Mode.ofNumber w.tag) →
    BankFits (width H) s → retained s →
    (result w s).bank output = w.value lp ∧ BankFits W (result w s) ∧
      GuardWords layout.guard (result w s) (Mode.ofNumber w.tag)

noncomputable def destination (layout : Layout R) (columnCount i H : ℕ)
    (result : LPFlatField.Words → RegisterState R → RegisterState R) (s : RegisterState R) : RegisterState R :=
  result (LPFlatField.words columnCount i) (ready layout (LPFlatField.result layout.addressing s H))

noncomputable def inTime (solver : KhachiyanBinarySolver) (layout : Layout R) (lp : EncodedRationalLP)
    (objective coefficient rhs : Routine (Alphabet solver R)) (output : R)
    (retained : RegisterState R → Prop) {H W tobj tcoef trhs : ℕ}
    (client : Branch solver layout lp objective coefficient rhs output retained H W tobj tcoef trhs)
    (s : RegisterState R) {i B : ℕ} (hi : i < lp.entries.length)
    (loaded : LPFlatField.Loaded layout.addressing s lp.numVariables i B H)
    (literals : ∀ m, (LPFlatField.result layout.addressing s H).bank (layout.literal m) = (m.number : ℚ))
    (tagSlots : ∀ m c, layout.guard m ≠ layout.addressing.address c)
    (source : retained (ready layout (LPFlatField.result layout.addressing s H))) :
    (routine solver layout objective coefficient rhs).Runs (memory solver s)
      (memory solver (destination layout lp.numVariables i H client.result s)) (time solver B H tobj tcoef trhs) ×
      PLift ((destination layout lp.numVariables i H client.result s).bank output = lp.entries[i] ∧
        BankFits W (destination layout lp.numVariables i H client.result s)) := by
  have hSize : i < lp.numVariables + lp.numConstraints * (lp.numVariables + 1) := by
    rwa [EncodedRationalLP.entries_length] at hi
  let address : Fin (lp.numVariables + lp.numConstraints * (lp.numVariables + 1)) := ⟨i, hSize⟩
  let words := LPFlatField.words lp.numVariables i
  let decoded := LPFlatField.result layout.addressing s H
  let next := ready layout decoded
  let active := Mode.ofNumber words.tag
  have data := LPFlatField.result_flatEntry lp address loaded
  have hTag : words.tag < 3 := tag_lt data.2.1
  have wtag : active.number = words.tag := Mode.number_ofNumber (Nat.lt_trans hTag (by decide : 3 < 4))
  have guards : GuardWords layout.guard next active :=
    guard_words layout decoded active (by rw [wtag]; exact data.1.tag_eq) literals
  have same (c : LPFlatField.Cell) :
      next.bank (layout.addressing.address c) = decoded.bank (layout.addressing.address c) :=
    guard_other layout decoded _ (fun m => (tagSlots m c).symm)
  have position : LPFlatField.Outputs layout.addressing next words :=
    ⟨(same .tag).trans data.1.tag_eq, (same .row).trans data.1.row_eq, (same .column).trans data.1.column_eq⟩
  have decodedFit := LPFlatField.result_fits loaded
  have guardFit : BankFits (width H) next := (fixedList_bounds (guardCode layout) decoded decodedFit).2
  have field := client.exact_result words next data.2.1 position guards guardFit source
  have choose := dispatchInTime solver layout.guard (branchOf objective coefficient rhs)
    (budgetOf tobj tcoef trhs) active next (client.result words next) guards field.2.2
    (client.run words next data.2.1 position guards guardFit source)
  have assign := fixedListInTime solver (guardCode layout) decoded decodedFit
  have run := Routine.followedByInTime _ _ (LPFlatField.decoderInTime solver layout.addressing s loaded)
    (Routine.followedByInTime _ _ assign choose)
  refine ⟨run, ⟨?_, field.2.1⟩⟩
  change (client.result words next).bank output = _
  rw [field.1]
  change (LPFlatField.words lp.numVariables address.val).value lp = _
  rw [data.2.2]
  have hs : i < (List.ofFn lp.flatEntry).length := by simpa using hSize
  calc
    lp.flatEntry address = (List.ofFn lp.flatEntry)[i] := by rw [List.getElem_ofFn]
    _ = lp.entries[i] := getElem_congr_coll lp.flatEntry_list

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LPFieldDispatch
