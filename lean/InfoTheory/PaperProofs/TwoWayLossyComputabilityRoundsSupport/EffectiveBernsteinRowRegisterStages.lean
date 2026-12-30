import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterGuard

/-! # Canonical rational register stages for the padded Bernstein row decoder -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowRegisters

open RationalRegisters

/-- The four Euclidean inputs and outputs can be shared with a quotient/remainder routine. -/
inductive Cell where
  | ordinal | columns | leftCount | directions | zero | one | two | three
  | offset | dividend | divisor | quotient | remainder | tag | directionRank
  | leftOffset | rightOffset
  deriving DecidableEq

instance : Fintype Cell := ⟨
  {.ordinal, .columns, .leftCount, .directions, .zero, .one, .two, .three, .offset,
    .dividend, .divisor, .quotient, .remainder, .tag, .directionRank, .leftOffset, .rightOffset},
  by intro r; cases r <;> simp⟩

variable {R : Type} [DecidableEq R]

abbrev Address := Cell ↪ R

private def instruction (a : Address (R := R)) (op : AtanhOperation)
    (left right dest : Cell) : Instruction R := ⟨op, a left, a right, a dest⟩

/-- Defaults for a box row. The signed offset is the state-row guard. -/
def prepare (a : Address (R := R)) : List (Instruction R) :=
  [instruction a .mul .two .columns .offset,
   instruction a .sub .ordinal .offset .offset,
   instruction a .add .ordinal .zero .dividend,
   instruction a .add .columns .zero .divisor,
   instruction a .add .zero .zero .tag,
   instruction a .add .zero .zero .directionRank]

/-- Override the defaults when the ordinal belongs to the state block. -/
def useState (a : Address (R := R)) : List (Instruction R) :=
  [instruction a .add .offset .zero .dividend,
   instruction a .add .directions .zero .divisor,
   instruction a .add .one .zero .tag]

/-- Prepare the direction comparisons for a state row. -/
def directionOffsets (a : Address (R := R)) : List (Instruction R) :=
  [instruction a .sub .remainder .one .leftOffset,
   instruction a .sub .leftOffset .leftCount .rightOffset]

/-- Replace the plain-state metadata with the left direction. -/
def useLeft (a : Address (R := R)) : List (Instruction R) :=
  [instruction a .add .two .zero .tag,
   instruction a .add .leftOffset .zero .directionRank]

/-- Override the left direction when the remainder lies in the right block. -/
def useRight (a : Address (R := R)) : List (Instruction R) :=
  [instruction a .add .three .zero .tag,
   instruction a .add .rightOffset .zero .directionRank]

/-- The row input is the serialized ordinal and three fixed block sizes. -/
structure Inputs (a : Address (R := R)) (s : RegisterState R)
    (ordinal columns leftCount directions : ℕ) : Prop where
  ordinal_eq : s.bank (a .ordinal) = ordinal
  columns_eq : s.bank (a .columns) = columns
  leftCount_eq : s.bank (a .leftCount) = leftCount
  directions_eq : s.bank (a .directions) = directions
  zero_eq : s.bank (a .zero) = 0
  one_eq : s.bank (a .one) = 1
  two_eq : s.bank (a .two) = 2
  three_eq : s.bank (a .three) = 3

/-- A guarded block retains the register state entirely if its guard is negative. -/
def guardedResult (a : Address (R := R)) (guard : Cell)
    (code : List (Instruction R)) (s : RegisterState R) : RegisterState R :=
  if 0 ≤ s.bank (a guard) then sequenceResult code s else s

private theorem sequenceResult_other (code : List (Instruction R)) (s : RegisterState R) (r : R)
    (h : ∀ i ∈ code, r ≠ i.destination) :
    (sequenceResult code s).bank r = s.bank r := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    change (sequenceResult tail (s.next i)).bank r = s.bank r
    rw [ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    exact i.execute_other s.bank (h i (List.mem_cons_self ..))

private theorem guardedResult_other (a : Address (R := R)) (g : Cell) (code : List (Instruction R))
    (s : RegisterState R) (r : R) (h : ∀ i ∈ code, r ≠ i.destination) :
    (guardedResult a g code s).bank r = s.bank r := by
  unfold guardedResult
  split
  · exact sequenceResult_other code s r h
  · rfl

/-- Stage before the physical quotient/remainder call. -/
def setup (a : Address (R := R)) (s : RegisterState R) : RegisterState R :=
  guardedResult a .offset (useState a) (sequenceResult (prepare a) s)

/-- The post-quotient state-only branch. -/
def chooseDirection (a : Address (R := R)) (s : RegisterState R) : RegisterState R :=
  let offsets := sequenceResult (directionOffsets a) s
  let left := guardedResult a .leftOffset (useLeft a) offsets
  guardedResult a .rightOffset (useRight a) left

/-- The box/state test encloses all post-quotient direction work. -/
def finish (a : Address (R := R)) (s : RegisterState R) : RegisterState R :=
  if 0 ≤ s.bank (a .offset) then chooseDirection a s else s

/-- The dividend and divisor copied to the Euclidean routine. -/
def rowDividend (ordinal columns : ℕ) : ℕ :=
  if ordinal < 2 * columns then ordinal else ordinal - 2 * columns

def rowDivisor (ordinal columns directions : ℕ) : ℕ :=
  if ordinal < 2 * columns then columns else directions

/-- Initialization establishes the correct pair of Euclidean inputs and the default row tag. -/
theorem setup_values (a : Address (R := R)) (s : RegisterState R)
    {ordinal columns leftCount directions : ℕ} (h : Inputs a s ordinal columns leftCount directions) :
    let t := setup a s
    t.bank (a .offset) = (ordinal : ℚ) - 2 * columns ∧
    t.bank (a .dividend) = rowDividend ordinal columns ∧
    t.bank (a .divisor) = rowDivisor ordinal columns directions ∧
    t.bank (a .tag) = (if ordinal < 2 * columns then 0 else 1) ∧
    t.bank (a .directionRank) = 0 := by
  have hnonnegative : 0 ≤ (ordinal : ℚ) - 2 * columns ↔ 2 * columns ≤ ordinal := by
    rw [sub_nonneg]
    exact_mod_cast (Iff.rfl : (2 * columns ≤ ordinal) ↔ (2 * columns ≤ ordinal))
  by_cases hbox : ordinal < 2 * columns
  · have hneg : ¬ 0 ≤ (ordinal : ℚ) - 2 * columns := fun hp => (not_le_of_gt hbox) (hnonnegative.mp hp)
    simp [setup, guardedResult, prepare, instruction, sequenceResult_bank, Instruction.execute,
      AtanhOperation.eval, a.injective.eq_iff, h.ordinal_eq, h.columns_eq, h.two_eq, h.zero_eq,
      rowDividend, rowDivisor, hbox, hneg]
  · have hle : 2 * columns ≤ ordinal := Nat.le_of_not_gt hbox
    have hnonneg := hnonnegative.mpr hle
    have hcast : ((ordinal - 2 * columns : ℕ) : ℚ) = (ordinal : ℚ) - 2 * columns := by
      simp only [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
    simp [setup, guardedResult, prepare, useState, instruction, sequenceResult_bank, Instruction.execute,
      AtanhOperation.eval, a.injective.eq_iff, h.ordinal_eq, h.columns_eq, h.two_eq, h.zero_eq,
      h.directions_eq, h.one_eq, rowDividend, rowDivisor, hbox, hnonneg, hcast]

/-- Rows are updated in place without changing any enclosing register outside the destinations. -/
theorem setup_preserves (a : Address (R := R)) (s : RegisterState R) (r : R)
    (h : r ∉ [a .offset, a .dividend, a .divisor, a .tag, a .directionRank]) :
    (setup a s).bank r = s.bank r := by
  unfold setup
  rw [guardedResult_other]
  · apply sequenceResult_other
    simp [prepare, instruction] at h ⊢
    tauto
  · simp [useState, instruction] at h ⊢
    tauto

/-- The direction offset tests encode the plain, left and right ranges. -/
def stateTag (leftCount remainder : ℕ) : ℕ :=
  if remainder = 0 then 1 else if remainder ≤ leftCount then 2 else 3

def localDirectionRank (leftCount remainder : ℕ) : ℕ :=
  if remainder = 0 then 0 else if remainder ≤ leftCount then remainder - 1 else remainder - (1 + leftCount)

/-- Initial row tag `1` denotes a plain state. The two optional updates yield tags `2` and `3`. -/
theorem chooseDirection_values (a : Address (R := R)) (s : RegisterState R)
    {leftCount remainder : ℕ} (hl : s.bank (a .leftCount) = leftCount)
    (hr : s.bank (a .remainder) = remainder) (hz : s.bank (a .zero) = 0)
    (h1 : s.bank (a .one) = 1) (h2 : s.bank (a .two) = 2) (h3 : s.bank (a .three) = 3)
    (htag : s.bank (a .tag) = 1) (hdir : s.bank (a .directionRank) = 0) :
    let t := chooseDirection a s
    t.bank (a .tag) = stateTag leftCount remainder ∧
    t.bank (a .directionRank) = localDirectionRank leftCount remainder := by
  have hleft : 0 ≤ (remainder : ℚ) - 1 ↔ 1 ≤ remainder := by
    rw [sub_nonneg]
    exact_mod_cast (Iff.rfl : (1 ≤ remainder) ↔ (1 ≤ remainder))
  have hright : 0 ≤ (remainder : ℚ) - 1 - leftCount ↔ 1 + leftCount ≤ remainder := by
    rw [sub_sub, sub_nonneg]
    exact_mod_cast (Iff.rfl : (1 + leftCount ≤ remainder) ↔ (1 + leftCount ≤ remainder))
  have hcastLeft (h : 1 ≤ remainder) : ((remainder - 1 : ℕ) : ℚ) = (remainder : ℚ) - 1 := by
    rw [Nat.cast_sub h, Nat.cast_one]
  have hcastRight (h : 1 + leftCount ≤ remainder) :
      ((remainder - (1 + leftCount) : ℕ) : ℚ) = (remainder : ℚ) - 1 - leftCount := by
    rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one, sub_sub]
  by_cases hp : remainder = 0
  · have hn1 : ¬ 0 ≤ (remainder : ℚ) - 1 := fun h => by have := hleft.mp h; omega
    have hn2 : ¬ 0 ≤ (remainder : ℚ) - 1 - leftCount := fun h => by have := hright.mp h; omega
    let offsets := sequenceResult (directionOffsets a) s
    have hvLeft : offsets.bank (a .leftOffset) = (remainder : ℚ) - 1 := by
      simp [offsets, directionOffsets, instruction, sequenceResult_bank, Instruction.execute,
        AtanhOperation.eval, a.injective.eq_iff, hr, h1]
    have hvRight : offsets.bank (a .rightOffset) = (remainder : ℚ) - 1 - leftCount := by
      simp [offsets, directionOffsets, instruction, sequenceResult_bank, Instruction.execute,
        AtanhOperation.eval, a.injective.eq_iff, hr, hl, h1]
    have hskipLeft : guardedResult a .leftOffset (useLeft a) offsets = offsets :=
      if_neg (fun h => hn1 (hvLeft ▸ h))
    have hskipRight : guardedResult a .rightOffset (useRight a) offsets = offsets :=
      if_neg (fun h => hn2 (hvRight ▸ h))
    change (guardedResult a .rightOffset (useRight a)
      (guardedResult a .leftOffset (useLeft a) offsets)).bank (a .tag) = stateTag leftCount remainder ∧
      (guardedResult a .rightOffset (useRight a)
        (guardedResult a .leftOffset (useLeft a) offsets)).bank (a .directionRank) = localDirectionRank leftCount remainder
    rw [hskipLeft, hskipRight]
    simp [offsets, directionOffsets, instruction, sequenceResult_bank, Instruction.execute,
      a.injective.eq_iff, stateTag, localDirectionRank, hp, htag, hdir]
  · have hp1 : 1 ≤ remainder := Nat.one_le_iff_ne_zero.mpr hp
    have hn1 := hleft.mpr hp1
    by_cases hlr : remainder ≤ leftCount
    · have hn2 : ¬ 0 ≤ (remainder : ℚ) - 1 - leftCount := fun h => by have := hright.mp h; omega
      simp [chooseDirection, guardedResult, directionOffsets, useLeft, instruction, sequenceResult_bank,
        Instruction.execute, AtanhOperation.eval, a.injective.eq_iff, hr, hl, hz, h1, h2, hn1, hn2,
        stateTag, localDirectionRank, hp, hlr, hcastLeft hp1]
    · have hp2 : 1 + leftCount ≤ remainder := by omega
      have hn2 := hright.mpr hp2
      simp [chooseDirection, guardedResult, directionOffsets, useLeft, useRight, instruction,
        sequenceResult_bank, Instruction.execute, AtanhOperation.eval, a.injective.eq_iff, hr, hl,
        hz, h1, h3, hn1, hn2, stateTag, localDirectionRank, hp, hlr, hcastRight hp2]

/-- Quotient, remainder and all surrounding registers survive the direction updates. -/
theorem finish_preserves (a : Address (R := R)) (s : RegisterState R) (r : R)
    (h : r ∉ [a .leftOffset, a .rightOffset, a .tag, a .directionRank]) :
    (finish a s).bank r = s.bank r := by
  unfold finish
  split
  · unfold chooseDirection
    rw [guardedResult_other, guardedResult_other]
    · apply sequenceResult_other
      simp [directionOffsets, instruction] at h ⊢
      tauto
    all_goals
      simp [useLeft, useRight, instruction] at h ⊢
      tauto
  · rfl

section Timing

variable [Fintype R]

private def blockTime (solver : KhachiyanBinarySolver) (code : List (Instruction R)) (B : ℕ) : ℕ :=
  code.length * stepBudget solver (listHeight code.length B) + 1

private def guardedRoutine (solver : KhachiyanBinarySolver) (a : Address (R := R))
    (guard : Cell) (code : List (Instruction R)) : Routine (Alphabet solver R) :=
  NonnegativeGuard.routine (routine solver code) (slot (a guard)) (Equiv.refl Bool)

omit [Fintype R] in
private theorem guardedFits (a : Address (R := R)) (guard : Cell)
    (code : List (Instruction R)) {s : RegisterState R} {B : ℕ} (h : BankFits B s) :
    BankFits (listHeight code.length B) (guardedResult a guard code s) := by
  unfold guardedResult
  split
  · exact (fixedList_bounds code s h).2
  · exact h.mono (le_listHeight _ _)

private def guardedInTime (solver : KhachiyanBinarySolver) (a : Address (R := R))
    (guard : Cell) (code : List (Instruction R)) (s : RegisterState R) {B : ℕ} (h : BankFits B s) :
    (guardedRoutine solver a guard code).Runs (memory solver s) (memory solver (guardedResult a guard code s))
      (blockTime solver code B + 3) := by
  have run := NonnegativeGuard.inTime (routine solver code) (slot (a guard)) (Equiv.refl Bool)
    (q := s.bank (a guard)) (by simp) (fun _ => fixedListInTime solver code s h)
  by_cases hg : 0 ≤ s.bank (a guard) <;>
    simpa [guardedRoutine, guardedResult, blockTime, hg] using run

/-- One fixed routine selects the Euclidean operands. -/
def setupRoutine (solver : KhachiyanBinarySolver) (a : Address (R := R)) : Routine (Alphabet solver R) :=
  (routine solver (prepare a)).followedBy (guardedRoutine solver a .offset (useState a))

def setupHeight (B : ℕ) : ℕ := listHeight 3 (listHeight 6 B)

def setupTime (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ :=
  (6 * stepBudget solver (listHeight 6 B) + 1) + (3 * stepBudget solver (setupHeight B) + 1 + 3)

omit [Fintype R] in
theorem setup_fits (a : Address (R := R)) (s : RegisterState R) {B : ℕ} (h : BankFits B s) :
    BankFits (setupHeight B) (setup a s) :=
  guardedFits a .offset (useState a) (fixedList_bounds (prepare a) s h).2

def setupInTime (solver : KhachiyanBinarySolver) (a : Address (R := R)) (s : RegisterState R)
    {B : ℕ} (h : BankFits B s) :
    (setupRoutine solver a).Runs (memory solver s) (memory solver (setup a s)) (setupTime solver B) :=
  Routine.followedByInTime _ _ (fixedListInTime solver (prepare a) s h)
    (guardedInTime solver a .offset (useState a) _ (fixedList_bounds (prepare a) s h).2)

private def directionRoutine (solver : KhachiyanBinarySolver) (a : Address (R := R)) : Routine (Alphabet solver R) :=
  ((routine solver (directionOffsets a)).followedBy (guardedRoutine solver a .leftOffset (useLeft a))).followedBy
    (guardedRoutine solver a .rightOffset (useRight a))

def finishHeight (B : ℕ) : ℕ := listHeight 2 (listHeight 2 (listHeight 2 B))

def finishTime (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ :=
  (2 * stepBudget solver (listHeight 2 B) + 1) +
    (2 * stepBudget solver (listHeight 2 (listHeight 2 B)) + 1 + 3) +
    (2 * stepBudget solver (finishHeight B) + 1 + 3) + 3

/-- Box rows retain their default tag. State rows classify the Euclidean remainder. -/
def finishRoutine (solver : KhachiyanBinarySolver) (a : Address (R := R)) : Routine (Alphabet solver R) :=
  NonnegativeGuard.routine (directionRoutine solver a) (slot (a .offset)) (Equiv.refl Bool)

private def directionInTime (solver : KhachiyanBinarySolver) (a : Address (R := R)) (s : RegisterState R)
    {B : ℕ} (h : BankFits B s) :
    (directionRoutine solver a).Runs (memory solver s) (memory solver (chooseDirection a s))
      ((2 * stepBudget solver (listHeight 2 B) + 1) +
        (2 * stepBudget solver (listHeight 2 (listHeight 2 B)) + 1 + 3) +
        (2 * stepBudget solver (finishHeight B) + 1 + 3)) := by
  have ho := (fixedList_bounds (directionOffsets a) s h).2
  have hl := guardedFits a .leftOffset (useLeft a) ho
  exact Routine.followedByInTime _ _ (Routine.followedByInTime _ _
    (fixedListInTime solver (directionOffsets a) s h)
    (guardedInTime solver a .leftOffset (useLeft a) _ ho))
    (guardedInTime solver a .rightOffset (useRight a) _ hl)

def finishInTime (solver : KhachiyanBinarySolver) (a : Address (R := R)) (s : RegisterState R)
    {B : ℕ} (h : BankFits B s) :
    (finishRoutine solver a).Runs (memory solver s) (memory solver (finish a s)) (finishTime solver B) := by
  have run := NonnegativeGuard.inTime (directionRoutine solver a) (slot (a .offset)) (Equiv.refl Bool)
    (q := s.bank (a .offset)) (by simp) (fun _ => directionInTime solver a s h)
  by_cases hg : 0 ≤ s.bank (a .offset) <;> simpa [finishRoutine, finish, finishTime, hg] using run

omit [Fintype R] in
theorem finish_fits (a : Address (R := R)) (s : RegisterState R) {B : ℕ} (h : BankFits B s) :
    BankFits (finishHeight B) (finish a s) := by
  unfold finish
  split
  · exact guardedFits a .rightOffset (useRight a)
      (guardedFits a .leftOffset (useLeft a) (fixedList_bounds (directionOffsets a) s h).2)
  · exact h.mono ((le_listHeight 2 B).trans ((le_listHeight 2 _).trans (le_listHeight 2 _)))

end Timing

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowRegisters
