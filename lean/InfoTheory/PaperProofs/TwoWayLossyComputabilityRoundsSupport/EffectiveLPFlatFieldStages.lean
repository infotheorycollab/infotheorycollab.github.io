import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowValidityArithmetic
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterGuard

/-! # Fixed register stages of the flat LP field decoder -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.LPFlatField

open RationalRegisters

inductive Cell where
  | ordinal | columnCount | zero | one | two | offset | stride | row | column | tag | columnOffset
  deriving DecidableEq

instance : Fintype Cell := ⟨
  {.ordinal, .columnCount, .zero, .one, .two, .offset, .stride, .row, .column, .tag, .columnOffset},
  by intro r; cases r <;> simp⟩

variable {R : Type} [DecidableEq R]

abbrev Address (R : Type) := Cell ↪ R

private def instruction (a : Address R) (op : AtanhOperation) (x y z : Cell) : Instruction R :=
  ⟨op, a x, a y, a z⟩

/-- The initial address is an objective coefficient. The offset is the constraint guard. -/
def prepareCode (a : Address R) : List (Instruction R) :=
  [instruction a .sub .ordinal .columnCount .offset,
   instruction a .add .columnCount .one .stride,
   instruction a .add .zero .zero .row,
   instruction a .add .ordinal .zero .column,
   instruction a .add .zero .zero .tag]

def prepared (a : Address R) (s : RegisterState R) : RegisterState R := sequenceResult (prepareCode a) s

/-- After Euclidean division, the default constraint tag is a matrix coefficient. -/
def constraintCode (a : Address R) : List (Instruction R) :=
  [instruction a .sub .column .columnCount .columnOffset,
   instruction a .add .one .zero .tag]

def rhsCode (a : Address R) : List (Instruction R) := [instruction a .add .two .zero .tag]

def tagged (a : Address R) (s : RegisterState R) : RegisterState R :=
  let t := sequenceResult (constraintCode a) s
  if 0 ≤ t.bank (a .columnOffset) then sequenceResult (rhsCode a) t else t

/-- The ordinal, variable count and literal words are canonical registers. -/
structure Inputs (a : Address R) (s : RegisterState R) (columnCount ordinal : ℕ) : Prop where
  ordinal_eq : s.bank (a .ordinal) = ordinal
  variables_eq : s.bank (a .columnCount) = columnCount
  zero_eq : s.bank (a .zero) = 0
  one_eq : s.bank (a .one) = 1
  two_eq : s.bank (a .two) = 2

theorem prepared_values (a : Address R) (s : RegisterState R) {columnCount ordinal : ℕ}
    (h : Inputs a s columnCount ordinal) :
    let p := prepared a s
    p.bank (a .offset) = (ordinal : ℚ) - columnCount ∧ p.bank (a .stride) = ((columnCount + 1 : ℕ) : ℚ) ∧
    p.bank (a .row) = 0 ∧ p.bank (a .column) = ordinal ∧ p.bank (a .tag) = 0 := by
  simp [prepared, prepareCode, instruction, sequenceResult_bank, Instruction.execute, AtanhOperation.eval,
    a.injective.eq_iff, h.ordinal_eq, h.variables_eq, h.zero_eq, h.one_eq]

theorem prepared_preserves (a : Address R) (s : RegisterState R) (r : R)
    (h : r ∉ [a .offset, a .stride, a .row, a .column, a .tag]) : (prepared a s).bank r = s.bank r := by
  apply BernsteinRowValidity.result_other
  intro i hi
  simp only [prepareCode, instruction, List.mem_cons, List.not_mem_nil, or_false] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> tauto

theorem tagged_preserves (a : Address R) (s : RegisterState R) (r : R)
    (hoff : r ≠ a .columnOffset) (htag : r ≠ a .tag) : (tagged a s).bank r = s.bank r := by
  simp only [tagged]
  have hconstraint : (sequenceResult (constraintCode a) s).bank r = s.bank r := by
    apply BernsteinRowValidity.result_other
    intro i hi
    simp only [constraintCode, instruction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hoff
    · exact htag
  split
  · have hRhs : (sequenceResult (rhsCode a) (sequenceResult (constraintCode a) s)).bank r =
        (sequenceResult (constraintCode a) s).bank r := by
      apply BernsteinRowValidity.result_other
      intro i hi
      simp only [rhsCode, List.mem_singleton] at hi
      subst i
      exact htag
    exact hRhs.trans hconstraint
  · exact hconstraint

/-- Among legitimate remainders only the final column can activate the RHS tag. -/
theorem tagged_value (a : Address R) (s : RegisterState R) {columnCount column : ℕ}
    (hc : s.bank (a .column) = column) (hv : s.bank (a .columnCount) = columnCount)
    (h0 : s.bank (a .zero) = 0) (h1 : s.bank (a .one) = 1) (h2 : s.bank (a .two) = 2)
    (hb : column < columnCount + 1) :
    (tagged a s).bank (a .tag) = (if column = columnCount then 2 else 1) := by
  let t := sequenceResult (constraintCode a) s
  have hOffset : t.bank (a .columnOffset) = (column : ℚ) - columnCount := by
    simp [t, constraintCode, instruction, sequenceResult_bank, Instruction.execute,
      AtanhOperation.eval, a.injective.eq_iff, hc, hv]
  have hGuard : 0 ≤ t.bank (a .columnOffset) ↔ column = columnCount := by
    rw [hOffset, sub_nonneg]
    have hn : ((columnCount : ℚ) ≤ (column : ℚ)) ↔ columnCount ≤ column := by
      exact_mod_cast (Iff.rfl : (columnCount ≤ column) ↔ (columnCount ≤ column))
    rw [hn]
    omega
  change (if 0 ≤ t.bank (a .columnOffset) then sequenceResult (rhsCode a) t else t).bank (a .tag) = _
  by_cases he : column = columnCount
  · rw [ite_eq_left (hGuard.mpr he), ite_eq_left he]
    simp [t, rhsCode, constraintCode, instruction, sequenceResult_bank, Instruction.execute,
      AtanhOperation.eval, a.injective.eq_iff, h0, h2]
  · rw [ite_eq_right (fun h => he (hGuard.mp h)), ite_eq_right he]
    simp [t, constraintCode, instruction, sequenceResult_bank, Instruction.execute,
      AtanhOperation.eval, a.injective.eq_iff, h0, h1]

def prepareHeight (B : ℕ) : ℕ := listHeight 5 B

def tagHeight (H : ℕ) : ℕ := listHeight 1 (listHeight 2 H)

theorem prepare_fits (a : Address R) (s : RegisterState R) {B : ℕ} (h : BankFits B s) :
    BankFits (prepareHeight B) (prepared a s) := (fixedList_bounds (prepareCode a) s h).2

theorem tag_fits (a : Address R) (s : RegisterState R) {H : ℕ} (h : BankFits H s) :
    BankFits (tagHeight H) (tagged a s) := by
  have hs := (fixedList_bounds (constraintCode a) s h).2
  simp only [tagged]
  split
  · exact (fixedList_bounds (rhsCode a) _ hs).2
  · exact hs.mono (le_listHeight 1 _)

def prepareTime (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ := 5 * stepBudget solver (prepareHeight B) + 1

def tagTime (solver : KhachiyanBinarySolver) (H : ℕ) : ℕ :=
  (2 * stepBudget solver (listHeight 2 H) + 1) + (stepBudget solver (tagHeight H) + 1 + 3)

variable [Fintype R]

def prepareInTime (solver : KhachiyanBinarySolver) (a : Address R) (s : RegisterState R)
    {B : ℕ} (h : BankFits B s) :
    (routine solver (prepareCode a)).Runs (memory solver s) (memory solver (prepared a s)) (prepareTime solver B) :=
  fixedListInTime solver (prepareCode a) s h

private def rhsRoutine (solver : KhachiyanBinarySolver) (a : Address R) : Routine (Alphabet solver R) :=
  NonnegativeGuard.routine (routine solver (rhsCode a)) (slot (a .columnOffset)) (Equiv.refl Bool)

def tagRoutine (solver : KhachiyanBinarySolver) (a : Address R) : Routine (Alphabet solver R) :=
  (routine solver (constraintCode a)).followedBy (rhsRoutine solver a)

def tagInTime (solver : KhachiyanBinarySolver) (a : Address R) (s : RegisterState R)
    {H : ℕ} (h : BankFits H s) :
    (tagRoutine solver a).Runs (memory solver s) (memory solver (tagged a s)) (tagTime solver H) := by
  let t := sequenceResult (constraintCode a) s
  have hs : BankFits (listHeight 2 H) t := (fixedList_bounds (constraintCode a) s h).2
  have hr : (routine solver (rhsCode a)).Runs (memory solver t) (memory solver (sequenceResult (rhsCode a) t))
      (stepBudget solver (tagHeight H) + 1) := by
    simpa [rhsCode, tagHeight] using fixedListInTime solver (rhsCode a) t hs
  have run := NonnegativeGuard.inTime (routine solver (rhsCode a)) (slot (a .columnOffset)) (Equiv.refl Bool)
    (q := t.bank (a .columnOffset)) (by simp) (fun _ => hr)
  have hRun : (rhsRoutine solver a).Runs (memory solver t) (memory solver (tagged a s))
      (stepBudget solver (tagHeight H) + 1 + 3) := by
    change (rhsRoutine solver a).Runs (memory solver t)
      (memory solver (if 0 ≤ t.bank (a .columnOffset) then sequenceResult (rhsCode a) t else t)) _
    by_cases hg : 0 ≤ t.bank (a .columnOffset) <;> simpa [rhsRoutine, hg] using run
  exact Routine.followedByInTime _ _ (fixedListInTime solver (constraintCode a) s h) hRun

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.LPFlatField
