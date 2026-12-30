import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinShiftedWeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinHessianStencil

/-! # Store one shifted scalar weight while retaining the next stencil inputs -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinStencilVisit

abbrev Parameter := (Fin 3 ⊕ Fin 3) ⊕ Fin 3
abbrev Register := BernsteinShiftedWeight.Register ⊕ Parameter

abbrev degree : Parameter := .inl (.inl 0)
abbrev column : Parameter := .inl (.inl 1)
abbrev point : Parameter := .inl (.inl 2)
abbrev literal (j : Fin 3) : Parameter := .inl (.inr j)
abbrev weight (j : Fin 3) : Parameter := .inr j

instance (solver : KhachiyanBinarySolver) : DecidableEq (Stack solver Register) :=
  RegisterEmbedding.stackDecidableEq solver

private def embed : BernsteinShiftedWeight.Register ↪ Register := ⟨Sum.inl, fun _ _ => Sum.inl.inj⟩

private def readFrom (source : Parameter) (destination : BernsteinShiftedWeight.Register) : Instruction Register :=
  ⟨.mul, .inr (literal 1), .inr source, .inl destination⟩

private def setup (shift : Fin 3) : List (Instruction Register) :=
  [readFrom degree (.inl .degree), readFrom column (.inr .column), readFrom point (.inl .point),
    readFrom (literal 1) (.inl .one), readFrom (literal shift) (.inr .shift)]

private def save (shift : Fin 3) : List (Instruction Register) :=
  [⟨.mul, .inr (literal 1), .inl (.inl .coefficient), .inr (weight shift)⟩]

private def subroutine (solver : KhachiyanBinarySolver) : Routine (Alphabet solver Register) :=
  RoutineTapeEmbedding.routine (registerWiring solver embed) (BernsteinShiftedWeight.routine solver)

def routine (solver : KhachiyanBinarySolver) (shift : Fin 3) : Routine (Alphabet solver Register) :=
  (RationalRegisters.routine solver (setup shift)).followedBy
    ((subroutine solver).followedBy (RationalRegisters.routine solver (save shift)))

private def select (s : RegisterState Register) : RegisterState BernsteinShiftedWeight.Register :=
  ⟨fun r => s.bank (.inl r), s.held⟩

noncomputable def output (s : RegisterState Register) (n j : ℕ) (shift : Fin 3) : RegisterState Register :=
  let start := sequenceResult (setup shift) s
  let computed := BernsteinShiftedWeight.output (select start) n j shift.val
  sequenceResult (save shift) (installed embed start.bank computed)

structure Input (s : RegisterState Register) (n j : ℕ) (x : ℚ) : Prop where
  degree_eq : s.bank (.inr degree) = (n : ℚ)
  column_eq : s.bank (.inr column) = (j : ℚ)
  point_eq : s.bank (.inr point) = x
  literal_eq : ∀ i, s.bank (.inr (literal i)) = (i.val : ℚ)

private theorem setup_values (s : RegisterState Register) (shift : Fin 3) (r : Register)
    (one : s.bank (.inr (literal 1)) = 1) :
    (sequenceResult (setup shift) s).bank r =
      if r = .inl (.inr .shift) then s.bank (.inr (literal shift))
      else if r = .inl (.inl .one) then 1
      else if r = .inl (.inl .point) then s.bank (.inr point)
      else if r = .inl (.inr .column) then s.bank (.inr column)
      else if r = .inl (.inl .degree) then s.bank (.inr degree) else s.bank r := by
  simp [sequenceResult_bank, setup, readFrom, Instruction.execute, AtanhOperation.eval, Function.update_apply, one]

private theorem foreign (s : RegisterState Register) (out : RegisterState BernsteinShiftedWeight.Register) (r : Parameter) :
    (installed embed s.bank out).bank (.inr r) = s.bank (.inr r) := by
  exact installed_other embed _ out (by rintro ⟨j, h⟩; cases h)

private theorem save_value (s : RegisterState Register) (shift : Fin 3) (r : Parameter) :
    (sequenceResult (save shift) s).bank (.inr r) = if r = weight shift then
      s.bank (.inr (literal 1)) * s.bank (.inl (.inl .coefficient)) else s.bank (.inr r) := by
  simp [sequenceResult_bank, save, Instruction.execute, AtanhOperation.eval, Function.update_apply]

theorem parameter_preserved (s : RegisterState Register) (shift : Fin 3) (n j : ℕ) (r : Parameter)
    (different : r ≠ weight shift) (one : s.bank (.inr (literal 1)) = 1) :
    (output s n j shift).bank (.inr r) = s.bank (.inr r) := by
  rw [output, save_value, ite_eq_right different, foreign]
  simp [setup_values s shift _ one]

def width (n B : ℕ) : ℕ := listHeight 1 (BernsteinShiftedWeight.width n (listHeight 5 B))

private theorem setupWidth_le (n B : ℕ) : listHeight 5 B ≤ BernsteinShiftedWeight.width n (listHeight 5 B) := by
  let base := listHeight 3 (listHeight 5 B)
  let steps := BernsteinWeight.code.length
  calc
    listHeight 5 B ≤ base := le_listHeight _ _
    _ ≤ base + 1 := Nat.le_succ base
    _ = 1 * (base + 1) := (Nat.one_mul _).symm
    _ ≤ (n + 2) ^ steps * (base + 1) := Nat.mul_le_mul_right _ (Nat.one_le_pow steps (n + 2) (Nat.succ_pos (n + 1)))

def time (solver : KhachiyanBinarySolver) (n B : ℕ) : ℕ :=
  (5 * stepBudget solver (listHeight 5 B) + 1) +
    (BernsteinShiftedWeight.time solver n (listHeight 5 B) +
      (stepBudget solver (listHeight 1 (BernsteinShiftedWeight.width n (listHeight 5 B))) + 1))

structure Execution (solver : KhachiyanBinarySolver) (s : RegisterState Register) (n j B : ℕ) (shift : Fin 3) (x : ℚ) where
  run : (routine solver shift).Runs (memory solver s) (memory solver (output s n j shift)) (time solver n B)
  fits : BankFits (width n B) (output s n j shift)
  exact_weight : (output s n j shift).bank (.inr (weight shift)) = BernsteinHessianFactors.shiftedWeight n j shift.val x

private def withDecider {K : Type} {Γ : K → Type} {first second : DecidableEq K}
    {r : Routine Γ} {start finish : ∀ k, List (Γ k)} {t : ℕ}
    (run : @Routine.Runs K Γ first r start finish t) : @Routine.Runs K Γ second r start finish t := by
  have eq : first = second := by funext x y; exact Subsingleton.elim _ _
  exact eq ▸ run

set_option maxHeartbeats 600000 in
/-- A preloaded coordinate retains its degree, point and index, while the
in-range shifted scalar result is written to the named stencil register. -/
noncomputable def inTime (solver : KhachiyanBinarySolver) (s : RegisterState Register) (shift : Fin 3)
    {n j B : ℕ} {x : ℚ} (inputs : Input s n j x) (fits : BankFits B s) : Execution solver s n j B shift x := by
  let before := sequenceResult (setup shift) s
  let small := select before
  have load := fixedListInTime solver (setup shift) s fits
  have loadedFits : BankFits (listHeight 5 B) before := (fixedList_bounds (setup shift) s fits).2
  have one : s.bank (.inr (literal 1)) = 1 := by simpa using inputs.literal_eq 1
  have smallFits : BankFits (listHeight 5 B) small := ⟨fun r => loadedFits.values (.inl r), loadedFits.held⟩
  have hDegree : small.bank (.inl .degree) = (n : ℚ) := by
    simp [small, select, before, setup_values s shift _ one, inputs.degree_eq]
  have hColumn : small.bank (.inr .column) = (j : ℚ) := by
    simp [small, select, before, setup_values s shift _ one, inputs.column_eq]
  have hPoint : small.bank (.inl .point) = x := by
    simp [small, select, before, setup_values s shift _ one, inputs.point_eq]
  have hOne : small.bank (.inl .one) = 1 := by simp [small, select, before, setup_values s shift _ one]
  have hShift : small.bank (.inr .shift) = (shift.val : ℚ) := by
    simp [small, select, before, setup_values s shift _ one, inputs.literal_eq]
  have visit := BernsteinShiftedWeight.inTime solver small x hDegree hPoint hOne hColumn hShift smallFits
  let actual := BernsteinShiftedWeight.output small n j shift.val
  let stored := installed embed before.bank actual
  have embedRun := registerRunFromInTime solver embed (BernsteinShiftedWeight.routine solver) before
    visit.run (fun _ => rfl) rfl
  have storedFits : BankFits (BernsteinShiftedWeight.width n (listHeight 5 B)) stored := by
    refine ⟨?_, visit.fits.held⟩
    intro r
    rcases r with r | r
    · exact (installed_at embed before.bank actual r).symm ▸ visit.fits.values r
    · change BernsteinRatHeight ((installed embed before.bank actual).bank (.inr r)) _
      rw [foreign]
      exact (loadedFits.values (.inr r)).mono (setupWidth_le n B)
  have write := fixedListInTime solver (save shift) stored storedFits
  refine ⟨?_, (fixedList_bounds (save shift) stored storedFits).2, ?_⟩
  · have setupLength : (setup shift).length = 5 := rfl
    have saveLength : (save shift).length = 1 := rfl
    have combined := Routine.followedByInTime _ _ load (Routine.followedByInTime _ _ embedRun write)
    simpa only [routine, output, time, subroutine, setupLength, saveLength, Nat.one_mul, stored, actual, small, before] using
      withDecider (second := inferInstanceAs (DecidableEq (Stack solver Register))) combined
  · have hValue : stored.bank (.inl (.inl .coefficient)) = actual.bank (.inl .coefficient) :=
      installed_at embed before.bank actual (.inl .coefficient)
    have hConstant : stored.bank (.inr (literal 1)) = 1 := by
      change (installed embed before.bank actual).bank (.inr (literal 1)) = 1
      rw [foreign]
      simp [before, setup_values s shift _ one, one]
    change (sequenceResult (save shift) stored).bank (.inr (weight shift)) = _
    rw [save_value, ite_eq_left rfl, hConstant, one_mul, hValue]
    exact visit.exact_value

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinStencilVisit
