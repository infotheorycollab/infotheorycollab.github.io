import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinStencilArithmetic
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinStencilTriplet

/-! # Actual scalar weight evaluation for a Bernstein Hessian coordinate -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinStencilWeight

abbrev Visit := BernsteinStencilVisit.Register
abbrev Arithmetic := BernsteinStencilArithmetic.Register
abbrev Register := Visit ⊕ Arithmetic
abbrev Order := BernsteinStencilArithmetic.Order

instance (solver : KhachiyanBinarySolver) : DecidableEq (Stack solver Register) :=
  RegisterEmbedding.stackDecidableEq solver

private def left : Visit ↪ Register := ⟨Sum.inl, by intro _ _ h; exact Sum.inl.inj h⟩
private def right : Arithmetic ↪ Register := ⟨Sum.inr, by intro _ _ h; exact Sum.inr.inj h⟩

def leftState (s : RegisterState Register) : RegisterState Visit :=
  ⟨fun r => s.bank (.inl r), s.held⟩

def rightState (s : RegisterState Register) : RegisterState Arithmetic :=
  ⟨fun r => s.bank (.inr r), s.held⟩

private def saveOne (j : Fin 3) (r : Arithmetic) : Instruction Register :=
  ⟨.mul, .inr .one, .inl (.inr (BernsteinStencilVisit.weight j)), .inr r⟩

private def saveWeights : List (Instruction Register) :=
  [saveOne 0 .atZero, saveOne 1 .atOne, saveOne 2 .atTwo]

private def shifts : List (Fin 3) := List.finRange 3

private def visitRoutine (solver : KhachiyanBinarySolver) : Routine (Alphabet solver Register) :=
  RoutineTapeEmbedding.routine (registerWiring solver left) (Routine.sequence (BernsteinStencilVisit.routine solver) shifts)

private def arithmeticRoutine (solver : KhachiyanBinarySolver) (kind : Order) : Routine (Alphabet solver Register) :=
  RoutineTapeEmbedding.routine (registerWiring solver right) (RationalRegisters.routine solver (BernsteinStencilArithmetic.code kind))

def routine (solver : KhachiyanBinarySolver) (kind : Order) : Routine (Alphabet solver Register) :=
  (visitRoutine solver).followedBy
    ((RationalRegisters.routine solver saveWeights).followedBy (arithmeticRoutine solver kind))

private noncomputable def visited (s : RegisterState Register) (degree column : ℕ) : RegisterState Register :=
  installed left s.bank (BernsteinStencilVisit.visitResult shifts (leftState s) degree column)

private noncomputable def ready (s : RegisterState Register) (degree column : ℕ) : RegisterState Register :=
  sequenceResult saveWeights (visited s degree column)

noncomputable def output (s : RegisterState Register) (degree column : ℕ) (kind : Order) : RegisterState Register :=
  let u := ready s degree column
  installed right u.bank (sequenceResult (BernsteinStencilArithmetic.code kind) (rightState u))

private def visitedWidth (degree B : ℕ) : ℕ := B + BernsteinStencilVisit.visitWidth degree 3 B

def width (kind : Order) (degree B : ℕ) : ℕ :=
  listHeight (BernsteinStencilArithmetic.code kind).length (listHeight 3 (visitedWidth degree B))

def time (solver : KhachiyanBinarySolver) (kind : Order) (degree B : ℕ) : ℕ :=
  BernsteinStencilVisit.visitTime solver degree 3 B +
    ((3 * stepBudget solver (listHeight 3 (visitedWidth degree B)) + 1) +
      ((BernsteinStencilArithmetic.code kind).length * stepBudget solver (width kind degree B) + 1))

structure Execution (solver : KhachiyanBinarySolver) (kind : Order) (s : RegisterState Register)
    (degree column originalDegree B : ℕ) (x : ℚ) where
  run : (routine solver kind).Runs (memory solver s) (memory solver (output s degree column kind)) (time solver kind degree B)
  fits : BankFits (width kind degree B) (output s degree column kind)
  exact_value : (output s degree column kind).bank (.inr .result) =
    let w := fun i => BernsteinHessianFactors.shiftedWeight degree column i x
    BernsteinStencilArithmetic.weight originalDegree (w 0) (w 1) (w 2) kind

private def withDecider {K : Type} {Γ : K → Type} {first second : DecidableEq K}
    {r : Routine Γ} {start finish : ∀ k, List (Γ k)} {t : ℕ}
    (run : @Routine.Runs K Γ first r start finish t) : @Routine.Runs K Γ second r start finish t := by
  have eq : first = second := by funext x y; exact Subsingleton.elim _ _
  exact eq ▸ run

private theorem load_result (s : RegisterState Register) (one : s.bank (.inr .one) = 1) (r : Arithmetic) :
    (sequenceResult saveWeights s).bank (.inr r) =
      if r = .atTwo then s.bank (.inl (.inr (BernsteinStencilVisit.weight 2)))
      else if r = .atOne then s.bank (.inl (.inr (BernsteinStencilVisit.weight 1)))
      else if r = .atZero then s.bank (.inl (.inr (BernsteinStencilVisit.weight 0))) else s.bank (.inr r) := by
  simp [sequenceResult_bank, saveWeights, saveOne, Instruction.execute, AtanhOperation.eval, Function.update_apply, one]

private theorem keep_right (s : RegisterState Register) (degree column : ℕ) (r : Arithmetic) :
    (visited s degree column).bank (.inr r) = s.bank (.inr r) :=
  installed_other left _ _ (by rintro ⟨j, h⟩; cases h)

/-- Evaluate all three guarded shifts, then combine their exact values in a
fixed number of rational instructions. -/
noncomputable def inTime (solver : KhachiyanBinarySolver) (kind : Order) (s : RegisterState Register)
    {degree column originalDegree B : ℕ} {x : ℚ}
    (input : BernsteinStencilVisit.Input (leftState s) degree column x)
    (hDegree : s.bank (.inr .degree) = (originalDegree : ℚ)) (one : s.bank (.inr .one) = 1)
    (two : s.bank (.inr .two) = 2) (fit : BankFits B s) : Execution solver kind s degree column originalDegree B x := by
  let u := visited s degree column
  let a := ready s degree column
  let inputFits : BankFits B (leftState s) := ⟨fun r => fit.values (.inl r), fit.held⟩
  let eval := BernsteinStencilVisit.visitsInTime solver shifts (leftState s) input inputFits
  have actual := registerRunFromInTime solver left (Routine.sequence (BernsteinStencilVisit.routine solver) shifts) s
    eval.run (fun _ => rfl) rfl
  have visitedFits : BankFits (visitedWidth degree B) u := by
    have value_le : BernsteinStencilVisit.visitWidth degree shifts.length B ≤ visitedWidth degree B := by
      simp [visitedWidth, shifts]
    have out := eval.fits.mono value_le
    refine ⟨?_, out.held⟩
    intro r
    rcases r with r | r
    · change BernsteinRatHeight ((installed left s.bank
        (BernsteinStencilVisit.visitResult shifts (leftState s) degree column)).bank (left r)) _
      rw [installed_at]
      exact out.values r
    · change BernsteinRatHeight ((visited s degree column).bank (.inr r)) _
      rw [keep_right]
      exact (fit.values (.inr r)).mono (Nat.le_add_right _ _)
  have aFits : BankFits (listHeight 3 (visitedWidth degree B)) a := (fixedList_bounds saveWeights u visitedFits).2
  have smallFits : BankFits (listHeight 3 (visitedWidth degree B)) (rightState a) :=
    ⟨fun r => aFits.values (.inr r), aFits.held⟩
  have saveTime := fixedListInTime solver saveWeights u visitedFits
  let arithmetic := BernsteinStencilArithmetic.code kind
  let z := sequenceResult arithmetic (rightState a)
  have arithmeticTime := fixedListInTime solver arithmetic (rightState a) smallFits
  have finish := registerRunFromInTime solver right (RationalRegisters.routine solver arithmetic) a
    arithmeticTime (fun _ => rfl) rfl
  have resultFits : BankFits (width kind degree B) z := (fixedList_bounds arithmetic (rightState a) smallFits).2
  have zFits : BankFits (width kind degree B) (output s degree column kind) := by
    refine ⟨?_, resultFits.held⟩
    intro r
    rcases r with r | r
    · have preserved : (output s degree column kind).bank (.inl r) = a.bank (.inl r) :=
        installed_other right _ _ (by rintro ⟨i, h⟩; cases h)
      rw [preserved]
      exact (aFits.values (.inl r)).mono (le_listHeight _ _)
    · change BernsteinRatHeight ((installed right a.bank z).bank (right r)) _
      rw [installed_at]
      exact resultFits.values r
  refine ⟨?_, zFits, ?_⟩
  · have saveLength : saveWeights.length = 3 := rfl
    have combined := Routine.followedByInTime _ _ actual (Routine.followedByInTime _ _ saveTime finish)
    simpa only [routine, visitRoutine, arithmeticRoutine, output, time, shifts, List.length_finRange,
      saveLength, width, a, arithmetic] using
      withDecider (second := inferInstanceAs (DecidableEq (Stack solver Register))) combined
  · have keepOne : u.bank (.inr .one) = 1 := (keep_right s degree column .one).trans one
    have weights (i : Fin 3) : u.bank (.inl (.inr (BernsteinStencilVisit.weight i))) =
        BernsteinHessianFactors.shiftedWeight degree column i.val x := by
      change (installed left _ _).bank (left (.inr (BernsteinStencilVisit.weight i))) = _
      have present : i ∈ shifts := by simp [shifts]
      rw [installed_at, eval.exact_weights i, ite_eq_left present]
    have h₀ : (rightState a).bank .atZero = BernsteinHessianFactors.shiftedWeight degree column 0 x := by
      simpa [rightState, a, ready, u, load_result _ keepOne] using weights 0
    have h₁ : (rightState a).bank .atOne = BernsteinHessianFactors.shiftedWeight degree column 1 x := by
      simpa [rightState, a, ready, u, load_result _ keepOne] using weights 1
    have h₂ : (rightState a).bank .atTwo = BernsteinHessianFactors.shiftedWeight degree column 2 x := by
      simpa [rightState, a, ready, u, load_result _ keepOne] using weights 2
    have degreeWord : (rightState a).bank .degree = (originalDegree : ℚ) := by
      simp [rightState, a, ready, u, load_result _ keepOne, keep_right, hDegree]
    have oneWord : (rightState a).bank .one = 1 := by
      simp [rightState, a, ready, u, load_result _ keepOne, keep_right, one]
    have twoWord : (rightState a).bank .two = 2 := by
      simp [rightState, a, ready, u, load_result _ keepOne, keep_right, two]
    change (installed right a.bank z).bank (right .result) = _
    rw [installed_at]
    exact BernsteinStencilArithmetic.result_exact kind (rightState a) originalDegree _ _ _ degreeWord h₀ h₁ h₂ oneWord twoWord

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinStencilWeight
