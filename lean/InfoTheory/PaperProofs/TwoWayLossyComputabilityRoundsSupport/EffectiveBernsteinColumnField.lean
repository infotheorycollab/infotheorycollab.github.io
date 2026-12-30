import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinUnrankExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerRegisterEmbedding

/-! # Shared unranking and register views for Bernstein LP fields -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFields

variable {R V : Type}

/-- Read a logical data view while retaining the ambient solver's operand tapes. -/
def readView (view : V ↪ R) (s : RegisterState R) : RegisterState V :=
  ⟨fun r => s.bank (view r), s.held⟩

theorem readView_fits (view : V ↪ R) {s : RegisterState R} {B : ℕ} (h : BankFits B s) :
    BankFits B (readView view s) := ⟨fun r => h.values (view r), h.held⟩

theorem installed_fits (view : V ↪ R) {s : RegisterState R} {t : RegisterState V} {B : ℕ}
    (h : BankFits B s) (ht : BankFits B t) : BankFits B (installed view s.bank t) := by
  refine ⟨fun r => ?_, ht.held⟩
  by_cases hr : r ∈ Set.range view
  · obtain ⟨v, rfl⟩ := hr
    rw [installed_at]
    exact ht.values v
  · rw [installed_other _ _ _ hr]
    exact h.values r

/-- The choice of key equality instance leaves the run unchanged. -/
def runWithDecider {K : Type} {Γ : K → Type} {first second : DecidableEq K}
    {r : Routine Γ} {start finish : ∀ k, List (Γ k)} {time : ℕ}
    (run : @Routine.Runs K Γ first r start finish time) : @Routine.Runs K Γ second r start finish time := by
  have h : first = second := by funext a b; exact Subsingleton.elim _ _
  exact h ▸ run

noncomputable def viewInTime [DecidableEq R] [DecidableEq V] (solver : KhachiyanBinarySolver)
    (view : V ↪ R) (body : Routine (Alphabet solver V)) (s : RegisterState R) {t : RegisterState V} {time : ℕ}
    {decider : DecidableEq (Stack solver V)}
    (run : @Routine.Runs _ _ decider body (memory solver (readView view s)) (memory solver t) time) :
    (RoutineTapeEmbedding.routine (registerWiring solver view) body).Runs
      (memory solver s) (memory solver (installed view s.bank t)) time :=
  registerRunFromInTime solver view body s (runWithDecider run) (fun _ => rfl) rfl

/-- The raw column address can be shared directly with the flat field decoder. -/
abbrev ColumnView (d : ℕ) (R : Type) := BernsteinUnrankExecution.Field d ↪ R

abbrev columnRank {d : ℕ} (view : ColumnView d R) : R := view BernsteinUnrankExecution.rank
abbrev columnBase {d : ℕ} (view : ColumnView d R) : R := view BernsteinUnrankExecution.base
abbrev columnDigit {d : ℕ} (view : ColumnView d R) (i : Fin d) : R := view (BernsteinUnrankExecution.digit i)

variable {d n B : ℕ} [DecidableEq R] [Fintype R]

abbrev ColumnLoaded (view : ColumnView d R) (s : RegisterState R) (column : Fin ((n + 1) ^ d)) (B : ℕ) : Prop :=
  BernsteinUnrankExecution.Loaded view s column.val (n + 1) B

abbrev columnRoutine (solver : KhachiyanBinarySolver) (view : ColumnView d R) : Routine (Alphabet solver R) :=
  BernsteinUnrankExecution.routine solver view

abbrev columnResult (view : ColumnView d R) (s : RegisterState R) (B : ℕ) : RegisterState R :=
  BernsteinUnrankExecution.result view s B

def columnInTime (solver : KhachiyanBinarySolver) (view : ColumnView d R) (s : RegisterState R)
    {column : Fin ((n + 1) ^ d)} (h : ColumnLoaded view s column B) :
    (columnRoutine solver view).Runs (memory solver s) (memory solver (columnResult view s B))
      (BernsteinUnrankExecution.budget solver d B) :=
  BernsteinUnrankExecution.inTime solver view h

theorem column_value {view : ColumnView d R} {s : RegisterState R} {column : Fin ((n + 1) ^ d)}
    (h : ColumnLoaded view s column B) (i : Fin d) :
    (columnResult view s B).bank (columnDigit view i) = ((finFunctionFinEquiv.symm column i).val : ℚ) :=
  BernsteinUnrankExecution.result_digit_fin h i

theorem column_fits {view : ColumnView d R} {s : RegisterState R} {column : Fin ((n + 1) ^ d)}
    (h : ColumnLoaded view s column B) : BankFits B (columnResult view s B) :=
  let hw := BernsteinUnrankExecution.result_width h
  ⟨hw.1, hw.2⟩

theorem column_preservesOutside {view : ColumnView d R} {s : RegisterState R} {column : Fin ((n + 1) ^ d)}
    (h : ColumnLoaded view s column B) {r : R} (hr : r ∉ Set.range view) :
    (columnResult view s B).bank r = s.bank r :=
  BernsteinUnrankExecution.result_preservesOutside h r (fun x hx => hr ⟨x, hx.symm⟩)

theorem column_word (solver : KhachiyanBinarySolver) {view : ColumnView d R} {s : RegisterState R}
    {column : Fin ((n + 1) ^ d)} (h : ColumnLoaded view s column B) (i : Fin d) :
    memory solver (columnResult view s B) (slot (columnDigit view i)) =
      encodeRational ((finFunctionFinEquiv.symm column i).val : ℚ) := by
  rw [memory_slot, column_value h]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFields
