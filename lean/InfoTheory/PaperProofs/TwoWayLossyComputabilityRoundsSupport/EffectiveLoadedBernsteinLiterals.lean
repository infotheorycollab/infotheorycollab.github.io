import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerCleanup
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerLiteralInstall
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds

/-! # Reset fixed mesh slots and install canonical rational literals -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LoadedBernsteinLiterals

open StateTransition Turing TimedTransducer

variable {R : Type} [DecidableEq R]

private def clearKeys (solver : KhachiyanBinarySolver) (keys : List R) : List (Stack solver R) :=
  keys.map slot ++ [operand false, operand true]

private def clearRoutine (solver : KhachiyanBinarySolver) (keys : List R) : Routine (Alphabet solver R) where
  Label := ReducerCleanup.Label (clearKeys solver keys).length
  State := Bool
  entry := ⟨0, Nat.zero_lt_succ _⟩
  initialState := false
  finalState := false
  code := ReducerCleanup.program (clearKeys solver keys)

def initialized (literals : R → ℚ) (keys : List R) (s : RegisterState R) : RegisterState R :=
  RegisterState.loaded (fun r => if r ∈ keys then literals r else s.bank r)

theorem initialized_at (literals : R → ℚ) {keys : List R} (s : RegisterState R) {r : R}
    (h : r ∈ keys) : (initialized literals keys s).bank r = literals r := by
  simp [initialized, RegisterState.loaded, h]

theorem initialized_other (literals : R → ℚ) {keys : List R} (s : RegisterState R) {r : R}
    (h : r ∉ keys) : (initialized literals keys s).bank r = s.bank r := by
  simp [initialized, RegisterState.loaded, h]

theorem initialized_fits {literals : R → ℚ} {keys : List R} {s : RegisterState R} {B C : ℕ}
    (h : BankFits B s) (hBC : B ≤ C) (hlit : ∀ r ∈ keys, BernsteinRatHeight (literals r) C) :
    BankFits C (initialized literals keys s) := by
  apply BankFits.loaded
  intro r
  by_cases hr : r ∈ keys
  · exact by simpa [initialized, RegisterState.loaded, hr] using hlit r hr
  · exact by simpa [initialized, RegisterState.loaded, hr] using (h.values r).mono hBC

def routine (solver : KhachiyanBinarySolver) (literals : R → ℚ) (keys : List R) : Routine (Alphabet solver R) :=
  (clearRoutine solver keys).followedBy (ReducerLiteralInstall.sequence solver literals keys)

def budget (count B : ℕ) : ℕ := (count + 2) * (4 * B + 8) + 1 + (count + 1)

omit [DecidableEq R] in
private theorem register_mem_clearKeys (solver : KhachiyanBinarySolver) (keys : List R) (r : R) :
    slot r ∈ clearKeys solver keys ↔ r ∈ keys := by
  simp [clearKeys, slot, operand]

omit [DecidableEq R] in
private theorem operand_mem_clearKeys (solver : KhachiyanBinarySolver) (keys : List R) (side : Bool) :
    operand side ∈ clearKeys solver keys := by
  cases side <;> simp [clearKeys]

private theorem finalTapes (solver : KhachiyanBinarySolver) (literals : R → ℚ) (keys : List R)
    (s : RegisterState R) (unique : keys.Nodup) :
    ReducerLiteralInstall.sequenceResult solver literals keys
      (ReducerCleanup.clearTapes (clearKeys solver keys) (memory solver s)) =
      memory solver (initialized literals keys s) := by
  let cleared := ReducerCleanup.clearTapes (clearKeys solver keys) (memory solver s)
  have clearAt (r : R) : cleared (slot r) = if r ∈ keys then [] else encodeRational (s.bank r) := by
    dsimp only [cleared]
    simp only [ReducerCleanup.clearTapes_apply, register_mem_clearKeys, memory_slot]
  funext tape
  rcases tape with tap | (r | u)
  · rw [ReducerLiteralInstall.sequence_other _ _ _ _ (fun _ _ => Sum.inl_ne_inr)]
    rw [ReducerCleanup.clearTapes_apply]
    change ArithmeticStack solver at tap
    rcases tap with (side | (w | ⟨⟩)) | (j | ⟨⟩)
    · have hc : (Sum.inl (Sum.inl (Sum.inl side)) : Stack solver R) ∈ clearKeys solver keys :=
        operand_mem_clearKeys solver keys side
      rw [ite_eq_left hc]
      rfl
    · cases w <;> simp [clearKeys, slot, operand] <;> rfl
    · simp [clearKeys, slot, operand] <;> rfl
    · simp [clearKeys, slot, operand] <;> rfl
    · simp [clearKeys, slot, operand] <;> rfl
  · change ReducerLiteralInstall.sequenceResult solver literals keys cleared (slot r) = _
    by_cases hr : r ∈ keys
    · rw [ReducerLiteralInstall.sequence_at _ _ _ _ unique hr (by rw [clearAt, ite_eq_left hr]),
        memory_slot, initialized_at literals s hr]
    · rw [ReducerLiteralInstall.sequence_other _ _ _ _ (fun r' hr' he =>
        hr ((Sum.inl.inj (Sum.inr.inj he) : r = r').symm ▸ hr')),
        clearAt, ite_eq_right hr, memory_slot, initialized_other literals s hr]
  · cases u
    rw [ReducerLiteralInstall.sequence_other _ _ _ _ (fun _ _ h => Sum.inr_ne_inl (Sum.inr.inj h))]
    simp [ReducerCleanup.clearTapes_apply, clearKeys, slot, operand]
    rfl

/-- Reset only the local work cells and the two arithmetic operand caches, then
load the fixed words. Dynamic inputs and every other register are retained. -/
def inTime (solver : KhachiyanBinarySolver) (literals : R → ℚ) (keys : List R) (s : RegisterState R)
    {B : ℕ} (fit : BankFits B s) (unique : keys.Nodup) :
    (routine solver literals keys).Runs (memory solver s) (memory solver (initialized literals keys s))
      (budget keys.length B) := by
  have hWidth (t : Stack solver R) (ht : t ∈ clearKeys solver keys) :
      (memory solver s t).length ≤ 4 * B + 7 := by
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
      simpa only [memory_slot, encodeRational_length, bernsteinRatBitLength] using (fit.values r).bitLength_le
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact fit.held false
      · exact fit.held true
  let cleared := ReducerCleanup.clearTapes (clearKeys solver keys) (memory solver s)
  have clear : (clearRoutine solver keys).Runs (memory solver s) cleared
      ((clearKeys solver keys).length * ((4 * B + 7) + 1) + 1) :=
    ReducerCleanup.clearInTime (clearKeys solver keys) (memory solver s) (4 * B + 7) hWidth
  have put := ReducerLiteralInstall.sequenceInTime solver literals keys cleared
  rw [finalTapes solver literals keys s unique] at put
  have run := Routine.followedByInTime _ _ clear put
  simpa [routine, clearKeys, budget, Nat.add_assoc] using run

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.LoadedBernsteinLiterals
