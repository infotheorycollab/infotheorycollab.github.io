import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerPositiveMinimum
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds

/-! # Timed maximum of the original canonical distortion table words -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerSourceMaximum

open RationalRegisters TimedTransducer
open ReducerPositiveMinimum (Source)

variable {R : Type} [DecidableEq R] [Fintype R]

private def subtract (input best difference : R) : Instruction R :=
  ⟨.sub, input, best, difference⟩

private def compared (input best difference : R) (s : RegisterState R) : RegisterState R :=
  s.next (subtract input best difference)

private def selected (input best difference : R) (s : RegisterState R) : RegisterState R :=
  let mid := compared input best difference s
  if 0 ≤ mid.bank difference then replaceRegister mid input best else mid

private def visit (solver : KhachiyanBinarySolver) {best difference : R}
    (input : Source best difference) : Routine (Alphabet solver R) :=
  (compileInstruction solver (subtract input.val best difference)).followedBy
    (selectRegister solver difference input.val best input.property.1)

omit [Fintype R] in
private theorem compared_other (input best difference f : R) (s : RegisterState R) (h : f ≠ difference) :
    (compared input best difference s).bank f = s.bank f :=
  Instruction.execute_other _ _ h

omit [Fintype R] in
private theorem compared_diff (input best difference : R) (s : RegisterState R) :
    (compared input best difference s).bank difference = s.bank input - s.bank best := by
  change (subtract input best difference).execute s.bank difference = _
  exact Instruction.execute_destination (subtract input best difference) s.bank

omit [Fintype R] in
private theorem selected_best {best difference : R} (input : Source best difference) (hBD : best ≠ difference)
    (s : RegisterState R) : (selected input.val best difference s).bank best = max (s.bank best) (s.bank input.val) := by
  simp only [selected, compared_diff, sub_nonneg]
  have hBest := compared_other input.val best difference best s hBD
  have hInput := compared_other input.val best difference input.val s input.property.2
  by_cases h : s.bank best ≤ s.bank input.val
  · simp [h, replaceRegister, hInput]
  · simp [h, hBest, max_eq_left (le_of_not_ge h)]

omit [Fintype R] in
private theorem selected_other {input best difference f : R} (s : RegisterState R)
    (hB : f ≠ best) (hD : f ≠ difference) : (selected input best difference s).bank f = s.bank f := by
  dsimp only [selected]
  split
  · exact (Function.update_of_ne hB _ _).trans (compared_other input best difference f s hD)
  · exact compared_other input best difference f s hD

private def ScanFits (B : ℕ) (difference : R) (s : RegisterState R) : Prop :=
  (∀ f, f ≠ difference → BernsteinRatHeight (s.bank f) B) ∧
    BernsteinRatHeight (s.bank difference) (2 * B + 1) ∧
    ∀ side, (s.held side).length ≤ 4 * B + 7

private theorem canonicalLength_le {q : ℚ} {B : ℕ} (h : BernsteinRatHeight q B) :
    (encodeRational q).length ≤ 4 * B + 7 := by
  simpa only [encodeRational_length, bernsteinRatBitLength] using h.bitLength_le

omit [Fintype R] in
private theorem selected_fits {best difference : R} (input : Source best difference) (hBD : best ≠ difference)
    (s : RegisterState R) {B : ℕ} (fit : ScanFits B difference s) :
    ScanFits B difference (selected input.val best difference s) := by
  have hB := fit.1 best hBD
  have hI := fit.1 input.val input.property.2
  have hDiff : BernsteinRatHeight ((compared input.val best difference s).bank difference) (2 * B + 1) := by
    simpa only [compared_diff, two_mul] using hI.sub hB
  have hHeld (side : Bool) : ((compared input.val best difference s).held side).length ≤ 4 * B + 7 := by
    cases side
    · exact canonicalLength_le hI
    · exact canonicalLength_le hB
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    by_cases e : f = best
    · subst f
      rw [selected_best input hBD, max_def]
      split <;> assumption
    · rw [selected_other s e hf]
      exact fit.1 f hf
  · dsimp only [selected]
    split
    · simpa only [replaceRegister, Function.update_of_ne hBD.symm] using hDiff
    · exact hDiff
  · intro side
    dsimp only [selected]
    split <;> exact hHeld side

def visitTime (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ :=
  stepBudget solver (2 * B + 1) + (3 * (4 * B + 7) + 6)

private def visitInTime (solver : KhachiyanBinarySolver) {best difference : R}
    (input : Source best difference) (hBD : best ≠ difference) (s : RegisterState R) {B : ℕ}
    (fit : ScanFits B difference s) :
    (visit solver input).Runs (memory solver s) (memory solver (selected input.val best difference s))
      (visitTime solver B) := by
  let i := subtract input.val best difference
  let mid := compared input.val best difference s
  have hI := fit.1 input.val input.property.2
  have hB := fit.1 best hBD
  have hFits : Fits (2 * B + 1) i s :=
    ⟨hI.mono (by omega), hB.mono (by omega), fit.2.1, fun side => (fit.2.2 side).trans (by omega)⟩
  have first := instructionInTime solver i s hFits.1 hFits.2.1
  have last := selectRegisterInTime solver difference input.property.1 mid
  have hLenI := canonicalLength_le hI
  have hLenB := canonicalLength_le hB
  have hCopy : (encodeRational (mid.bank best)).length + 2 * (encodeRational (mid.bank input.val)).length + 6 ≤
      3 * (4 * B + 7) + 6 := by
    change (encodeRational ((compared input.val best difference s).bank best)).length +
      2 * (encodeRational ((compared input.val best difference s).bank input.val)).length + 6 ≤ _
    rw [compared_other _ _ _ _ _ hBD, compared_other _ _ _ _ _ input.property.2]
    omega
  exact Routine.followedByInTime _ _ (enlargeTime first (instructionCost_le solver hFits)) (enlargeTime last hCopy)

/-- This traversal visits each original distortion field exactly once. -/
def routine (solver : KhachiyanBinarySolver) {best difference : R} (inputs : List (Source best difference)) :
    Routine (Alphabet solver R) := Routine.sequence (visit solver) inputs

def result {best difference : R} (inputs : List (Source best difference)) (s : RegisterState R) : RegisterState R :=
  inputs.foldl (fun bank f => selected f.val best difference bank) s

omit [Fintype R] in
theorem result_best {best difference : R} (hBD : best ≠ difference)
    (inputs : List (Source best difference)) (s : RegisterState R) :
    (result inputs s).bank best = (inputs.map (fun f => s.bank f.val)).foldl max (s.bank best) := by
  induction inputs generalizing s with
  | nil => rfl
  | cons f rest ih =>
    change (result rest (selected f.val best difference s)).bank best = _
    rw [ih, selected_best f hBD, List.map_cons, List.foldl_cons]
    congr 1
    exact List.map_congr_left (fun j _ => selected_other s j.property.1 j.property.2)

omit [Fintype R] in
theorem result_other {best difference f : R} (inputs : List (Source best difference)) (s : RegisterState R)
    (hB : f ≠ best) (hD : f ≠ difference) : (result inputs s).bank f = s.bank f := by
  induction inputs generalizing s with
  | nil => rfl
  | cons j rest ih =>
    change (result rest (selected j.val best difference s)).bank f = _
    exact (ih _).trans (selected_other s hB hD)

omit [Fintype R] in
theorem result_distortionMaximum {best difference : R} (hBD : best ≠ difference)
    (inputs : List (Source best difference)) (s : RegisterState R) (I : RationalTwoWayInput)
    (hStart : s.bank best = 0)
    (hTables : inputs.map (fun f => s.bank f.val) = rationalTableEntries I.d₁ ++ rationalTableEntries I.d₂) :
    (result inputs s).bank best = I.Dmax := by
  rw [result_best hBD, hStart, hTables]
  simp only [RationalTwoWayInput.Dmax, List.cons_append, List.max?_cons', Option.getD_some]

/-- At every iteration the selected field is one of the original canonical
distortion words. Only the signed difference needs the doubled height bound. -/
def inTime (solver : KhachiyanBinarySolver) {best difference : R} (hBD : best ≠ difference)
    (inputs : List (Source best difference)) (s : RegisterState R) {B : ℕ} (fit : BankFits B s) :
    (routine solver inputs).Runs (memory solver s) (memory solver (result inputs s))
      (inputs.length * visitTime solver B + 1) × PLift (BankFits (2 * B + 1) (result inputs s)) := by
  have trace (inputs : List (Source best difference)) (s : RegisterState R) (fits : ScanFits B difference s) :
      (routine solver inputs).Runs (memory solver s) (memory solver (result inputs s))
        (inputs.length * visitTime solver B + 1) × PLift (ScanFits B difference (result inputs s)) := by
    induction inputs generalizing s with
    | nil =>
      refine ⟨?_, ⟨fits⟩⟩
      simpa only [routine, Routine.sequence, result, List.foldl_nil, List.length_nil, Nat.zero_mul, Nat.zero_add] using
        Routine.idleInTime (memory solver s)
    | cons f rest ih =>
      have first := visitInTime solver f hBD s fits
      have tail := ih (selected f.val best difference s) (selected_fits f hBD s fits)
      refine ⟨enlargeTime (Routine.followedByInTime _ _ first tail.1) ?_, tail.2⟩
      simp only [List.length_cons, Nat.succ_mul]
      omega
  have h := trace inputs s ⟨fun r _ => fit.values r, (fit.values difference).mono (by omega), fit.held⟩
  refine ⟨h.1, ⟨⟨?_, ?_⟩⟩⟩
  · intro f
    by_cases hf : f = difference
    · subst f
      exact h.2.down.2.1
    · exact (h.2.down.1 f hf).mono (by omega)
  · intro side
    exact (h.2.down.2.2 side).trans (by omega)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerSourceMaximum
