import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerThresholdExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalTerminalTolerance

/-! # Normalize one joint or marginal mass without changing a source table -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerMass

open RationalRegisters
open scoped BigOperators

variable {R : Type} [DecidableEq R]

/-- Add the named source slots, preserving all original source data. -/
def sumCode (output : R) (sources : List R) : List (Instruction R) :=
  sources.map fun r => ⟨.add, output, r, output⟩

private theorem sumCode_other (output r : R) (hne : r ≠ output) (sources : List R) (s : RegisterState R) :
    (sequenceResult (sumCode output sources) s).bank r = s.bank r := by
  induction sources generalizing s with
  | nil => rfl
  | cons t rest ih =>
    change (sequenceResult (sumCode output rest) (s.next ⟨.add, output, t, output⟩)).bank r = s.bank r
    rw [ih]
    exact Instruction.execute_other _ _ hne

private theorem sumCode_value (output : R) (sources : List R) (s : RegisterState R)
    (separate : ∀ r ∈ sources, r ≠ output) :
    (sequenceResult (sumCode output sources) s).bank output = s.bank output + (sources.map s.bank).sum := by
  induction sources generalizing s with
  | nil => simp [sumCode, sequenceResult]
  | cons r rest ih =>
    let i : Instruction R := ⟨.add, output, r, output⟩
    let next := s.next i
    change (sequenceResult (sumCode output rest) next).bank output = _
    have hSep : ∀ t ∈ rest, t ≠ output := fun t ht => separate t (List.mem_cons_of_mem r ht)
    have hMap : rest.map next.bank = rest.map s.bank := by
      apply List.map_congr_left
      intro t ht
      exact Instruction.execute_other _ _ (hSep t ht)
    rw [ih next hSep, hMap]
    simp [next, i, RegisterState.next, Instruction.execute, AtanhOperation.eval, add_assoc]

/-- Normalize exactly once after all additions, keeping the source terms and scale intact. -/
def massCode (output scale : R) (sources : List R) : List (Instruction R) :=
  sumCode output sources ++ [⟨.div, output, scale, output⟩]

omit [DecidableEq R] in
@[simp] theorem massCode_length (output scale : R) (sources : List R) :
    (massCode output scale sources).length = sources.length + 1 := by simp [massCode, sumCode]

theorem massCode_value (output scale : R) (sources : List R) (s : RegisterState R)
    (hScale : scale ≠ output) (separate : ∀ r ∈ sources, r ≠ output) (hInit : s.bank output = 0) :
    (sequenceResult (massCode output scale sources) s).bank output = (sources.map s.bank).sum / s.bank scale := by
  let t := sequenceResult (sumCode output sources) s
  simp only [massCode, sequenceResult, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (t.next ⟨.div, output, scale, output⟩).bank output = _
  have hs := sumCode_other output scale hScale sources s
  have hSum := sumCode_value output sources s separate
  simp [RegisterState.next, Instruction.execute, AtanhOperation.eval, t, hs, hSum, hInit]

private theorem wordLength_le {q : ℚ} {B : ℕ} (h : BernsteinRatHeight q B) :
    (encodeRational q).length ≤ 4 * B + 7 := by
  simpa only [encodeRational_length, bernsteinRatBitLength] using h.bitLength_le

private theorem massCode_fits (output scale : R) (sources : List R) (s : RegisterState R)
    {H A B : ℕ} (hAcc : BernsteinRatHeight (s.bank output) A)
    (hSrc : ∀ r ∈ sources, BernsteinRatHeight (s.bank r) H) (hScale : BernsteinRatHeight (s.bank scale) H)
    (hCount : A + sources.length * (H + 1) ≤ B) (hHB : H ≤ B)
    (hHeld : ∀ side, (s.held side).length ≤ 4 * B + 7)
    (hSep : ∀ r ∈ sources, r ≠ output) (hNe : scale ≠ output) :
    Routine.validTrace (fun i s => s.next i) (Fits B) (massCode output scale sources) s := by
  induction sources generalizing s A with
  | nil =>
    have h := hAcc.mono (show A ≤ B by simpa using hCount)
    exact ⟨⟨h, hScale.mono hHB, h, hHeld⟩, trivial⟩
  | cons r rest ih =>
    let i : Instruction R := ⟨.add, output, r, output⟩
    let next := s.next i
    have hA : A ≤ B := by omega
    have hr := hSrc r (List.mem_cons_self ..)
    have hRest : ∀ t ∈ rest, t ≠ output := fun t ht => hSep t (List.mem_cons_of_mem r ht)
    change Fits B i s ∧ Routine.validTrace (fun i s => s.next i) (Fits B) (massCode output scale rest) next
    refine ⟨⟨hAcc.mono hA, hr.mono hHB, hAcc.mono hA, hHeld⟩, ?_⟩
    have hNextAcc : BernsteinRatHeight (next.bank output) (A + H + 1) := by
      simpa [next, i, RegisterState.next, Instruction.execute, AtanhOperation.eval] using hAcc.add hr
    have hNextSrc (t : R) (ht : t ∈ rest) : BernsteinRatHeight (next.bank t) H := by
      have hy := Instruction.execute_other i s.bank (show t ≠ i.destination from hRest t ht)
      change BernsteinRatHeight (i.execute s.bank t) H
      rw [hy]
      exact hSrc t (List.mem_cons_of_mem r ht)
    have hNextScale : BernsteinRatHeight (next.bank scale) H := by
      change BernsteinRatHeight (i.execute s.bank scale) H
      rwa [Instruction.execute_other i s.bank hNe]
    have hNextCount : A + H + 1 + rest.length * (H + 1) ≤ B := by
      simpa only [List.length_cons, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hCount
    have hNextHeld (side : Bool) : (next.held side).length ≤ 4 * B + 7 := by
      cases side
      · exact wordLength_le (hAcc.mono hA)
      · exact wordLength_le (hr.mono hHB)
    exact ih next hNextAcc hNextSrc hNextScale hNextCount hNextHeld hRest

/-- A fixed row, column, or joint query needs one addition per source slot and
one normalization division. The bound includes all intermediate numerator and
denominator widths. -/
def massInTime [Fintype R] (solver : KhachiyanBinarySolver) (output scale : R)
    (sources : List R) (s : RegisterState R) {H : ℕ} (hInit : s.bank output = 0)
    (hSrc : ∀ r ∈ sources, BernsteinRatHeight (s.bank r) H) (hScale : BernsteinRatHeight (s.bank scale) H)
    (hHeld : ∀ side, (s.held side).length ≤ 4 * H + 7)
    (hSep : ∀ r ∈ sources, r ≠ output) (hNe : scale ≠ output) :
    let cap := H + sources.length * (H + 1)
    (routine solver (massCode output scale sources)).Runs (memory solver s)
      (memory solver (sequenceResult (massCode output scale sources) s))
      ((sources.length + 1) * stepBudget solver cap + 1) := by
  let cap := H + sources.length * (H + 1)
  have hAcc : BernsteinRatHeight (s.bank output) H := by
    rw [hInit]
    exact BernsteinRatHeight.zero.mono (Nat.zero_le H)
  have hHB : H ≤ cap := Nat.le_add_right _ _
  have trace := massCode_fits output scale sources s hAcc hSrc hScale (B := cap) le_rfl hHB
    (fun side => (hHeld side).trans (by omega)) hSep hNe
  simpa only [massCode_length] using sequenceInPolynomialTime solver (massCode output scale sources) s trace

/-- A marginal can be formed as the original marginal divided by the alphabet
cardinality. The row and column equalities cover every input alphabet size. -/
theorem normalizedRows {k l : ℕ} (p : Fin k × Fin l → ℚ) (x : Fin k) :
    rationalRow (uniformRationalJoint p) x = (∑ y, p (x, y)) / ((k : ℚ) * (l : ℚ)) := by
  simp only [rationalRow, uniformRationalJoint, Fintype.card_fin, Finset.sum_div]

theorem normalizedCols {k l : ℕ} (p : Fin k × Fin l → ℚ) (y : Fin l) :
    rationalCol (uniformRationalJoint p) y = (∑ x, p (x, y)) / ((k : ℚ) * (l : ℚ)) := by
  simp only [rationalCol, uniformRationalJoint, Fintype.card_fin, Finset.sum_div]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerMass
