import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinMatrixArithmeticFrame

/-! # Frame the physical storage across a complete Bernstein field visit -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (dimension persistent flatView flatWidth rowView rowWidth unrankWidth guardedRow columnView)
open BernsteinFields

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l n N J B : ℕ}

private theorem constraintCoefficient_frame (e : Bank k l ↪ R) (s : RegisterState R)
    (row : Row k l n N J) (col : Column k l n) {C H K W : ℕ}
    (load : BernsteinRowContinuation.Loaded (rowView (core e)) s n N J row.val W H K)
    (inputs : ColumnStageInputs e s row col H K C) {r : R} (outside : r ∉ scratch e) :
    (constraintCoefficientResult e s row col H K C).bank r = s.bank r := by
  let z := BernsteinRowField.ready (guardedRow (core e)) s H K
  have keep := rowReady_preserves_outside_scratch e load outside
  cases accepted : paddedBernsteinRow row with
  | none => simpa [constraintCoefficientResult, BernsteinRowField.result, accepted, z] using keep
  | some data =>
    have column := BernsteinFieldBank.column_preserves_outside_scratch (core e)
      (inputs.column (by simp [accepted])) (fun hit => outside (core_mem_scratch e hit))
    have branch := coefficientBranch_frame e (columnResult (columnView (core e)) z C) col data
      (inputs.coefficients data accepted) outside
    simpa [constraintCoefficientResult, BernsteinRowField.result, BernsteinRowField.selected, accepted, z] using
      branch.trans (column.trans keep)

private theorem constraintRhs_frame (e : Bank k l ↪ R) (s : RegisterState R)
    (row : Row k l n N J) (ix : Fin k) (iy : Fin l) {H K W : ℕ} (height bits : ℕ)
    (load : BernsteinRowContinuation.Loaded (rowView (core e)) s n N J row.val W H K)
    {r : R} (outside : r ∉ scratch e) :
    (constraintRhsResult e s row ix iy H K height bits).bank r = s.bank r := by
  let z := BernsteinRowField.ready (guardedRow (core e)) s H K
  have keep := rowReady_preserves_outside_scratch e load outside
  cases accepted : paddedBernsteinRow row with
  | none => simpa [constraintRhsResult, BernsteinRowField.result, accepted, z] using keep
  | some data =>
    have branch := rhsBranch_frame e ix iy height bits z data outside
    simpa [constraintRhsResult, BernsteinRowField.result, BernsteinRowField.selected, accepted, z] using
      branch.trans keep

private theorem fieldResult_frame (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l) (height bits : ℕ)
    (s : RegisterState R) (w : LPFlatField.Words) (fixed : FixedWords e s n N J B)
    (bound : w.Within ((n + 1) ^ dimension k l) (paddedBernsteinRowCount k l n N J))
    (address : LPFlatField.Outputs (flatView (core e)) s w)
    (fits : BankFits (BernsteinFieldBank.dispatchInputWidth B) s) {r : R} (outside : r ∉ scratch e) :
    (fieldResult (n := n) (N := N) (J := J) e ix iy B height bits w s).bank r = s.bank r := by
  rcases w with ⟨(_ | _ | _ | tag), i, j⟩
  · have load := fixed.objectiveLoaded ⟨j, bound⟩ address.column_eq fits
    exact BernsteinFieldBank.objective_preserves_outside_scratch (core e) load (fun hit => outside (core_mem_scratch e hit))
  · have row := fixed.rowLoaded address.row_eq fits
    have col := columnStageFromFixedWords e s ⟨i, bound.1⟩ ⟨j, bound.2⟩ row fixed address.column_eq
    have keep := constraintCoefficient_frame e s ⟨i, bound.1⟩ ⟨j, bound.2⟩ row col outside
    simpa [fieldResult, bound.1, bound.2] using keep
  · have row := fixed.rowLoaded address.row_eq fits
    have keep := constraintRhs_frame e s ⟨i, bound.1⟩ ix iy height bits row outside
    simpa [fieldResult, bound.1] using keep
  · exact False.elim bound

/-- Neither address decoder nor any of the three field families writes a retained slot. -/
theorem encodeField_preserves (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l) (height bits i : ℕ)
    (s : RegisterState R) (fixed : FixedWords e s n N J B)
    (fits : BankFits B s) (ordinal : s.bank (persistent (core e) .ordinal) = (i : ℚ))
    (valid : i < (n + 1) ^ dimension k l + paddedBernsteinRowCount k l n N J * ((n + 1) ^ dimension k l + 1))
    {r : R} (outside : r ∉ scratch e) :
    (encodeField (n := n) (N := N) (J := J) e ix iy B height bits i s).bank r = s.bank r := by
  let a := dispatch e
  let w := LPFlatField.words ((n + 1) ^ dimension k l) i
  let flat := LPFlatField.result (flatView (core e)) s (flatWidth B)
  let ready := encoderReady e s B
  have load := fixed.flatLoaded ordinal fits
  have decoded : LPFlatField.Outputs (flatView (core e)) flat w := LPFlatField.result_outputs load
  have same (c : LPFlatField.Cell) :
      ready.bank ((flatView (core e)).address c) = flat.bank ((flatView (core e)).address c) :=
    LPFieldDispatch.guard_other a flat _ (fun m => (BernsteinFieldBank.dispatchGuard_ne_address (core e) m c).symm)
  have address : LPFlatField.Outputs (flatView (core e)) ready w :=
    ⟨(same .tag).trans decoded.tag_eq, (same .row).trans decoded.row_eq, (same .column).trans decoded.column_eq⟩
  have readyFits : BankFits (BernsteinFieldBank.dispatchInputWidth B) ready :=
    (fixedList_bounds (LPFieldDispatch.guardCode a) flat (LPFlatField.result_fits load)).2
  have readyFixed := fixed.preserve (fun r h => encoderReady_preserves_protected e load r h.1)
  have bound := LPFlatField.words_within valid
  exact (fieldResult_frame e ix iy height bits ready w readyFixed bound address readyFits outside).trans
    (encoderReady_preserves_outside_scratch e load outside)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
