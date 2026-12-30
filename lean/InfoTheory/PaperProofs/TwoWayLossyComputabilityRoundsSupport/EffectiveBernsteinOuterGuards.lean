import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldDispatchFrame

/-! # The selected objective or row routine preserves the outer branch guards -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (Register dimension output rowView objectiveView columnView boxView guardedRow)
open BernsteinFields

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l n N J : ℕ}

private abbrev guardSlot (k l : ℕ) (g : Fin 4) : Register k l := .dispatchGuard g

private theorem guardOutsideColumn (e : Register k l ↪ R) (g : Fin 4) :
    e (guardSlot k l g) ∉ Set.range (columnView e) := by
  rintro ⟨f, eq⟩
  change e ((columnView (Function.Embedding.refl (Register k l))) f) = e (guardSlot k l g) at eq
  have bad := e.injective eq
  rcases f with f | (⟨⟩ | (i | i))
  · cases bad
  · cases bad
  · cases i using Fin.cases <;> cases bad
  · cases bad

private theorem guardOutsideBox (e : Register k l ↪ R) (g : Fin 4) :
    e (guardSlot k l g) ∉ Set.range (boxView e) := by
  rintro ⟨f, eq⟩
  change e ((boxView (Function.Embedding.refl (Register k l))) f) = e (guardSlot k l g) at eq
  have bad := e.injective eq
  cases f <;> cases bad

private theorem guardOutsideObjective (e : Register k l ↪ R) (g : Fin 4) :
    e (guardSlot k l g) ∉ Set.range (objectiveView e).tensor := by
  rintro ⟨f, eq⟩
  change e ((objectiveView (Function.Embedding.refl (Register k l))).tensor f) = e (guardSlot k l g) at eq
  have bad := e.injective eq
  rcases f with f | (⟨⟩ | (i | i))
  · cases f <;> cases bad
  · cases bad
  · cases bad
  · cases bad

private theorem guardOutsideSimplex (e : Bank k l ↪ R) (g : Fin 4) :
    core e (guardSlot k l g) ∉ Set.range (BernsteinFieldBank.simplexView (simplex e)) := by
  rintro ⟨f, eq⟩
  change simplex e ((BernsteinFieldBank.simplexView (Function.Embedding.refl _)) f) =
    simplex e (.inl (guardSlot k l g)) at eq
  have bad := (simplex e).injective eq
  rcases f with (f | (⟨⟩ | (i | i))) | (i | ⟨⟩)
  · cases f <;> cases bad
  all_goals cases bad

theorem objective_preserves_outerGuard (e : Bank k l ↪ R) {s : RegisterState R} {B : ℕ}
    {c : Column k l n} (loaded : ObjectiveLoaded (objectiveView (core e)) s c B) (g : Fin 4) :
    (objectiveResult (objectiveView (core e)) s B).bank (core e (guardSlot k l g)) = s.bank (core e (guardSlot k l g)) :=
  objective_preservesOutside loaded (guardOutsideColumn _ _) (guardOutsideObjective _ _)

private theorem coefficientBranch_preserves_outerGuard (e : Bank k l ↪ R) (s : RegisterState R)
    (c : Column k l n) (row : BernsteinLPRow k l n N J) (load : CoefficientInputs e s c row) (g : Fin 4) :
    (coefficientResult e (finFunctionFinEquiv.symm c) s row).bank (core e (guardSlot k l g)) =
      s.bank (core e (guardSlot k l g)) := by
  rcases row with a | ⟨p, ⟨⟩ | (v | v)⟩
  · exact boxCoefficient_preservesOutside _ s (guardOutsideBox _ _)
  · exact BernsteinFieldBank.simplexCoefficient_preservesOutside (simplex e) s _ (guardOutsideSimplex e g)
  · exact BernsteinCurvatureBank.result_preservesCore (curvature e) .left
      (load.curvature .left p v rfl) (guardSlot k l g) (by rintro ⟨⟩)
  · exact BernsteinCurvatureBank.result_preservesCore (curvature e) .right
      (load.curvature .right p v rfl) (guardSlot k l g) (by rintro ⟨⟩)

private theorem rowReady_keepsGuardSlot (e : Bank k l ↪ R) {s : RegisterState R} {r B H K : ℕ}
    (load : BernsteinRowContinuation.Loaded (rowView (core e)) s n N J r B H K) (g : Fin 4) :
    (BernsteinRowField.ready (guardedRow (core e)) s H K).bank (core e (guardSlot k l g)) =
      s.bank (core e (guardSlot k l g)) :=
  (BernsteinRowField.ready_other _ _ _ _ (fun eq => by cases (core e).injective eq)).trans
    (BernsteinRowContinuation.result_preservesOutside load (BernsteinFieldBank.dispatchGuard_outside_row _ _))

theorem constraintCoefficient_preserves_outerGuard (e : Bank k l ↪ R) (s : RegisterState R)
    (i : Row k l n N J) (c : Column k l n) {B H K C : ℕ}
    (load : BernsteinRowContinuation.Loaded (rowView (core e)) s n N J i.val B H K)
    (inputs : ColumnStageInputs e s i c H K C) (g : Fin 4) :
    (constraintCoefficientResult e s i c H K C).bank (core e (guardSlot k l g)) = s.bank (core e (guardSlot k l g)) := by
  let ready := BernsteinRowField.ready (guardedRow (core e)) s H K
  let z := columnResult (columnView (core e)) ready C
  have readyKeep := rowReady_keepsGuardSlot e load g
  cases accepted : paddedBernsteinRow i with
  | none => simpa [constraintCoefficientResult, BernsteinRowField.result, accepted, ready] using readyKeep
  | some row =>
    have col := inputs.column (by simp [accepted])
    have rows := coefficientBranch_preserves_outerGuard e z c row (inputs.coefficients row accepted) g
    have columns := column_preservesOutside col (guardOutsideColumn (core e) g)
    simpa [constraintCoefficientResult, BernsteinRowField.result, BernsteinRowField.selected, accepted, ready, z] using
      rows.trans (columns.trans readyKeep)

private theorem rhsBranch_preserves_outerGuard (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l) (H bits : ℕ)
    (s : RegisterState R) (row : BernsteinLPRow k l n N J) (g : Fin 4) :
    (rhsResult e ix iy H bits s row).bank (core e (guardSlot k l g)) = s.bank (core e (guardSlot k l g)) := by
  have curve : (curvatureRhsResult e s).bank (core e (guardSlot k l g)) = s.bank (core e (guardSlot k l g)) :=
    installed_other (boxView (core e)) _ _ (guardOutsideBox (core e) g)
  rcases row with a | ⟨p, ⟨⟩ | (v | v)⟩
  · exact boxRhs_preservesOutside _ s (guardOutsideBox _ _)
  · exact BernsteinTerminal.gridRhs_core_preserved (majorant e) ix iy s H bits (guardSlot k l g)
      (fun x _ eq => guardOutsideBox (Function.Embedding.refl (Register k l)) g ⟨x, eq.symm⟩)
  · exact curve
  · exact curve

theorem constraintRhs_preserves_outerGuard (e : Bank k l ↪ R) (s : RegisterState R)
    (i : Row k l n N J) (ix : Fin k) (iy : Fin l) {B H K : ℕ} (logWidth bits : ℕ)
    (load : BernsteinRowContinuation.Loaded (rowView (core e)) s n N J i.val B H K) (g : Fin 4) :
    (constraintRhsResult e s i ix iy H K logWidth bits).bank (core e (guardSlot k l g)) = s.bank (core e (guardSlot k l g)) := by
  let z := BernsteinRowField.ready (guardedRow (core e)) s H K
  have readyKeep := rowReady_keepsGuardSlot e load g
  cases accepted : paddedBernsteinRow i with
  | none => simpa [constraintRhsResult, BernsteinRowField.result, accepted, z] using readyKeep
  | some row =>
    have branch := rhsBranch_preserves_outerGuard e ix iy logWidth bits z row g
    simpa [constraintRhsResult, BernsteinRowField.result, BernsteinRowField.selected, accepted, z] using
      branch.trans readyKeep

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
