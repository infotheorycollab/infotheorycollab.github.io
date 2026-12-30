import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinConstraintEntries

/-! # Retain the active row branch through column decoding and arithmetic -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (dimension output rowView columnView boxView)
open BernsteinFields
open BernsteinRowContinuation (Mode GuardWords typedMode)

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l n N J : ℕ}

private abbrev coreGuard (k l : ℕ) (m : Mode) : BernsteinFieldBank.Register k l :=
  (rowView (Function.Embedding.refl (BernsteinFieldBank.Register k l))).guard m

private theorem columnOut (e : Bank k l ↪ R) (m : Mode) :
    (rowView (core e)).guard m ∉ Set.range (columnView (core e)) := by
  rintro ⟨f, eq⟩
  have hAddress : (rowView (core e)).guard m = core e (coreGuard k l m) := by
    cases m <;> rfl
  rw [hAddress] at eq
  change core e (columnView (Function.Embedding.refl _) f) = core e (coreGuard k l m) at eq
  have h := (core e).injective eq
  rcases f with f | (⟨⟩ | (i | i))
  · cases m <;> cases h
  · cases m <;> cases h
  · cases i using Fin.cases <;> cases m <;> cases h
  · cases m <;> cases h

private theorem boxOut (e : Bank k l ↪ R) (m : Mode) :
    (rowView (core e)).guard m ∉ Set.range (boxView (core e)) := by
  rintro ⟨f, eq⟩
  have hAddress : (rowView (core e)).guard m = core e (coreGuard k l m) := by
    cases m <;> rfl
  rw [hAddress] at eq
  change core e (boxView (Function.Embedding.refl _) f) = core e (coreGuard k l m) at eq
  have h := (core e).injective eq
  cases m <;> cases f <;> cases h

private theorem simplexOut (e : Bank k l ↪ R) (m : Mode) :
    (rowView (core e)).guard m ∉ Set.range (BernsteinFieldBank.simplexView (simplex e)) := by
  rintro ⟨f, eq⟩
  have hAddress : (rowView (core e)).guard m = simplex e (.inl (coreGuard k l m)) := by
    cases m <;> rfl
  rw [hAddress] at eq
  change simplex e (BernsteinFieldBank.simplexView (Function.Embedding.refl _) f) =
    simplex e (.inl (coreGuard k l m)) at eq
  have h := (simplex e).injective eq
  rcases f with (f | (⟨⟩ | (i | i))) | (i | ⟨⟩)
  · cases f <;> cases m <;> cases h
  all_goals cases m <;> cases h

theorem column_retainsRowGuards (e : Bank k l ↪ R) (s : RegisterState R)
    {B : ℕ} {c : Fin ((n + 1) ^ dimension k l)} {active : Mode}
    (h : ColumnLoaded (columnView (core e)) s c B) (guards : GuardWords (rowView (core e)).guard s active) :
    GuardWords (rowView (core e)).guard (columnResult (columnView (core e)) s B) active :=
  fun m => (column_preservesOutside h (columnOut e m)).trans (guards m)

theorem coefficient_retainsRowGuards (e : Bank k l ↪ R) (s : RegisterState R)
    (c : Fin ((n + 1) ^ dimension k l)) (row : BernsteinLPRow k l n N J)
    (h : CoefficientInputs e s c row) (guards : GuardWords (rowView (core e)).guard s (typedMode row)) :
    GuardWords (rowView (core e)).guard (coefficientResult e (finFunctionFinEquiv.symm c) s row) (typedMode row) := by
  intro m
  rcases row with box | ⟨point, ⟨⟩ | (v | v)⟩
  · exact (boxCoefficient_preservesOutside (boxView (core e)) s (boxOut e m)).trans (guards m)
  · exact (BernsteinFieldBank.simplexCoefficient_preservesOutside (simplex e) s _ (simplexOut e m)).trans (guards m)
  · have keep := BernsteinCurvatureBank.result_preservesCore (curvature e) .left (h.curvature .left point v rfl)
        (coreGuard k l m) (by intro eq; cases m <;> cases eq)
    have hAddress : (BernsteinCurvatureBank.core (curvature e)) (coreGuard k l m) = (rowView (core e)).guard m := by
      cases m <;> rfl
    rw [hAddress] at keep
    exact keep.trans (guards m)
  · have keep := BernsteinCurvatureBank.result_preservesCore (curvature e) .right (h.curvature .right point v rfl)
        (coreGuard k l m) (by intro eq; cases m <;> cases eq)
    have hAddress : (BernsteinCurvatureBank.core (curvature e)) (coreGuard k l m) = (rowView (core e)).guard m := by
      cases m <;> rfl
    rw [hAddress] at keep
    exact keep.trans (guards m)

theorem rhs_retainsRowGuards (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l) (H bits : ℕ)
    (s : RegisterState R) (row : BernsteinLPRow k l n N J)
    (guards : GuardWords (rowView (core e)).guard s (typedMode row)) :
    GuardWords (rowView (core e)).guard (rhsResult e ix iy H bits s row) (typedMode row) := by
  intro m
  have curvatureKeeps : (curvatureRhsResult e s).bank ((rowView (core e)).guard m) =
      s.bank ((rowView (core e)).guard m) :=
    installed_other (boxView (core e)) _ _ (boxOut e m)
  rcases row with box | ⟨point, ⟨⟩ | (v | v)⟩
  · exact (boxRhs_preservesOutside (boxView (core e)) s (boxOut e m)).trans (guards m)
  · have keep := BernsteinTerminal.gridRhs_core_other (majorant e) ix iy s H bits (coreGuard k l m)
        (by intro i eq; cases m <;> cases eq)
        (by intro eq; cases m <;> cases eq)
        (by intro eq; cases m <;> cases eq)
        (by intro x _ eq; cases m <;> cases x <;> cases eq)
    have hAddress : majorant e (.inl (coreGuard k l m)) = (rowView (core e)).guard m := by
      cases m <;> rfl
    rw [hAddress] at keep
    exact keep.trans (guards m)
  · exact curvatureKeeps.trans (guards m)
  · exact curvatureKeeps.trans (guards m)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
