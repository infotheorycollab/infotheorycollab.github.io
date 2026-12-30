import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldFootprint
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinCurvatureBank
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinGridRhsLayout
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinSimplexBank
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowDispatch
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinDecodedBox
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPMatrixCounterStart
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPFieldDispatch

/-! # The fixed register program used for every entry of a Bernstein LP -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (dimension persistent output rowView columnView objectiveView boxView)
open BernsteinFields
open BernsteinRowContinuation (Mode)

variable {R : Type} {k l : ℕ}

abbrev Extra (k l : ℕ) :=
  BernsteinTerminal.MajorantExtra k l ⊕ (BernsteinCurvatureBank.Scratch k l ⊕ Fin (dimension k l))

abbrev Bank (k l : ℕ) := BernsteinFieldBank.Register k l ⊕ Extra k l

def core (e : Bank k l ↪ R) : BernsteinFieldBank.Register k l ↪ R := Function.Embedding.inl.trans e

private def extend {X : Type} (view : X ↪ Extra k l) : BernsteinFieldBank.Register k l ⊕ X ↪ Bank k l :=
  (Function.Embedding.refl (BernsteinFieldBank.Register k l)).sumMap view

def majorant (e : Bank k l ↪ R) : BernsteinTerminal.MajorantBank k l ↪ R :=
  (extend Function.Embedding.inl).trans e

def curvature (e : Bank k l ↪ R) : BernsteinCurvatureBank.Bank k l ↪ R :=
  (extend (Function.Embedding.inl.trans Function.Embedding.inr)).trans e

def simplex (e : Bank k l ↪ R) : BernsteinFieldBank.SimplexBank k l ↪ R :=
  (extend (Function.Embedding.inr.trans Function.Embedding.inr)).trans e

noncomputable def scratch (e : Bank k l ↪ R) : List R :=
  BernsteinFieldBank.scratch (core e) ++ BernsteinTerminal.majorantScratch (majorant e) ++
    BernsteinCurvatureBank.scratch (curvature e) ++ (List.finRange (dimension k l)).map (fun i => e (.inr (.inr (.inr i))))

theorem persistent_not_scratch (e : Bank k l ↪ R) (key : BernsteinFieldBank.Persistent) :
    persistent (core e) key ∉ scratch e := by
  simp only [scratch, List.mem_append, not_or]
  refine ⟨⟨⟨BernsteinFieldBank.persistent_outside_scratch (core e) key, ?_⟩, ?_⟩, ?_⟩
  · exact BernsteinTerminal.core_outside_majorantScratch (majorant e) _
  · exact BernsteinCurvatureBank.core_outside_scratch (curvature e) _
  · rintro h
    obtain ⟨i, _, same⟩ := List.mem_map.mp h
    exact Sum.inr_ne_inl (e.injective same)

noncomputable def visit (e : Bank k l ↪ R) : LPFieldProducer.VisitLayout R where
  ordinal := persistent (core e) .ordinal
  remaining := persistent (core e) .remaining
  one := persistent (core e) .one
  zero := persistent (core e) .zero
  field := output (core e)
  scratch := scratch e
  ordinal_ne_remaining := fun h => by cases e.injective h
  one_ne_remaining := fun h => by cases e.injective h
  one_ne_ordinal := fun h => by cases e.injective h
  zero_ne_remaining := fun h => by cases e.injective h
  zero_ne_ordinal := fun h => by cases e.injective h
  field_ne_remaining := fun h => by cases e.injective h
  field_ne_ordinal := fun h => by cases e.injective h
  ordinal_kept := persistent_not_scratch e .ordinal
  remaining_kept := persistent_not_scratch e .remaining
  one_kept := persistent_not_scratch e .one
  zero_kept := persistent_not_scratch e .zero

noncomputable def counters (e : Bank k l ↪ R) : LPFieldProducer.CounterLayout R where
  visit := visit e
  view := BernsteinFieldBank.counterView (core e)
  ordinal := rfl
  remaining := rfl
  one := rfl
  zero := by
    rintro ⟨r, h⟩
    cases r <;> cases e.injective h

def dispatch (e : Bank k l ↪ R) : LPFieldDispatch.Layout R where
  addressing := BernsteinFieldBank.flatView (core e)
  guard := BernsteinFieldBank.dispatchGuard (core e)
  literal := BernsteinFieldBank.dispatchLiteral (core e)
  noTagAlias := BernsteinFieldBank.dispatchGuard_ne_tag (core e)
  noLiteralAlias := BernsteinFieldBank.dispatchGuard_ne_literal (core e)

variable [DecidableEq R] [Fintype R]

def curvatureRhsRoutine (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) : Routine (Alphabet solver R) :=
  RoutineTapeEmbedding.routine (registerWiring solver (boxView (core e)))
    (routine solver (BernsteinBoxFields.rhsCode .curvature))

def coefficientBody (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) : Mode → Routine (Alphabet solver R)
  | .box => boxCoefficientRoutine solver (boxView (core e))
  | .plain => BernsteinFieldBank.simplexCoefficientRoutine solver (simplex e)
  | .left => BernsteinCurvatureCoordinates.routine solver (BernsteinCurvatureBank.view (curvature e) .left)
      (BernsteinCurvatureBank.injection .left)
  | .right => BernsteinCurvatureCoordinates.routine solver (BernsteinCurvatureBank.view (curvature e) .right)
      (BernsteinCurvatureBank.injection .right)

def rhsBody (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l) :
    Mode → Routine (Alphabet solver R)
  | .box => boxRhsRoutine solver (boxView (core e))
  | .plain => BernsteinTerminal.gridRhsRoutine solver (BernsteinTerminal.gridLayout (majorant e))
      (Nat.zero_lt_of_lt ix.isLt) (Nat.zero_lt_of_lt iy.isLt) ix iy
  | .left => curvatureRhsRoutine solver e
  | .right => curvatureRhsRoutine solver e

def validCoefficientRoutine (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) : Routine (Alphabet solver R) :=
  (columnRoutine solver (columnView (core e))).followedBy
    (BernsteinRowContinuation.dispatch solver (rowView (core e)).guard (coefficientBody solver e))

def constraintCoefficientRoutine (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) :
    Routine (Alphabet solver R) :=
  BernsteinRowField.routine solver (BernsteinFieldBank.guardedRow (core e)) (validCoefficientRoutine solver e)

def constraintRhsRoutine (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l) :
    Routine (Alphabet solver R) :=
  BernsteinRowField.routine solver (BernsteinFieldBank.guardedRow (core e))
    (BernsteinRowContinuation.dispatch solver (rowView (core e)).guard (rhsBody solver e ix iy))

def prepare (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l) :
    Routine (Alphabet solver R) :=
  LPFieldDispatch.routine solver (dispatch e) (objectiveRoutine solver (objectiveView (core e)))
    (constraintCoefficientRoutine solver e) (constraintRhsRoutine solver e ix iy)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
