import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPFlatFieldExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPFieldCounter
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinLPDimensions
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinObjectiveField
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinBoxExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowModeDispatch
import Mathlib.Tactic.DeriveFintype

/-! # The finite core bank for the streamed Bernstein LP fields -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank

open BernsteinFields

abbrev dimension (k l : ℕ) := (k - 1) + (l - 1)
abbrev directionDimension (k l : ℕ) := max (k - 1) (l - 1)

/-- Shared source and counter words retained by field evaluation. -/
inductive Persistent where
  | ordinal | remaining | total | counterStride | columnCount | constraintCount
  | zero | one | two | three | eight | curvatureDenominator
  | degree | grid | directions | columnBase | simplexBase | directionBase
  | simplexPoints | leftDirections | rightDirections | directionsPerPoint | pointRows
  | rewardUpper | tolerance | eta | alpha | slope | penalty₁ | penalty₂
  | validationZero | validationOne | validationTwo
  deriving DecidableEq

instance : Fintype Persistent :=
  ⟨{.ordinal, .remaining, .total, .counterStride, .columnCount, .constraintCount, .zero,
    .one, .two, .three, .eight, .curvatureDenominator, .degree, .grid,
    .directions, .columnBase, .simplexBase, .directionBase, .simplexPoints, .leftDirections, .rightDirections,
    .directionsPerPoint, .pointRows, .rewardUpper, .tolerance, .eta, .alpha, .slope,
    .penalty₁, .penalty₂, .validationZero, .validationOne, .validationTwo}, by intro r; cases r <;> simp⟩

inductive FlatTemp where
  | offset | stride | row | column | tag | columnOffset | reverseOffset
  deriving DecidableEq

instance : Fintype FlatTemp :=
  ⟨{.offset, .stride, .row, .column, .tag, .columnOffset, .reverseOffset}, by intro r; cases r <;> simp⟩

inductive RowTemp where
  | offset | dividend | divisor | quotient | remainder | tag | directionRank | leftOffset | rightOffset
  deriving DecidableEq

instance : Fintype RowTemp :=
  ⟨{.offset, .dividend, .divisor, .quotient, .remainder, .tag, .directionRank,
    .leftOffset, .rightOffset}, by intro r; cases r <;> simp⟩

inductive Workspace where
  | flat | row | simplex | direction | column
  deriving DecidableEq

instance : Fintype Workspace :=
  ⟨{.flat, .row, .simplex, .direction, .column}, by intro r; cases r <;> simp⟩

inductive ValidationTemp where
  | maxDigit | leftTotal | rightTotal | factor | product | leftSlack | rightSlack | verdict
  deriving DecidableEq

instance : Fintype ValidationTemp :=
  ⟨{.maxDigit, .leftTotal, .rightTotal, .factor, .product, .leftSlack, .rightSlack,
    .verdict}, by intro r; cases r <;> simp⟩

inductive BoxTemp where
  | rankDifference | reward | joint | columnEntropy | rowEntropy | loss₁ | loss₂ | productWork
  deriving DecidableEq

instance : Fintype BoxTemp :=
  ⟨{.rankDifference, .reward, .joint, .columnEntropy, .rowEntropy, .loss₁, .loss₂,
    .productWork}, by intro r; cases r <;> simp⟩

abbrev TensorTemp := {r : BernsteinWeight.Register // r ≠ .degree ∧ r ≠ .one}

/-- Fixed alphabets give fixed-size mixed-radix arrays. The two direction branches reuse a single array. -/
inductive Register (k l : ℕ) where
  | persistent (key : Persistent)
  | flat (key : FlatTemp)
  | row (key : RowTemp)
  | workspace (owner : Workspace) (key : DyadicRounding.InputField)
  | validation (key : ValidationTemp)
  | dispatchGuard (mode : Fin 4)
  | rowGuard (mode : Fin 3)
  | simplexResidual (i : Fin (dimension k l))
  | simplexDigit (i : Fin (dimension k l))
  | directionResidual (i : Fin (directionDimension k l))
  | directionDigit (i : Fin (directionDimension k l))
  | columnResidual (i : Fin (dimension k l))
  | columnDigit (i : Fin (dimension k l))
  | uniform (i : Fin (dimension k l))
  | tensor (key : TensorTemp)
  | box (key : BoxTemp)
  | output
  deriving DecidableEq, Fintype

variable {k l : ℕ} {R Extra : Type}

/-- An outer field producer can append finite registers without changing any core alias. -/
def pad (k l : ℕ) (Extra : Type) : Register k l ↪ Register k l ⊕ Extra :=
  ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩

def extra (k l : ℕ) (Extra : Type) : Extra ↪ Register k l ⊕ Extra :=
  ⟨Sum.inr, fun _ _ h => Sum.inr.inj h⟩

abbrev persistent (e : Register k l ↪ R) (key : Persistent) : R := e (.persistent key)
abbrev output (e : Register k l ↪ R) : R := e .output
abbrev uniform (e : Register k l ↪ R) (i : Fin (dimension k l)) : R := e (.uniform i)
abbrev workspace (e : Register k l ↪ R) (owner : Workspace) (key : DyadicRounding.InputField) : R :=
  e (.workspace owner key)

private def counterSlot : LPFieldCounter.Register → Register k l
  | .variables => .persistent .columnCount
  | .constraints => .persistent .constraintCount
  | .one => .persistent .one
  | .stride => .persistent .counterStride
  | .total => .persistent .total
  | .remaining => .persistent .remaining
  | .ordinal => .persistent .ordinal
  | .offset => .flat .offset
  | .reverseOffset => .flat .reverseOffset

def counterView (e : Register k l ↪ R) : LPFieldCounter.Register ↪ R :=
  (⟨counterSlot, by intro a b h; cases a <;> cases b <;> first | rfl | cases h⟩ :
    LPFieldCounter.Register ↪ Register k l).trans e

private def dimensionsSlot : BernsteinLPDimensions.Register → Register k l
  | .degree => .persistent .degree
  | .grid => .persistent .grid
  | .directions => .persistent .directions
  | .one => .persistent .one
  | .two => .persistent .two
  | .columnBase => .persistent .columnBase
  | .simplexBase => .persistent .simplexBase
  | .directionBase => .persistent .directionBase
  | .variables => .persistent .columnCount
  | .simplexPoints => .persistent .simplexPoints
  | .leftDirections => .persistent .leftDirections
  | .rightDirections => .persistent .rightDirections
  | .directionsPerPoint => .persistent .directionsPerPoint
  | .pointRows => .persistent .pointRows
  | .constraints => .persistent .constraintCount

def dimensionsView (e : Register k l ↪ R) : BernsteinLPDimensions.Register ↪ R :=
  (⟨dimensionsSlot, by intro a b h; cases a <;> cases b <;> first | rfl | cases h⟩ :
    BernsteinLPDimensions.Register ↪ Register k l).trans e

private def flatSlot : LPFlatField.Cell → Register k l
  | .ordinal => .persistent .ordinal
  | .columnCount => .persistent .columnCount
  | .zero => .persistent .zero
  | .one => .persistent .one
  | .two => .persistent .two
  | .offset => .flat .offset
  | .stride => .flat .stride
  | .row => .flat .row
  | .column => .flat .column
  | .tag => .flat .tag
  | .columnOffset => .flat .columnOffset

private def flatAddress : LPFlatField.Cell ↪ Register k l :=
  ⟨flatSlot, by intro a b h; cases a <;> cases b <;> first | rfl | cases h⟩

private def flatIndexSlot : BernsteinIndexExecution.IndexField → Register k l
  | .inl f => .workspace .flat f
  | .inr i => .flat (![FlatTemp.offset, .stride, .row, .column] i)

private def flatIndexAddress : BernsteinIndexExecution.IndexField ↪ Register k l where
  toFun := flatIndexSlot
  inj' := by
    rintro (f | i) (g | j) h
    · exact congrArg Sum.inl ((Register.workspace.inj h).2)
    · fin_cases j <;> cases h
    · fin_cases i <;> cases h
    · fin_cases i <;> fin_cases j <;> first | rfl | cases h

def flatView (e : Register k l ↪ R) : LPFlatField.Layout R where
  address := flatAddress.trans e
  index := flatIndexAddress.trans e
  offset_eq := rfl
  stride_eq := rfl
  row_eq := rfl
  column_eq := rfl
  workspace_other := by
    intro f c h
    have hh := e.injective h
    cases c <;> cases hh

private def dispatchGuardSlot : BernsteinRowContinuation.Mode → Register k l
  | .box => .dispatchGuard 0
  | .plain => .dispatchGuard 1
  | .left => .dispatchGuard 2
  | .right => .dispatchGuard 3

def dispatchGuard (e : Register k l ↪ R) : BernsteinRowContinuation.Mode ↪ R :=
  (⟨dispatchGuardSlot, by intro a b h; cases a <;> cases b <;> simp_all [dispatchGuardSlot]⟩ :
    BernsteinRowContinuation.Mode ↪ Register k l).trans e

def dispatchLiteral (e : Register k l ↪ R) : BernsteinRowContinuation.Mode → R
  | .box => persistent e .zero
  | .plain => persistent e .one
  | .left => persistent e .two
  | .right => persistent e .three

theorem dispatchGuard_ne_tag (e : Register k l ↪ R) (m : BernsteinRowContinuation.Mode) :
    dispatchGuard e m ≠ (flatView e).address .tag := by
  intro h
  have hh := e.injective h
  cases m <;> cases hh

theorem dispatchGuard_ne_address (e : Register k l ↪ R) (m : BernsteinRowContinuation.Mode)
    (c : LPFlatField.Cell) : dispatchGuard e m ≠ (flatView e).address c := by
  intro h
  have he := e.injective h
  cases m <;> cases c <;> cases he

@[simp] theorem dispatchGuard_word (e : Register k l ↪ R) (m : BernsteinRowContinuation.Mode) :
    dispatchGuard e m = e (.dispatchGuard ⟨m.number, by cases m <;> decide⟩) := by
  cases m <;> rfl

theorem dispatchGuard_ne_literal (e : Register k l ↪ R) (m j : BernsteinRowContinuation.Mode) :
    dispatchGuard e m ≠ dispatchLiteral e j := by
  intro h
  cases j <;> have hh := e.injective h <;> cases m <;> cases hh

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank
