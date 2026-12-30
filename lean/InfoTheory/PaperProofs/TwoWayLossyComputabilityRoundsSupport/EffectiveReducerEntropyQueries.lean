import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerMass

/-! # Ordered cut-set queries of the original probability table -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyQueries

/-- A query sums one cell, one column, or one row of the original table. -/
inductive Query (k l : ℕ)
  | joint (z : Fin k × Fin l)
  | col (y : Fin l)
  | row (x : Fin k)
  deriving DecidableEq

variable {k l : ℕ}

def cells : Query k l → List (Fin k × Fin l)
  | .joint z => [z]
  | .col y => List.ofFn fun x => (x, y)
  | .row x => List.ofFn fun y => (x, y)

/-- Enumerate the joint cells in the row-major input order. -/
def joint (k l : ℕ) : List (Query k l) :=
  List.ofFn fun i : Fin (k * l) => .joint (finProdFinEquiv.symm i)

def columns (k l : ℕ) : List (Query k l) :=
  List.ofFn Query.col

def rows (k l : ℕ) : List (Query k l) :=
  List.ofFn Query.row

@[simp] theorem joint_length : (joint k l).length = k * l := List.length_ofFn
@[simp] theorem columns_length : (columns k l).length = l := List.length_ofFn
@[simp] theorem rows_length : (rows k l).length = k := List.length_ofFn

def normalized (p : Fin k × Fin l → ℚ) (state : Query k l) : ℚ :=
  ((cells state).map p).sum / (k * l : ℕ)

theorem normalized_eq (p : Fin k × Fin l → ℚ) (state : Query k l) :
    normalized p state = match state with
      | .joint z => rationalJoint (uniformRationalJoint p) z
      | .col y => rationalCol (uniformRationalJoint p) y
      | .row x => rationalRow (uniformRationalJoint p) x := by
  cases state with
  | joint z => simp [normalized, cells, rationalJoint, uniformRationalJoint, Nat.cast_mul]
  | col y =>
    change normalized p (.col y) = rationalCol (uniformRationalJoint p) y
    rw [ReducerMass.normalizedCols]
    simp [normalized, cells, List.map_ofFn, Function.comp_def, List.sum_ofFn, Nat.cast_mul]
  | row x =>
    change normalized p (.row x) = rationalRow (uniformRationalJoint p) x
    rw [ReducerMass.normalizedRows]
    simp [normalized, cells, List.map_ofFn, Function.comp_def, List.sum_ofFn, Nat.cast_mul]

def contribution (p : Fin k × Fin l → ℚ) (bits : ℕ) (upper : Bool) (state : Query k l) : ℚ :=
  if upper then entropyTermUpper bits (normalized p state) else entropyTermLower bits (normalized p state)

theorem joint_contribution_sum (p : Fin k × Fin l → ℚ) (bits : ℕ) :
    ((joint k l).map (contribution p bits true)).sum =
      finiteEntropyUpper bits (rationalJoint (uniformRationalJoint p)) := by
  simp only [joint, List.map_ofFn, List.sum_ofFn, Function.comp_def, contribution, ite_true,
    normalized_eq, finiteEntropyUpper]
  exact Equiv.sum_comp (finProdFinEquiv : Fin k × Fin l ≃ Fin (k * l)).symm
    (fun z => entropyTermUpper bits (rationalJoint (uniformRationalJoint p) z))

theorem columns_contribution_sum (p : Fin k × Fin l → ℚ) (bits : ℕ) :
    ((columns k l).map (contribution p bits false)).sum =
      finiteEntropyLower bits (rationalCol (uniformRationalJoint p)) := by
  simp [columns, List.map_ofFn, List.sum_ofFn, Function.comp_def, contribution, normalized_eq, finiteEntropyLower]

theorem rows_contribution_sum (p : Fin k × Fin l → ℚ) (bits : ℕ) :
    ((rows k l).map (contribution p bits false)).sum =
      finiteEntropyLower bits (rationalRow (uniformRationalJoint p)) := by
  simp [rows, List.map_ofFn, List.sum_ofFn, Function.comp_def, contribution, normalized_eq, finiteEntropyLower]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyQueries
