import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPEncoding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalLP
import Mathlib.Algebra.BigOperators.Fin

/-!
# Effective serialization of the Bernstein program

A mixed-radix enumeration orders the tensor columns and all candidate integer numerator
rows. Numerators outside the simplex or cube boundary give an inert `0 ≤ 0` row.
-/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open scoped BigOperators

private abbrev RawDirectionRows (k l J : ℕ) :=
  Unit ⊕ ((Fin (k - 1) → Fin (2 * J + 1)) ⊕ (Fin (l - 1) → Fin (2 * J + 1)))

private abbrev RawBernsteinRows (k l n N J : ℕ) :=
  (Bool × BernsteinLPColumn ((k - 1) + (l - 1)) n) ⊕
    (BernsteinLPColumn ((k - 1) + (l - 1)) N × RawDirectionRows k l J)

/-- Row count of the explicit padded rational matrix. -/
def paddedBernsteinRowCount (k l n N J : ℕ) : ℕ :=
  let d := (k - 1) + (l - 1)
  2 * (n + 1) ^ d + (N + 1) ^ d * (1 + ((2 * J + 1) ^ (k - 1) + (2 * J + 1) ^ (l - 1)))

private def rawBernsteinRowEquiv (k l n N J : ℕ) :
    RawBernsteinRows k l n N J ≃ Fin (paddedBernsteinRowCount k l n N J) :=
  let d := (k - 1) + (l - 1)
  let direction : RawDirectionRows k l J ≃
      Fin (1 + ((2 * J + 1) ^ (k - 1) + (2 * J + 1) ^ (l - 1))) :=
    (Equiv.sumCongr finOneEquiv.symm
      ((Equiv.sumCongr finFunctionFinEquiv finFunctionFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv
  let state : (BernsteinLPColumn d N × RawDirectionRows k l J) ≃
      Fin ((N + 1) ^ d * (1 + ((2 * J + 1) ^ (k - 1) + (2 * J + 1) ^ (l - 1)))) :=
    (Equiv.prodCongr finFunctionFinEquiv direction).trans finProdFinEquiv
  let box : (Bool × BernsteinLPColumn d n) ≃ Fin (2 * (n + 1) ^ d) :=
    (Equiv.prodCongr finTwoEquiv.symm finFunctionFinEquiv).trans finProdFinEquiv
  (Equiv.sumCongr box state).trans finSumFinEquiv

private def eraseBernsteinRow {k l n N J : ℕ} :
    BernsteinLPRow k l n N J → RawBernsteinRows k l n N J
  | Sum.inl p => Sum.inl p
  | Sum.inr (m, Sum.inl ()) => Sum.inr (m.val, Sum.inl ())
  | Sum.inr (m, Sum.inr (Sum.inl a)) => Sum.inr (m.val, Sum.inr (Sum.inl a.val))
  | Sum.inr (m, Sum.inr (Sum.inr b)) => Sum.inr (m.val, Sum.inr (Sum.inr b.val))

private def checkBernsteinRow {k l n N J : ℕ} :
    RawBernsteinRows k l n N J → Option (BernsteinLPRow k l n N J)
  | Sum.inl p => some (Sum.inl p)
  | Sum.inr (m, row) =>
    if hm : (∑ i : Fin (k - 1), (m (Fin.castAdd (l - 1) i)).val) ≤ N ∧
        (∑ j : Fin (l - 1), (m (Fin.natAdd (k - 1) j)).val) ≤ N then
      match row with
      | Sum.inl () => some (Sum.inr (⟨m, hm⟩, Sum.inl ()))
      | Sum.inr (Sum.inl a) => if ha : ∃ i, (a i).val = 0 ∨ (a i).val = 2 * J
        then some (Sum.inr (⟨m, hm⟩, Sum.inr (Sum.inl ⟨a, ha⟩))) else none
      | Sum.inr (Sum.inr b) => if hb : ∃ i, (b i).val = 0 ∨ (b i).val = 2 * J
        then some (Sum.inr (⟨m, hm⟩, Sum.inr (Sum.inr ⟨b, hb⟩))) else none
    else none

private theorem check_eraseBernsteinRow {k l n N J : ℕ} (r : BernsteinLPRow k l n N J) :
    checkBernsteinRow (eraseBernsteinRow r) = some r := by
  rcases r with p | ⟨m, u | a | b⟩
  · rfl
  · cases u
    simp [eraseBernsteinRow, checkBernsteinRow, m.prop]
  · simp only [eraseBernsteinRow, checkBernsteinRow, dif_pos m.prop, dif_pos a.prop]
  · simp only [eraseBernsteinRow, checkBernsteinRow, dif_pos m.prop, dif_pos b.prop]

/-- Decode one padded row, returning no constraint for an off-grid numerator. -/
def paddedBernsteinRow {k l n N J : ℕ} (i : Fin (paddedBernsteinRowCount k l n N J)) :
    Option (BernsteinLPRow k l n N J) :=
  checkBernsteinRow ((rawBernsteinRowEquiv k l n N J).symm i)

/-- The digit lists whose admissibility controls whether a padded row is active. -/
inductive PaddedBernsteinRowDigits where
  | box
  | state (left right : List ℕ) (direction : Option (List ℕ))

/-- The validity checks applied before reading the row coefficients. -/
def PaddedBernsteinRowDigits.Valid (N J : ℕ) : PaddedBernsteinRowDigits → Prop
  | .box => True
  | .state left right direction => left.sum ≤ N ∧ right.sum ≤ N ∧
      match direction with
      | none => True
      | some digits => ∃ d ∈ digits, d = 0 ∨ d = 2 * J

private def rawBernsteinRowDigits {k l n N J : ℕ} : RawBernsteinRows k l n N J → PaddedBernsteinRowDigits
  | .inl _ => .box
  | .inr (m, d) =>
    let left := List.ofFn fun i : Fin (k - 1) => (m (Fin.castAdd (l - 1) i)).val
    let right := List.ofFn fun i : Fin (l - 1) => (m (Fin.natAdd (k - 1) i)).val
    let direction := match d with
      | .inl () => none
      | .inr (.inl a) => some (List.ofFn fun i => (a i).val)
      | .inr (.inr b) => some (List.ofFn fun i => (b i).val)
    .state left right direction

/-- Recover the raw digit lists even for a padded ordinal whose active row does not exist. -/
def paddedBernsteinRowDigitsAt {k l n N J : ℕ} (i : Fin (paddedBernsteinRowCount k l n N J)) :
    PaddedBernsteinRowDigits :=
  rawBernsteinRowDigits ((rawBernsteinRowEquiv k l n N J).symm i)

private theorem endpoint_ofFn {d : ℕ} (J : ℕ) (v : Fin d → ℕ) :
    (∃ a ∈ List.ofFn v, a = 0 ∨ a = 2 * J) ↔ ∃ i, v i = 0 ∨ v i = 2 * J := by
  simp only [List.mem_ofFn]
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, h⟩
    exact ⟨i, h⟩
  · rintro ⟨i, h⟩
    exact ⟨v i, ⟨i, rfl⟩, h⟩

/-- A serialized row is active precisely when its raw digit lists pass validation. -/
theorem paddedBernsteinRow_isSome_iff_valid {k l n N J : ℕ}
    (i : Fin (paddedBernsteinRowCount k l n N J)) :
    (paddedBernsteinRow i).isSome ↔ (paddedBernsteinRowDigitsAt i).Valid N J := by
  unfold paddedBernsteinRow paddedBernsteinRowDigitsAt
  rcases (rawBernsteinRowEquiv k l n N J).symm i with p | ⟨m, d⟩
  · simp [checkBernsteinRow, rawBernsteinRowDigits, PaddedBernsteinRowDigits.Valid]
  · by_cases hm : (∑ i : Fin (k - 1), (m (Fin.castAdd (l - 1) i)).val) ≤ N ∧
        (∑ j : Fin (l - 1), (m (Fin.natAdd (k - 1) j)).val) ≤ N
    · rcases d with ⟨⟩ | (a | b) <;>
        simp [checkBernsteinRow, rawBernsteinRowDigits, PaddedBernsteinRowDigits.Valid,
          List.sum_ofFn, hm, hm.1, hm.2, endpoint_ofFn]
      all_goals split <;> simp_all
    · have hNo : ¬ (∑ i : Fin (k - 1), (m (Fin.castAdd (l - 1) i)).val) ≤ N ∨
          ¬ (∑ j : Fin (l - 1), (m (Fin.natAdd (k - 1) j)).val) ≤ N := not_and_or.mp hm
      rcases d with ⟨⟩ | (a | b) <;> rcases hNo with hh | hh <;>
        simp [checkBernsteinRow, rawBernsteinRowDigits, PaddedBernsteinRowDigits.Valid, List.sum_ofFn, hm, hh]

/-- Direction rank before checking the padded direction's grid boundary. -/
inductive PaddedBernsteinDirectionRank where
  | plain
  | left (rank : ℕ)
  | right (rank : ℕ)
  deriving DecidableEq

/-- A padded row is identified by its raw mixed-radix ranks. -/
inductive PaddedBernsteinRanks where
  | box (sign : Bool) (column : ℕ)
  | state (simplex : ℕ) (direction : PaddedBernsteinDirectionRank)
  deriving DecidableEq

private def ranksOfDirection {k l J : ℕ} :
    RawDirectionRows k l J → PaddedBernsteinDirectionRank
  | .inl () => .plain
  | .inr (.inl a) => .left (finFunctionFinEquiv a).val
  | .inr (.inr b) => .right (finFunctionFinEquiv b).val

private def ranksOfRawRow {k l n N J : ℕ} :
    RawBernsteinRows k l n N J → PaddedBernsteinRanks
  | .inl (sign, column) => .box sign (finFunctionFinEquiv column).val
  | .inr (m, direction) => .state (finFunctionFinEquiv m).val (ranksOfDirection direction)

/-- The ranks of the actual padded serializer, including rows later checked as inert. -/
def paddedBernsteinRanksAt {k l n N J : ℕ} (i : Fin (paddedBernsteinRowCount k l n N J)) :
    PaddedBernsteinRanks :=
  ranksOfRawRow ((rawBernsteinRowEquiv k l n N J).symm i)

/-- Decode the direction portion of a raw state-row ordinal. -/
def decodePaddedBernsteinDirection (leftCount r : ℕ) : PaddedBernsteinDirectionRank :=
  if r = 0 then .plain else if r ≤ leftCount then .left (r - 1) else .right (r - (1 + leftCount))

/-- The serialized row order uses one quotient/remainder operation per row. -/
def decodePaddedBernsteinRanks (columns leftCount rightCount ordinal : ℕ) : PaddedBernsteinRanks :=
  if ordinal < 2 * columns then .box (decide (ordinal / columns = 1)) (ordinal % columns)
  else
    let directions := 1 + (leftCount + rightCount)
    let state := ordinal - 2 * columns
    .state (state / directions) (decodePaddedBernsteinDirection leftCount (state % directions))

private def directionOrdinal {k l J : ℕ} : RawDirectionRows k l J → ℕ
  | .inl () => 0
  | .inr (.inl a) => 1 + (finFunctionFinEquiv a).val
  | .inr (.inr b) => 1 + ((2 * J + 1) ^ (k - 1) + (finFunctionFinEquiv b).val)

private theorem directionOrdinal_lt {k l J : ℕ} (r : RawDirectionRows k l J) :
    directionOrdinal r < 1 + ((2 * J + 1) ^ (k - 1) + (2 * J + 1) ^ (l - 1)) := by
  rcases r with ⟨⟩ | (a | b)
  · simp [directionOrdinal]
  · have h := (finFunctionFinEquiv a).isLt
    simp only [directionOrdinal]
    omega
  · have h := (finFunctionFinEquiv b).isLt
    simp only [directionOrdinal]
    omega

private theorem directionOrdinal_decodes {k l J : ℕ} (r : RawDirectionRows k l J) :
    decodePaddedBernsteinDirection ((2 * J + 1) ^ (k - 1)) (directionOrdinal r) =
      ranksOfDirection r := by
  rcases r with ⟨⟩ | (a | b)
  · simp [decodePaddedBernsteinDirection, directionOrdinal, ranksOfDirection]
  · have h := (finFunctionFinEquiv a).isLt
    have hLeft : 1 + (finFunctionFinEquiv a).val ≤ (2 * J + 1) ^ (k - 1) := by omega
    have hNonzero : 1 + (finFunctionFinEquiv a).val ≠ 0 := by omega
    simp only [decodePaddedBernsteinDirection, directionOrdinal, ranksOfDirection,
      ite_eq_right hNonzero, ite_eq_left hLeft, Nat.add_sub_cancel_left]
  · let leftCount := (2 * J + 1) ^ (k - 1)
    let rank := (finFunctionFinEquiv b).val
    change decodePaddedBernsteinDirection leftCount (1 + (leftCount + rank)) = .right rank
    have hRight : ¬ 1 + (leftCount + rank) ≤ leftCount := by omega
    have hNonzero : 1 + (leftCount + rank) ≠ 0 := by omega
    simp only [decodePaddedBernsteinDirection, ite_eq_right hNonzero, ite_eq_right hRight]
    exact congrArg PaddedBernsteinDirectionRank.right (by omega)

private theorem rawBoxOrdinal {k l n N J : ℕ} (sign : Bool)
    (column : BernsteinLPColumn ((k - 1) + (l - 1)) n) :
    (rawBernsteinRowEquiv k l n N J (.inl (sign, column))).val =
      (finFunctionFinEquiv column).val +
        (n + 1) ^ ((k - 1) + (l - 1)) * (if sign then 1 else 0) := by
  cases sign <;> rfl

private theorem rawStateOrdinal {k l n N J : ℕ}
    (m : BernsteinLPColumn ((k - 1) + (l - 1)) N) (r : RawDirectionRows k l J) :
    (rawBernsteinRowEquiv k l n N J (.inr (m, r))).val =
      2 * (n + 1) ^ ((k - 1) + (l - 1)) +
        (directionOrdinal r +
          (1 + ((2 * J + 1) ^ (k - 1) + (2 * J + 1) ^ (l - 1))) * (finFunctionFinEquiv m).val) := by
  rcases r with ⟨⟩ | (a | b) <;> rfl

/-- The quotient/remainder decoder has exactly the serializer's row order,
independently of the subsequent simplex and direction validity tests. -/
theorem decodePaddedBernsteinRanks_eq {k l n N J : ℕ} (i : Fin (paddedBernsteinRowCount k l n N J)) :
    decodePaddedBernsteinRanks ((n + 1) ^ ((k - 1) + (l - 1))) ((2 * J + 1) ^ (k - 1))
      ((2 * J + 1) ^ (l - 1)) i.val = paddedBernsteinRanksAt i := by
  obtain ⟨raw, rfl⟩ := (rawBernsteinRowEquiv k l n N J).surjective i
  rw [paddedBernsteinRanksAt, Equiv.symm_apply_apply]
  let V := (n + 1) ^ ((k - 1) + (l - 1))
  let X := (2 * J + 1) ^ (k - 1)
  let Y := (2 * J + 1) ^ (l - 1)
  rcases raw with ⟨sign, column⟩ | ⟨m, r⟩
  · rw [rawBoxOrdinal]
    let c := (finFunctionFinEquiv column).val
    let s : ℕ := if sign then 1 else 0
    have hc : c < V := (finFunctionFinEquiv column).isLt
    have hV : 0 < V := by positivity
    have hi : c + V * s < 2 * V := by
      cases sign <;> simp [s] <;> omega
    have hd : (c + V * s) / V = s := by
      rw [Nat.add_mul_div_left _ _ hV, Nat.div_eq_of_lt hc, Nat.zero_add]
    have hm : (c + V * s) % V = c := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    change decodePaddedBernsteinRanks V X Y (c + V * s) = .box sign c
    simp only [decodePaddedBernsteinRanks, ite_eq_left hi, hd, hm]
    cases sign <;> rfl
  · rw [rawStateOrdinal]
    let D := 1 + (X + Y)
    let a := directionOrdinal r
    let b := (finFunctionFinEquiv m).val
    have hD : 0 < D := by unfold D; omega
    have ha : a < D := directionOrdinal_lt r
    have hi : ¬ 2 * V + (a + D * b) < 2 * V := by omega
    have hd : (a + D * b) / D = b := by
      rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt ha, Nat.zero_add]
    have hm : (a + D * b) % D = a := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    change decodePaddedBernsteinRanks V X Y (2 * V + (a + D * b)) = .state b (ranksOfDirection r)
    simp only [decodePaddedBernsteinRanks, ite_eq_right hi, Nat.add_sub_cancel_left]
    change PaddedBernsteinRanks.state ((a + D * b) / D) (decodePaddedBernsteinDirection X ((a + D * b) % D)) = _
    rw [hd, hm, directionOrdinal_decodes]

/-- The finite digit tuple identified by a raw mixed-radix rank. -/
def paddedCoordinateDigitsAt (mesh dimension rank : ℕ) : Fin dimension → Fin (mesh + 1) :=
  finFunctionFinEquiv.symm (Fin.ofNat ((mesh + 1) ^ dimension) rank)

theorem paddedCoordinateDigitsAt_fin {mesh dimension : ℕ} (rank : Fin ((mesh + 1) ^ dimension)) :
    paddedCoordinateDigitsAt mesh dimension rank.val = finFunctionFinEquiv.symm rank := by
  unfold paddedCoordinateDigitsAt
  exact congrArg finFunctionFinEquiv.symm (Fin.ext (Nat.mod_eq_of_lt rank.isLt))

/-- The same validation digits, obtained from the four-way row-rank decoder. -/
def PaddedBernsteinRanks.toDigits (k l N J : ℕ) : PaddedBernsteinRanks → PaddedBernsteinRowDigits
  | .box _ _ => .box
  | .state i d =>
    let m := paddedCoordinateDigitsAt N ((k - 1) + (l - 1)) i
    let direction : RawDirectionRows k l J := match d with
      | .plain => .inl ()
      | .left a => .inr (.inl (paddedCoordinateDigitsAt (2 * J) (k - 1) a))
      | .right b => .inr (.inr (paddedCoordinateDigitsAt (2 * J) (l - 1) b))
    rawBernsteinRowDigits (n := 0) (.inr (m, direction))

/-- The row-rank and validity interfaces describe precisely the same padded ordinal. -/
theorem paddedBernsteinRowDigitsAt_eq_ranks {k l n N J : ℕ}
    (i : Fin (paddedBernsteinRowCount k l n N J)) :
    paddedBernsteinRowDigitsAt i = (paddedBernsteinRanksAt i).toDigits k l N J := by
  unfold paddedBernsteinRowDigitsAt paddedBernsteinRanksAt
  rcases (rawBernsteinRowEquiv k l n N J).symm i with p | ⟨m, d⟩
  · rfl
  · rcases d with ⟨⟩ | (a | b) <;>
      simp only [ranksOfRawRow, ranksOfDirection, PaddedBernsteinRanks.toDigits, rawBernsteinRowDigits,
        paddedCoordinateDigitsAt_fin, Equiv.symm_apply_apply]

/-- The raw box rank selects this exact signed unit row of the padded serializer. -/
theorem paddedBernsteinRow_of_box_rank {k l n N J : ℕ}
    (i : Fin (paddedBernsteinRowCount k l n N J)) (side : Bool)
    (column : Fin ((n + 1) ^ ((k - 1) + (l - 1))))
    (h : paddedBernsteinRanksAt i = .box side column.val) :
    paddedBernsteinRow i = some (.inl (side, finFunctionFinEquiv.symm column)) := by
  unfold paddedBernsteinRanksAt at h
  unfold paddedBernsteinRow
  generalize (rawBernsteinRowEquiv k l n N J).symm i = raw at h ⊢
  rcases raw with ⟨returnedSide, digits⟩ | ⟨m, dir⟩
  · change PaddedBernsteinRanks.box returnedSide (finFunctionFinEquiv digits).val = .box side column.val at h
    injection h with hSide hRank
    subst returnedSide
    have hf : finFunctionFinEquiv digits = column := Fin.ext hRank
    change (some (.inl (side, digits)) : Option (BernsteinLPRow k l n N J)) =
      some (.inl (side, finFunctionFinEquiv.symm column))
    rw [← hf, Equiv.symm_apply_apply]
  · simp [ranksOfRawRow] at h

private theorem eraseBernsteinRow_of_checked {k l n N J : ℕ}
    (raw : RawBernsteinRows k l n N J) (row : BernsteinLPRow k l n N J)
    (h : checkBernsteinRow raw = some row) : eraseBernsteinRow row = raw := by
  rcases raw with box | ⟨m, d⟩
  · have hbox : Sum.inl box = row := Option.some.inj h
    subst row
    rfl
  · simp only [checkBernsteinRow] at h
    split at h
    · rename_i hm
      rcases d with ⟨⟩ | (a | b)
      · obtain rfl := Option.some.inj h
        rfl
      · change (if ha : ∃ i, (a i).val = 0 ∨ (a i).val = 2 * J
            then some (.inr (⟨m, hm⟩, .inr (.inl ⟨a, ha⟩))) else none) = some row at h
        split at h
        · obtain rfl := Option.some.inj h
          rfl
        · simp at h
      · change (if hb : ∃ i, (b i).val = 0 ∨ (b i).val = 2 * J
            then some (.inr (⟨m, hm⟩, .inr (.inr ⟨b, hb⟩))) else none) = some row at h
        split at h
        · obtain rfl := Option.some.inj h
          rfl
        · simp at h
    · simp at h

/-- An accepted row uses exactly the digits and ranks read from its raw
serializer position. The admissibility proof changes no coordinate. -/
def BernsteinLPRow.serializationRanks {k l n N J : ℕ} (row : BernsteinLPRow k l n N J) : PaddedBernsteinRanks :=
  ranksOfRawRow (eraseBernsteinRow row)

def BernsteinLPRow.serializationDigits {k l n N J : ℕ} (row : BernsteinLPRow k l n N J) : PaddedBernsteinRowDigits :=
  rawBernsteinRowDigits (eraseBernsteinRow row)

theorem paddedBernsteinRow_acceptedRanks {k l n N J : ℕ} (i : Fin (paddedBernsteinRowCount k l n N J))
    {row : BernsteinLPRow k l n N J} (h : paddedBernsteinRow i = some row) :
    paddedBernsteinRanksAt i = row.serializationRanks := by
  unfold paddedBernsteinRanksAt BernsteinLPRow.serializationRanks
  rw [eraseBernsteinRow_of_checked _ _ h]

theorem paddedBernsteinRow_acceptedDigits {k l n N J : ℕ} (i : Fin (paddedBernsteinRowCount k l n N J))
    {row : BernsteinLPRow k l n N J} (h : paddedBernsteinRow i = some row) :
    paddedBernsteinRowDigitsAt i = row.serializationDigits := by
  unfold paddedBernsteinRowDigitsAt BernsteinLPRow.serializationDigits
  rw [eraseBernsteinRow_of_checked _ _ h]

/-- Serialize without choosing an arbitrary finite enumeration. -/
abbrev RationalBernsteinLP.toEncoded {k l n N J : ℕ} (P : RationalBernsteinLP k l n N J) : EncodedRationalLP where
  numVariables := (n + 1) ^ ((k - 1) + (l - 1))
  numConstraints := paddedBernsteinRowCount k l n N J
  coef r c := match paddedBernsteinRow r with
    | some row => P.coef row (finFunctionFinEquiv.symm c)
    | none => 0
  rhs r := match paddedBernsteinRow r with
    | some row => P.rhs row
    | none => 0
  objective c := P.objective (finFunctionFinEquiv.symm c)

private theorem sum_equiv_mul {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (f : α → ℝ) (c : β → ℝ) :
    (∑ i, f (e.symm i) * c i) = ∑ j, f j * c (e j) := by
  calc (∑ i, f (e.symm i) * c i) = ∑ j, f (e.symm (e j)) * c (e j) :=
      (e.sum_comp (fun i => f (e.symm i) * c i)).symm
    _ = ∑ j, f j * c (e j) := by simp only [Equiv.symm_apply_apply]

theorem RationalBernsteinLP.toEncoded_feasible_iff {k l n N J : ℕ} (P : RationalBernsteinLP k l n N J)
    (c : Fin (P.toEncoded.numVariables) → ℝ) :
    P.toEncoded.feasible c ↔ P.Feasible (fun j => c (finFunctionFinEquiv j)) := by
  constructor
  · intro h r
    have hr := h ((rawBernsteinRowEquiv k l n N J) (eraseBernsteinRow r))
    simp only [toEncoded, paddedBernsteinRow, Equiv.symm_apply_apply, check_eraseBernsteinRow,
      EncodedRationalLP.affineValue] at hr
    rw [sum_equiv_mul finFunctionFinEquiv (fun j => (P.coef r j : ℝ)) c] at hr
    exact hr
  · intro h i
    unfold EncodedRationalLP.affineValue
    cases he : paddedBernsteinRow i with
    | none => simp [toEncoded, he]
    | some r =>
      simp only [toEncoded, he]
      rw [sum_equiv_mul finFunctionFinEquiv (fun j => (P.coef r j : ℝ)) c]
      exact h r

theorem RationalBernsteinLP.toEncoded_objective {k l n N J : ℕ} (P : RationalBernsteinLP k l n N J)
    (c : Fin (P.toEncoded.numVariables) → ℝ) :
    EncodedRationalLP.affineValue P.toEncoded.objective c =
      ∑ j, (P.objective j : ℝ) * c (finFunctionFinEquiv j) :=
  sum_equiv_mul finFunctionFinEquiv (fun j => (P.objective j : ℝ)) c

theorem RationalBernsteinLP.encodedObjectiveSet_eq {k l n N J : ℕ}
    (P : RationalBernsteinLP k l n N J) :
    {v : ℝ | ∃ c, P.toEncoded.feasible c ∧ v = EncodedRationalLP.affineValue P.toEncoded.objective c} =
      {v : ℝ | ∃ c, P.Feasible c ∧ v = ∑ j, (P.objective j : ℝ) * c j} := by
  ext v
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun j => c (finFunctionFinEquiv j), (P.toEncoded_feasible_iff c).mp hc, P.toEncoded_objective c⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i => c (finFunctionFinEquiv.symm i), ?_, ?_⟩
    · rw [P.toEncoded_feasible_iff]
      simpa only [Equiv.symm_apply_apply] using hc
    · rw [P.toEncoded_objective]
      simp only [Equiv.symm_apply_apply]

theorem RationalBernsteinLP.solve_value {k l n N J : ℕ} (solver : KhachiyanBinarySolver)
    (P : RationalBernsteinLP k l n N J) (hF : ∃ c, P.Feasible c)
    (hB : BddBelow {v : ℝ | ∃ c, P.Feasible c ∧ v = ∑ j, (P.objective j : ℝ) * c j}) :
    (solver.solve P.toEncoded : ℝ) = P.value := by
  obtain ⟨c, hc⟩ := hF
  have he : ∃ x, P.toEncoded.feasible x := by
    refine ⟨fun j => c (finFunctionFinEquiv.symm j), ?_⟩
    rw [P.toEncoded_feasible_iff]
    simpa only [Equiv.symm_apply_apply] using hc
  have heB : P.toEncoded.objectiveBoundedBelow := by
    unfold EncodedRationalLP.objectiveBoundedBelow
    rwa [P.encodedObjectiveSet_eq]
  rw [EncodedRationalLP.optimalValue_eq_sInf (solver.correct _ he heB), P.encodedObjectiveSet_eq]
  rfl

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
