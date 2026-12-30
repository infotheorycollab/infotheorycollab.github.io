import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowContinuation
import Mathlib.Data.List.OfFn

/-! # The accepted padded row has exactly the constructor and digits read by the machine -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowContinuation

open RationalRegisters

abbrev Direction (k l J : ℕ) :=
  Unit ⊕ (BernsteinDirectionNumerators (k - 1) J ⊕ BernsteinDirectionNumerators (l - 1) J)

variable {k l n N J : ℕ}

def sideOf : Direction k l J → Option Side
  | .inl _ => none
  | .inr (.inl _) => some .left
  | .inr (.inr _) => some .right

def typedMode : BernsteinLPRow k l n N J → Mode
  | .inl _ => .box
  | .inr (_, d) => stateMode (sideOf d)

def rankMode : PaddedBernsteinRanks → Mode
  | .box .. => .box
  | .state _ .plain => .plain
  | .state _ (.left _) => .left
  | .state _ (.right _) => .right

private theorem raw_mode (w : BernsteinRowRegisters.RowWords) :
    rankMode w.ranks = Mode.ofNumber w.tag := by
  rcases w with ⟨t, q, r, d⟩
  cases t with
  | zero => rfl
  | succ t =>
    cases t with
    | zero => rfl
    | succ t => cases t <;> rfl

theorem accepted_mode (i : Fin (paddedBernsteinRowCount k l n N J))
    {row : BernsteinLPRow k l n N J} (h : paddedBernsteinRow i = some row) :
    activeMode k l n J i.val = typedMode row := by
  have ranks : (words k l n J i.val).ranks = paddedBernsteinRanksAt i := BernsteinRowRegisters.rowWords_exact i
  rw [activeMode, ← raw_mode, ranks, paddedBernsteinRow_acceptedRanks i h]
  rcases row with p | ⟨_, ⟨⟩ | (_ | _)⟩ <;> rfl

def typedDirectionDigits : Direction k l J → Option (List ℕ)
  | .inl _ => none
  | .inr (.inl a) => some (List.ofFn fun i => (a.val i).val)
  | .inr (.inr b) => some (List.ofFn fun i => (b.val i).val)

theorem accepted_state_digits (i : Fin (paddedBernsteinRowCount k l n N J))
    (m : BernsteinSimplexNumerators k l N) (d : Direction k l J)
    (h : paddedBernsteinRow i = some (.inr (m, d))) :
    let w := words k l n J i.val
    rawLeft k l N w = List.ofFn (fun i : Fin (k - 1) => (m.val (Fin.castAdd (l - 1) i)).val) ∧
      rawRight k l N w = List.ofFn (fun j : Fin (l - 1) => (m.val (Fin.natAdd (k - 1) j)).val) ∧
      rawDigits k l J w (sideOf d) = (typedDirectionDigits d).getD [] := by
  have mode : activeMode k l n J i.val = stateMode (sideOf d) := accepted_mode i h
  have lists := paddedBernsteinRow_acceptedDigits i h
  have typed :
      BernsteinLPRow.serializationDigits (n := n) (.inr (m, d)) =
        .state (List.ofFn fun i : Fin (k - 1) => (m.val (Fin.castAdd (l - 1) i)).val)
          (List.ofFn fun j : Fin (l - 1) => (m.val (Fin.natAdd (k - 1) j)).val) (typedDirectionDigits d) := by
    rcases d with ⟨⟩ | (_ | _) <;> rfl
  rw [stateDigitsAt i mode, typed] at lists
  obtain ⟨left, right, direction⟩ := PaddedBernsteinRowDigits.state.inj lists
  exact ⟨left, right, congrArg (·.getD []) direction⟩

variable {R : Type} [DecidableEq R] [Fintype R]

theorem accepted_loaded {L : Layout k l R} {s : RegisterState R} {B H K : ℕ}
    (i : Fin (paddedBernsteinRowCount k l n N J)) (m : BernsteinSimplexNumerators k l N) (d : Direction k l J)
    (load : Loaded L s n N J i.val B H K) (h : paddedBernsteinRow i = some (.inr (m, d))) :
    BernsteinRowValidity.Loaded (L.validation (sideOf d)) (result L s H K) N J
      (List.ofFn fun i : Fin (k - 1) => (m.val (Fin.castAdd (l - 1) i)).val)
      (List.ofFn fun j : Fin (l - 1) => (m.val (Fin.natAdd (k - 1) j)).val)
      ((typedDirectionDigits d).getD []) := by
  have mode : activeMode k l n J i.val = stateMode (sideOf d) := accepted_mode i h
  have stage := result_validation_loaded i load mode
  obtain ⟨left, right, direction⟩ := accepted_state_digits i m d h
  simpa only [left, right, direction] using stage

private theorem ofFn_get_eq {α : Type} {d : ℕ} (f g : Fin d → α)
    (h : List.ofFn f = List.ofFn g) (i : Fin d) : f i = g i :=
  congrFun (List.ofFn_injective h) i

omit [DecidableEq R] [Fintype R] in
theorem accepted_simplexWords {L : Layout k l R} {s : RegisterState R}
    {m : BernsteinSimplexNumerators k l N} {d : Direction k l J}
    (load : BernsteinRowValidity.Loaded (L.validation (sideOf d)) s N J
      (List.ofFn fun i : Fin (k - 1) => (m.val (Fin.castAdd (l - 1) i)).val)
      (List.ofFn fun j : Fin (l - 1) => (m.val (Fin.natAdd (k - 1) j)).val)
      ((typedDirectionDigits d).getD [])) :
    ∀ i, s.bank (L.simplexDigit i) = ((m.val i).val : ℚ) := by
  have left (i : Fin (k - 1)) :=
    ofFn_get_eq (fun q => s.bank (L.simplexDigit (Fin.castAdd (l - 1) q)))
      (fun q => ((m.val (Fin.castAdd (l - 1) q)).val : ℚ))
      (by simpa only [Layout.validation, Layout.leftDigits, List.map_ofFn, Function.comp_def] using load.left_eq) i
  have right (j : Fin (l - 1)) :=
    ofFn_get_eq (fun q => s.bank (L.simplexDigit (Fin.natAdd (k - 1) q)))
      (fun q => ((m.val (Fin.natAdd (k - 1) q)).val : ℚ))
      (by simpa only [Layout.validation, Layout.rightDigits, List.map_ofFn, Function.comp_def] using load.right_eq) j
  exact Fin.addCases left right

omit [DecidableEq R] [Fintype R] in
theorem accepted_leftDirection {L : Layout k l R} {s : RegisterState R}
    {m : BernsteinSimplexNumerators k l N} (d : BernsteinDirectionNumerators (k - 1) J)
    (load : BernsteinRowValidity.Loaded (L.validation (some .left)) s N J
      (List.ofFn fun i : Fin (k - 1) => (m.val (Fin.castAdd (l - 1) i)).val)
      (List.ofFn fun j : Fin (l - 1) => (m.val (Fin.natAdd (k - 1) j)).val)
      (List.ofFn fun i => (d.val i).val)) :
    ∀ i : Fin (k - 1), s.bank (L.directionDigit .left i) = ((d.val i).val : ℚ) := by
  have eq := load.direction_eq
  change ((List.ofFn fun i : Fin (k - 1) => L.directionDigit .left i).map s.bank) =
    (List.ofFn fun i : Fin (k - 1) => (d.val i).val).map (fun x : ℕ => (x : ℚ)) at eq
  rw [List.map_ofFn, List.map_ofFn] at eq
  exact ofFn_get_eq _ _ eq

omit [DecidableEq R] [Fintype R] in
theorem accepted_rightDirection {L : Layout k l R} {s : RegisterState R}
    {m : BernsteinSimplexNumerators k l N} (d : BernsteinDirectionNumerators (l - 1) J)
    (load : BernsteinRowValidity.Loaded (L.validation (some .right)) s N J
      (List.ofFn fun i : Fin (k - 1) => (m.val (Fin.castAdd (l - 1) i)).val)
      (List.ofFn fun j : Fin (l - 1) => (m.val (Fin.natAdd (k - 1) j)).val)
      (List.ofFn fun i => (d.val i).val)) :
    ∀ i : Fin (l - 1), s.bank (L.directionDigit .right i) = ((d.val i).val : ℚ) := by
  have eq := load.direction_eq
  change ((List.ofFn fun i : Fin (l - 1) => L.directionDigit .right i).map s.bank) =
    (List.ofFn fun i : Fin (l - 1) => (d.val i).val).map (fun x : ℕ => (x : ℚ)) at eq
  rw [List.map_ofFn, List.map_ofFn] at eq
  exact ofFn_get_eq _ _ eq

theorem accepted_box_ranks (i : Fin (paddedBernsteinRowCount k l n N J)) (b : Bool)
    (c : BernsteinLPColumn ((k - 1) + (l - 1)) n) (h : paddedBernsteinRow i = some (.inl (b, c))) :
    paddedBernsteinRanksAt i = .box b (finFunctionFinEquiv c).val :=
  paddedBernsteinRow_acceptedRanks i h

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowContinuation
