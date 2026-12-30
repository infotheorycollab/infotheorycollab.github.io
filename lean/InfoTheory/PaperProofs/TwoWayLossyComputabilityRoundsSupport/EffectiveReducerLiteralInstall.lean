import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterLayout
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterControl

/-! # Timed installation of fixed-size canonical rational literals -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerLiteralInstall

open Turing TimedTransducer RationalRegisters

variable {R : Type} (solver : KhachiyanBinarySolver)

private def pushWord (r : R) : List Bool → TM2.Stmt (Alphabet solver R) Unit Unit →
    TM2.Stmt (Alphabet solver R) Unit Unit
  | [], next => next
  | b :: word, next => pushWord r word (.push (slot r) (fun _ => b) next)

/-- The complete literal word is part of one fixed control statement. -/
def routine (r : R) (q : ℚ) : Routine (Alphabet solver R) where
  Label := Unit
  State := Unit
  entry := ()
  initialState := ()
  finalState := ()
  code _ := pushWord solver r (encodeRational q) .halt

variable [DecidableEq R]

abbrev Store := ∀ t, List (Alphabet solver R t)

private theorem pushWord_effect (r : R) (word : List Bool) (next : TM2.Stmt (Alphabet solver R) Unit Unit)
    (store : Store (R := R) solver) :
    TM2.stepAux (pushWord solver r word next) () store =
      TM2.stepAux next () (Function.update store (slot r) (word ++ store (slot r))) := by
  induction word generalizing next with
  | nil => rw [pushWord, List.nil_append, Function.update_eq_self]
  | cons bit word ih =>
    rw [pushWord, ih]
    simp only [TM2.stepAux.eq_1, Function.update_self, Function.update_idem, List.cons_append]

/-- All other tapes are unchanged. The destination receives the fixed word in front of its old contents. -/
def result (r : R) (q : ℚ) (store : Store (R := R) solver) : Store (R := R) solver :=
  Function.update store (slot r) (encodeRational q ++ store (slot r))

def inTime (r : R) (q : ℚ) (store : Store (R := R) solver) :
    (routine solver r q).Runs store (result solver r q store) 1 := by
  apply oneStep
  change some (TM2.stepAux (pushWord solver r (encodeRational q) .halt) () store) =
    some ((routine solver r q).final (result solver r q store))
  rw [pushWord_effect]
  rfl

theorem result_at (r : R) (q : ℚ) (store : Store (R := R) solver) :
    result solver r q store (slot r) = encodeRational q ++ store (slot r) :=
  Function.update_self _ _ _

theorem result_other (r : R) (q : ℚ) (store : Store (R := R) solver) {t : Stack solver R} (h : t ≠ slot r) :
    result solver r q store t = store t :=
  Function.update_of_ne h _ _

/-- Run the finitely many fixed declarations without inspecting any source field. -/
def sequence (qs : R → ℚ) (rs : List R) : Routine (Alphabet solver R) :=
  Routine.sequence (fun r => routine solver r (qs r)) rs

def sequenceResult (qs : R → ℚ) (rs : List R) (store : Store (R := R) solver) : Store (R := R) solver :=
  rs.foldl (fun s r => result solver r (qs r) s) store

private theorem sequenceCost (qs : R → ℚ) (rs : List R) (store : Store (R := R) solver) :
    Routine.sequenceCost (fun r => result solver r (qs r)) (fun _ _ => 1) rs store = rs.length + 1 := by
  induction rs generalizing store with
  | nil => rfl
  | cons r rs ih => simp [Routine.sequenceCost, ih, Nat.add_comm, Nat.add_left_comm]

def sequenceInTime (qs : R → ℚ) (rs : List R) (store : Store (R := R) solver) :
    (sequence solver qs rs).Runs store (sequenceResult solver qs rs store) (rs.length + 1) := by
  have valid (rs : List R) (s : Store (R := R) solver) :
      Routine.validTrace (fun r => result solver r (qs r)) (fun _ _ => True) rs s := by
    induction rs generalizing s with
    | nil => trivial
    | cons r rs ih => exact ⟨trivial, ih _⟩
  have run := Routine.sequenceInTime (fun r => routine solver r (qs r)) id
    (fun r => result solver r (qs r)) (fun _ _ => 1) (fun _ _ => True)
    (fun r s _ => inTime solver r (qs r) s) rs store (valid rs store)
  rw [sequenceCost] at run
  exact run

theorem sequence_other (qs : R → ℚ) (rs : List R) (store : Store (R := R) solver)
    {t : Stack solver R} (h : ∀ r ∈ rs, t ≠ slot r) :
    sequenceResult solver qs rs store t = store t := by
  induction rs generalizing store with
  | nil => rfl
  | cons r rs ih =>
    exact (ih _ (fun f hf => h f (List.mem_cons_of_mem _ hf))).trans
      (result_other solver r (qs r) store (h r List.mem_cons_self))

/-- Unique addresses and empty selected tapes give the exact canonical literal word. -/
theorem sequence_at (qs : R → ℚ) (rs : List R) (store : Store (R := R) solver)
    (hNodup : rs.Nodup) {r : R} (hr : r ∈ rs) (hEmpty : store (slot r) = []) :
    sequenceResult solver qs rs store (slot r) = encodeRational (qs r) := by
  induction rs generalizing store with
  | nil => simp at hr
  | cons f fs ih =>
    obtain ⟨hF, hFs⟩ := List.nodup_cons.mp hNodup
    by_cases eq : r = f
    · subst f
      change sequenceResult solver qs fs (result solver r (qs r) store) (slot r) = _
      have other : ∀ x ∈ fs, (slot r : Stack solver R) ≠ slot x := by
        intro x hx e
        have eq : r = x := Sum.inl.inj (Sum.inr.inj e)
        exact hF (eq.symm ▸ hx)
      rw [sequence_other solver qs fs _ other, result_at, hEmpty, List.append_nil]
    · exact ih _ hFs ((List.mem_cons.mp hr).resolve_left eq)
        ((result_other solver f (qs f) store (fun e => eq (Sum.inl.inj (Sum.inr.inj e)))).trans hEmpty)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerLiteralInstall
