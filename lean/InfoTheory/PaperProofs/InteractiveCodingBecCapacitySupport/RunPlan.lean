import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SlotPlan
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.RunCount
import Mathlib.Data.List.Destutter
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Pairwise

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

private def changesFrom (prev : Bool) : List Bool → ℕ
  | [] => 0
  | next :: tail => (if prev = next then 0 else 1) + changesFrom next tail

private theorem fold_changed (bits : List Bool) (prev : Bool) (c : ℕ) :
    (bits.foldl appendSpeaker (c,some prev)).1 = c + changesFrom prev bits := by
  induction bits generalizing prev c with
  | nil => simp [changesFrom]
  | cons x xs ih =>
    simp only [List.foldl_cons, appendSpeaker, Option.some.injEq, changesFrom]
    rw [ih, Nat.add_assoc]

private theorem destutter_changed (bits : List Bool) (prev : Bool) :
    (bits.destutter' (· ≠ ·) prev).length = 1 + changesFrom prev bits := by
  induction bits generalizing prev with
  | nil => simp [changesFrom]
  | cons x xs ih =>
    by_cases h : prev = x
    · subst x
      simp [changesFrom, ih]
    · rw [List.destutter'_cons, ite_eq_left h, List.length_cons, ih, changesFrom, ite_eq_right h]
      omega

theorem runCount_destutter (bits : List Bool) :
    runCount bits = (bits.destutter (· ≠ ·)).length := by
  cases bits with
  | nil => rfl
  | cons b bits =>
    simp only [runCount, runState, List.foldl_cons, appendSpeaker, reduceCtorEq, ↓reduceIte,
      zero_add, List.destutter_cons']
    rw [fold_changed, destutter_changed]

private def deliveredSlots {N : ℕ} (e : Fin N → Bool) : List (Fin N) :=
  (List.finRange N).filter (fun i => !(e i))

private theorem deliveredSlots_speakers {N : ℕ} (s e : Fin N → Bool) :
    (deliveredSlots e).map s = deliveredSpeakers s e := by
  unfold deliveredSlots deliveredSpeakers List.finRange
  rw [show (List.ofFn fun i => if e i then none else some (s i)) =
    (List.ofFn fun i : Fin N => i).map (fun i => if e i then none else some (s i)) by
      rw [List.map_ofFn]
      rfl]
  rw [List.filterMap_map]
  generalize (List.ofFn (fun i : Fin N => i)) = slots
  induction slots with
  | nil => rfl
  | cons i l ih =>
    cases hi : e i <;> simp [hi, ih]

def runStartSlots {N : ℕ} (s e : Fin N → Bool) : List (Fin N) :=
  (deliveredSlots e).destutter (fun a b => s a ≠ s b)

theorem runStartSlots_count {N : ℕ} (s e : Fin N → Bool) :
    (runStartSlots s e).length = runCount (deliveredSpeakers s e) := by
  rw [runCount_destutter, ← deliveredSlots_speakers]
  unfold runStartSlots
  calc
    _ = (((deliveredSlots e).destutter (fun a b => s a ≠ s b)).map s).length := by simp
    _ = _ := congrArg List.length (List.map_destutter (fun _ _ _ _ => Iff.rfl))

theorem runStartSlots_sorted {N : ℕ} (s e : Fin N → Bool) :
    (runStartSlots s e).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange N).sublist
    ((List.destutter_sublist _ _).trans List.filter_sublist)

theorem runStartSlots_alternates {N : ℕ} (s e : Fin N → Bool) :
    (runStartSlots s e).IsChain (fun a b => s a ≠ s b) :=
  List.isChain_destutter _ _

theorem runStartSlots_delivered {N : ℕ} (s e : Fin N → Bool) (i : Fin N)
    (hi : i ∈ runStartSlots s e) : e i = false := by
  have hm : i ∈ deliveredSlots e := (List.destutter_sublist _ _).mem hi
  unfold deliveredSlots at hm
  simpa using (List.mem_filter.mp hm).2

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
