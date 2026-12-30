import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Dynamics
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Forest
import Mathlib.Data.List.OfFn

/-! Shift register dynamics for the paper's binary contexts. -/
noncomputable section
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Context

variable {M : ℕ}

def shift (x : Word M) (a : Bool) : Word M :=
  fun i => ((List.ofFn x ++ [a]).drop 1)[i.val]'(by simp)

theorem shift_list (x : Word M) (a : Bool) :
    List.ofFn (shift x a) = (List.ofFn x ++ [a]).drop 1 := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    rw [List.getElem_ofFn]
    rfl

theorem shift_word (w : List Bool) (x : Word M) :
    List.ofFn (w.foldl shift x) = (List.ofFn x ++ w).drop w.length := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    rw [List.foldl_cons, ih, shift_list, ← List.drop_append_of_le_length (by simp),
      List.drop_drop, List.append_assoc, List.singleton_append, List.length_cons, Nat.add_comm 1]

theorem shift_memory (hm : 0 < M) : Memory (shift (M := M)) M := by
  have h (w : List Bool) (hw : w.length = M) (x : Word M) :
      List.ofFn (w.foldl shift x) = w := by
    rw [shift_word, show w.length = (List.ofFn x).length by simp [hw], List.drop_left]
  refine ⟨hm, ?_, ?_⟩
  · intro w hw
    exact ⟨w.foldl shift (fun _ => false), fun x =>
      List.ofFn_injective ((h w hw x).trans (h w hw _).symm)⟩
  · intro x y
    exact ⟨List.ofFn y, List.length_ofFn, List.ofFn_injective (h _ List.length_ofFn x)⟩

open Lean in
run_cmd do
  for nm in #[``shift_list, ``shift_word, ``shift_memory] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Context
end
