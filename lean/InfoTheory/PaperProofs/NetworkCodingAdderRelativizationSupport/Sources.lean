import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Networks
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Separate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {D : MultiSourceDAG V 3} {cap : Edge V} {e : Encoder D M cap}

theorem source_equal (e : Encoder D M cap) (u v : Fin V) (h : ∀ w, ¬active D w u)
    {x y : Msg 3 M} (hs : ∀ i, D.src i = u → x i = y i) :
    e.send x u v = e.send y u v :=
  e.causal _ _ u ⟨incoming_eq e u (fun w hw => (h w hw).elim),hs⟩ v

theorem six_separate {cap : Edge 6} (e : Encoder star M cap) : six.separate e := by
  constructor
  · intro x y h₀ h₁
    apply source_equal e _ _ (by unfold active; decide)
    intro i hi
    have : i = 0 ∨ i = 1 := by
      exact (by decide : ∀ j, star.src j = six.left → j = 0 ∨ j = 1) i hi
    rcases this with rfl|rfl <;> assumption
  intro x y h₂
  apply source_equal e _ _ (by unfold active; decide)
  intro i hi
  have : i = 2 := (by decide : ∀ j, star.src j = six.right → j = 2) i hi
  rwa [this]

theorem eight_right {cap : Edge 8} {on : Bool} (e : Encoder (coordinated on) M cap)
    (x y : Msg 3 M) (h₂ : x 2 = y 2) : e.send x 1 4 = e.send y 1 4 := by
  apply source_equal e _ _ (by cases on <;> unfold active <;> decide)
  intro i hi
  have h : ∀ j, (coordinated on).src j = 1 → j = 2 := by cases on <;> decide
  rwa [h i hi]

theorem removed_separate {cap : Edge 8} (e : Encoder (coordinated false) M cap) :
    (eight false).separate e := by
  refine ⟨?_,eight_right e⟩
  intro x y h₀ h₁
  apply e.causal
  refine ⟨incoming_eq e _ ?_,?_⟩
  · intro w hw
    have hw' := (by unfold active; decide :
      ∀ j, active (coordinated false) j (eight false).left → j = 0) w hw
    subst w
    apply source_equal e _ _ (by unfold active; decide)
    intro i hi
    have h := (by decide : ∀ j, (coordinated false).src j = 0 → j = 0 ∨ j = 1) i hi
    rcases h with rfl|rfl <;> assumption
  intro i hi
  exact ((by decide : ∀ j, (coordinated false).src j ≠ (eight false).left) i hi).elim

open Lean in
run_cmd do
  for n in #[``source_equal, ``six_separate, ``eight_right, ``removed_separate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
