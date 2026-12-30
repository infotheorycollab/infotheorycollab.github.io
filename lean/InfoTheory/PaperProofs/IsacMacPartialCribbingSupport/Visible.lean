import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.RedrawPair
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Packing
variable {X G H J : Type} [Fintype X] [Fintype G] [Fintype H]
  [Fintype J] [DecidableEq J] (P : ProbDist X) (g : X → G)

theorem redraw_eq (h : X → H) (e : ∀ x y, g x = g y ↔ h x = h y)
    (x : X) (hx : 0 < P.pmf x) : redraw P g x = redraw P h x := by
  apply Known.Operational.probDist_eq_of_pmf
  intro y
  have hf : fiber P g x = fiber P h x := by simp only [fiber,e]
  apply mul_left_cancel₀ (hx.trans_le (fiber_lower P g x)).ne'
  rw [redraw_mass,hf,redraw_mass,e]

def visible (g : X → G) (j k : J) (x : X) := (g x,if j = k then some x else none)

theorem visible_iff (j k : J) (x y : X) :
    visible g j k x = visible g j k y ↔ g x = g y ∧ (j = k → x = y) := by
  by_cases h : j = k <;> simp [visible,h]

theorem sat_joint (j k : J) (f : X → X → ℝ) :
    mean (satellites P g J) (fun x => f (x j) (x k)) =
      mean P (fun a => mean (redraw P (visible g j k) a) (f a)) := by
  by_cases h : j = k
  · subst k
    rw [sat_true P g j (fun a => f a a)]
    exact mean_congr _ fun a ha => (redraw_injective P _ (fun _ _ eq =>
      ((visible_iff _ _ _ _ _).mp eq).2 rfl) a ha _).symm
  · rw [sat_pair P g h]
    refine mean_congr _ fun x hx => ?_
    rw [redraw_eq P g (visible g j k) (fun x y => by simp [visible_iff,h]) x hx]
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.redraw_eq, ``Packing.visible, ``Packing.visible_iff, ``Packing.sat_joint] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
