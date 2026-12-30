import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Family
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FiberLaw
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Rectangle
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Packing
variable {X G : Type} [Fintype X] [Fintype G] (P : ProbDist X) (g : X → G)

def index (g : X → G) := Fintype.equivFin G ∘ g

def redraw (x : X) := Observe.posterior P (index g) (index g x)

theorem index_mass (x : X) :
    (P.map (index g)).pmf (index g x) = fiber P g x := by
  rw [Observe.obs_pmf]
  simp [index,fiber]

theorem redraw_mass (x y : X) :
    fiber P g x * (redraw P g x).pmf y = if g y = g x then P.pmf y else 0 := by
  rw [← index_mass,redraw,Observe.mass]
  simp [index]

theorem redraw_mean (f : X → ℝ) :
    mean P (fun x => mean (redraw P g x) f) = mean P f := by
  let F := fun i => mean (Observe.posterior P (index g) i) f
  have eq := project_mean P (index g) F
  exact eq.symm.trans (Dialogue.observe_sum P (index g) (fun _ => f))

theorem redraw_tag (x y : X) (hx : 0 < P.pmf x) (hy : 0 < (redraw P g x).pmf y) :
    g y = g x := by
  have he := mul_pos (hx.trans_le (fiber_lower P g x)) hy
  rw [redraw_mass] at he
  split at he <;> simp_all

theorem redraw_same {x y : X} (h : g y = g x) :
    redraw P g y = redraw P g x := by simp [redraw,index,h]

end Packing
open Lean in
run_cmd do
  for n in #[``Packing.index, ``Packing.redraw, ``Packing.index_mass, ``Packing.redraw_mass, ``Packing.redraw_mean, ``Packing.redraw_tag, ``Packing.redraw_same] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
