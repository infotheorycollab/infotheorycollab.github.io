import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Satellites
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.RecordLaw
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Packing
variable {X Y G H : Type} [Fintype X] [Fintype Y] [Fintype G] [Fintype H]
    (p : ProbDist X) (q : ProbDist Y) (g : X → G) (h : Y → H)

def both (g : X → G) (h : Y → H) (w : X × Y) := (g w.1,h w.2)

theorem fiber_both (x : X) (y : Y) :
    fiber (p.prod q) (both g h) (x,y) = fiber p g x * fiber q h y := by
  rw [fiber,Fintype.sum_prod_type,fiber,fiber,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases hg : g u = g x <;> by_cases hh : h v = h y <;>
    simp [both,ProbDist.prod,hg,hh]

theorem redraw_both (x : X) (y : Y) (hx : 0 < p.pmf x) (hy : 0 < q.pmf y) :
    redraw (p.prod q) (both g h) (x,y) = (redraw p g x).prod (redraw q h y) := by
  apply Known.Operational.probDist_eq_of_pmf
  rintro ⟨u,v⟩
  have hp := (mul_pos hx hy).trans_le (fiber_lower (p.prod q) (both g h) (x,y))
  apply mul_left_cancel₀ hp.ne'
  rw [redraw_mass,fiber_both]
  change _ = _ * ((redraw p g x).pmf u * (redraw q h y).pmf v)
  rw [mul_mul_mul_comm,redraw_mass,redraw_mass]
  by_cases hg : g u = g x <;> by_cases hh : h v = h y <;>
    simp [both,ProbDist.prod,hg,hh]

theorem redraw_injective (hg : Function.Injective g) (x : X) (hx : 0 < p.pmf x)
    (f : X → ℝ) : mean (redraw p g x) f = f x := by
  refine (mean_congr _ (g:=fun _ => f x) ?_).trans (mean_const _ _)
  exact fun y hy => congrArg f (hg (redraw_tag p g x y hx hy))
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.both, ``Packing.fiber_both, ``Packing.redraw_both, ``Packing.redraw_injective] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
