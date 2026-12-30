import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Density
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Packing
variable {X Y G : Type} [Fintype X] [Fintype Y] [Fintype G]
    (P : ProbDist X) (W : X → ProbDist Y) (g : X → G)

theorem density_average :
    mean (join P W) (fun w => log2 (density P W g w.1 w.2)) = gain P W g := by
  rw [join_mean]
  rfl

theorem wrong_average :
    mean P (fun x => mean (redraw P g x) (fun z =>
      mean (W x) (fun y => density P W g z y))) ≤ 1 := by
  refine le_trans ?_ (mean_const P 1).le
  apply mean_le
  intro x hx
  rw [mean_swap (redraw P g x) (W x) (fun z y => density P W g z y)]
  refine le_trans ?_ (mean_const (W x) 1).le
  exact mean_le _ fun y _ => density_mean P W g x hx y

theorem wrong_unconditional :
    mean P (fun x => mean P (fun z =>
      mean (W x) (fun y => density P W (fun _ => ()) z y))) ≤ 1 := by
  have he (x : X) : redraw P (fun _ => ()) x = P := by
    apply Known.Operational.probDist_eq_of_pmf
    intro y
    have h := redraw_mass P (fun _ => ()) x y
    simpa [fiber,P.sum_one] using h
  simpa only [he] using wrong_average P W (fun _ => ())
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.density_average, ``Packing.wrong_average, ``Packing.wrong_unconditional] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
