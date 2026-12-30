import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Achievability
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Order
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Boundary

theorem global_capacity {p : ℝ} (hp : 0 < p) (hu : p < 1/2) :
    globalBound p ≤ D p := lower_from_max max_expectation hp hu

theorem threshold_capacity {u : ℝ} (hu : 0 < u) (hh : u ≤ 1/54) :
    1/log 2*u^2 ≤ D (1/2-u) ∧ D (1/2-u) ≤ 3/log 2*u^2 :=
  threshold_from_max max_expectation hu hh

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.global_capacity, ``PPT.threshold_capacity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
