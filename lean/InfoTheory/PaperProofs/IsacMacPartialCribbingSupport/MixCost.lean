import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LocalPrice
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

namespace Cloud
open Policy Dialogue Decode
variable (U : Cloud X Y)

theorem avg_commute (a : ProbDist A) (F : Fin U.n → A → ℝ) :
    U.avg (fun i => ∑ t, a.pmf t * F i t) = ∑ t, a.pmf t * U.avg (fun i => F i t) :=
  interchange U.w a F

theorem law_cost (F : X × Y → ℝ) :
    U.avg (fun i => ∑ v, (U.atLabel i).pmf v * F v) = ∑ v, U.law.pmf v * F v := by
  simp only [avg,law,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem mean_mix (a : ProbDist A) (b : ProbDist B) (F : X × Y → A → B → ℝ) :
    U.avg (fun j => forecastMean a b (fun _ _ => F) (U.x j) (U.y j)) =
      average a b (fun i k => ∑ v, U.law.pmf v * F v i k) := by
  let H := fun j i k => ∑ v, (U.atLabel j).pmf v * F v i k
  refine (U.avg_commute a (fun j i => ∑ k, b.pmf k * H j i k)).trans ?_
  refine sum_congr rfl fun i _ => congrArg (a.pmf i * ·) ?_
  refine (U.avg_commute b (fun j k => H j i k)).trans ?_
  exact sum_congr rfl fun k _ => congrArg (b.pmf k * ·) (U.law_cost (fun v => F v i k))
end Cloud
open Lean in
run_cmd do
  for n in #[``Cloud.avg_commute, ``Cloud.law_cost, ``Cloud.mean_mix] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
