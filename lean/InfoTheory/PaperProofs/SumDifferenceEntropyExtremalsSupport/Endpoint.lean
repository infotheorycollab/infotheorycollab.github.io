import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.RightBound
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.LeftBound
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Strict
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem small_criterion (q : Weight) (h : 0 < q.val) (k : q.val ≤ 87/1000)
    (hc : 1053568631/1000000000 ≤ cmax G) : criterion q (K G) := by
  have hk := K_lower hc
  exact (left_bound q h k).trans_le
    ((show (74:ℝ)/1000 ≤ 5084/100000 * (1466/1000) by norm_num).trans
      (mul_le_mul hk (right_bound q h k) (by norm_num) K_bounds.1))

theorem strict_endpoint (q : Weight) (h : 0 < q.val) (k : q.val ≤ 87/1000)
    (hc : 1053568631/1000000000 ≤ cmax G) {P : GroupPMF G} (hp : AtMass q P) :
    rho P < 1/(1-q.val*K G) :=
  strict_upper q h (by linarith) hp (small_criterion q h k hc)

open Lean in
run_cmd do
  for n in #[``small_criterion, ``strict_endpoint] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
