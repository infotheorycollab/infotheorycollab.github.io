import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.CompleteCapacity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.Problems.NetworkCodingCapacityDecidability
open scoped Classical
namespace Pipe
variable {n t M : ℕ} (G : IndexCodingInstance n) (p q : ℕ)

open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability

theorem gap_factor (hg : ∀ i j, i ≠ j → G.sideInfo i j) (hn : 2 ≤ n) (hp : p < q) :
    let d := ((q:ℝ) * indexCodingBroadcastRate G - p) /
      (indexCodingBroadcastRate G + (used G).card)
    d = ((q:ℝ)-p)/(n+1:ℝ) ∧
    (q:ℝ) - dagAsympCapacity (dag G p q) = ((n+1:ℝ)/n) * d := by
  dsimp only
  rw [used_complete G hn hg,beta_complete G (by omega) hg,mul_one,
    (complete_capacity G p q hg hn (by omega)).2, sharp_gap p q hn hp,add_comm (1:ℝ)]
  have hx : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact ⟨rfl,by field_simp⟩

end Pipe

open Lean in
run_cmd do
  for n in #[``Pipe.gap_factor] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
