import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.VamosRank
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.BothNetworks
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Gadget InfoTheory.Problems.NetworkCodingCapacityDecidability
namespace Vamos

/-- The two finite premises are the rank-table and broadcast-cost
certificates of verify_vamos_deficits. All other premises are published
capacity and entropy-region results as in Theorem 3. -/
theorem certified (hp : IsPolymatroid 8 (realRank q)) (sumcheck : total g = 19697)
    (ht : TightPreservation 8) (d : Density 8) (di : Density (countLabels 8 + 1))
    (hc : Colocated (colNetwork q)) (hy : Dag.YYZ (colNetwork q))
    (hi : Dag.YYZ (indexNetwork q hp)) :
    (Dag.system (colNetwork q)).linearOptimum = 1 ∧
    (Dag.system (indexNetwork q hp)).linearOptimum = 1 ∧
    g Finset.univ = 12 ∧ total g = 19697 ∧
    dagZeroErrorCapacity (colNetwork q) = dagAsympCapacity (colNetwork q) ∧
    dagZeroErrorCapacity (indexNetwork q hp) = dagAsympCapacity (indexNetwork q hp) ∧
    1/9240 ≤ 1 - dagAsympCapacity (colNetwork q) ∧
    1/6070372 ≤ 1 - dagAsympCapacity (indexNetwork q hp) := by
  obtain ⟨a,b,c,i⟩ := both_networks q hp (by decide) ht d di hc hy hi
  refine ⟨a,b,top,sumcheck,c.exact_rate,i.exact_rate,?_,?_⟩
  · refine le_trans ?_ c.lower
    change 1/9240 ≤ coneDist g / (5*((8:ℕ)-1:ℝ)*g Finset.univ)
    rw [top,numerical_bounds.2.2.1]
    norm_num
    <;> linarith only [lower]
  · refine le_trans ?_ i.lower
    change 1/6070372 ≤ coneDist g / (2*((8:ℕ)-1:ℝ)*(g Finset.univ + total g))
    rw [top,sumcheck,numerical_bounds.2.2.2]
    norm_num
    <;> linarith only [lower]

end Vamos

open Lean in
run_cmd do
  for n in #[``Vamos.certified] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
