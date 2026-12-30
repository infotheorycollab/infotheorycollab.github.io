import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Sandwich
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.BroadcastShannon
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupDagExact
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ColBound
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ColLift
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.DirectBound
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]
open InfoTheory.Problems.NetworkCodingCapacityDecidability
variable {V K : ℕ}

/-- Chan–Grant, Theorem 3.1(1), in symmetric unit-edge form. -/
def Colocated (N : MultiSourceDAG V K) :=
  (∀ i j, N.src i = N.src j) → dagZeroErrorCapacity N = dagAsympCapacity N

variable (q : Finset (Fin n) → ℚ) (hp : IsPolymatroid n (realRank q))
abbrev colNetwork := Col.dag (integerWeights q)
abbrev indexNetwork := (ic (integerWeights q) (integer_pos q hp)).dag 1

/-- Theorem 3(1–2) for both explicit families. The hypotheses are the
published entropy-region inputs specialized to the dimensions and networks
used here. All rate and deficit comparisons include the endpoint one. -/
theorem both_networks (hn : 2 ≤ n) (ht : TightPreservation n)
    (d : Density n) (di : Density (countLabels n + 1))
    (hc : Colocated (colNetwork q)) (hy : Dag.YYZ (colNetwork q))
    (hi : Dag.YYZ (indexNetwork q hp)) :
    let h := realRank q
    let g := h + modular n
    (Dag.system (colNetwork q)).linearOptimum = 1 ∧
    (Dag.system (indexNetwork q hp)).linearOptimum = 1 ∧
    Bounds h g (5*((n:ℝ)-1)*g univ) (colNetwork q) ∧
    Bounds h g (2*((n:ℝ)-1)*(g univ + total g)) (indexNetwork q hp) := by
  let w := integerWeights q
  have hw := integer_pos q hp
  have hs := scale_pos q
  have he := integer_exact q hp
  have hg := shift_poly hp
  have hq : 0 < (realRank q + modular n) univ :=
    zero_lt_one.trans_le (shift_pos hp univ_nonempty)
  have hm : 0 < (n:ℝ)-1 := by
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have ha : 0 ≤ total (realRank q + modular n) :=
    sum_nonneg (fun x _ => zero_le_one.trans (shift_weights hp (sig x)))
  have h1 := Col.coloc_bound w hn hw hg hs he hy
  have h2 := direct_bound (hw:=hw) hn hg hs he hi
  have hu := deficit _ (Col.nonlocal w hw) (Col.lift_code w) d (shift_weights hp) hs he
  have hv := ic_deficit hw d (shift_weights hp) hs he
  obtain ⟨e₁,e₂,_⟩ := (ic w hw).dag_exact 1 (ic_nonempty w hw)
    (ic_fresh w hw) (by simpa using direct_outer_le_one w hw) di hi
  refine ⟨Col.shannon w hw hg he,index_shannon w hw hg he,?_,?_⟩
  · exact sandwich hn hp ht (by positivity) (hc (fun _ _ => rfl)) h1 hu.2
  · exact sandwich hn hp ht (by positivity) (e₁.trans e₂.symm) h2 hv.2

end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.both_networks] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
