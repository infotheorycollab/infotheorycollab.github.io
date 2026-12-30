import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupDagExact
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open InfoTheory.Problems.NetworkCodingCapacityDecidability
namespace Dag
variable {V K : ℕ} {N : MultiSourceDAG V K}

theorem no_edges (hd : Cert.Nonlocal N) (he : (active N).card = 0) (hy : YYZ N) :
    dagZeroErrorCapacity N = 0 ∧ dagAsympCapacity N = 0 ∧
      sSup (system N).outerRates = 0 := by
  obtain ⟨_,_,p,_,q,hq,_,hm,ha,hpq⟩ := part_three hd hy
  have hu := System.rate_bound (nonlocal_system hd) hq.1 hq.2.1
  rw [(counts N).2.trans he,Nat.cast_zero] at hu
  obtain ⟨_,_,hz,hza,_⟩ := well_posed N hd
  have hac : dagAsympCapacity N ≤ q.2 := ha.le.trans hpq
  have heq := le_antisymm hu ((hz.trans hza).trans hac)
  exact ⟨le_antisymm (hza.trans (hac.trans hu)) hz,
    le_antisymm (hac.trans hu) (hz.trans hza),hm.csSup_eq.trans heq⟩

end Dag

open Lean in
run_cmd do
  for n in #[``Dag.no_edges] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
