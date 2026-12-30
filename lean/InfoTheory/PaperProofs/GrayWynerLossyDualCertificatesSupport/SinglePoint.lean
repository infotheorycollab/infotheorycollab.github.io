import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.FullInformation
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.OperationalSandwich
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Filter Bridge
namespace Operational
variable {X Z T Y U : Type} [Fintype X] [Fintype Z] [Fintype T]
    [Fintype Y] [Fintype U] [Nonempty Y] [Nonempty U]
    (p : ProbDist X) (W : X → ProbDist Z) (V : X → ProbDist T)
    (d : X → Y → ℝ) (e : X → U → ℝ)

theorem one_full [Nonempty X] {D F : ℝ} (hi : interiorPair p W V d e D F) :
    (innerRates p W V d e D F).Nonempty := by
  obtain ⟨δ,hδ,hD,hF,hd,he⟩ := strict_pair p W V d e hi
  let j := Fintype.equivFin X
  let f := fun x => j x
  obtain ⟨s,hs⟩ := Coordinates.exists_coordinates (q := p.pmf) ⟨p.nonneg,p.sum_one⟩ (signal f)
  choose y _ hy using fun x => Finset.exists_mem_eq_inf' Finset.univ_nonempty (d x)
  choose z _ hz using fun x => Finset.exists_mem_eq_inf' Finset.univ_nonempty (e x)
  refine ⟨_,Broadcast.common_only _ _ s.split
    (rate_bound p W d f hs Fintype.card_pos)
    (rate_bound p V e f hs Fintype.card_pos)
    ?_ ?_ (by linarith) (by linarith)⟩
  · apply (loss_bound p W d f hs (fun a _ => y (j.symm a))).trans
    simp only [f,Equiv.symm_apply_apply,← Finset.sum_mul,ProbDist.sum_one,one_mul]
    unfold floorLoss best at hd
    simp_rw [hy] at hd
    exact hd.trans (sub_le_self _ hδ.le)
  · apply (loss_bound p V e f hs (fun a _ => z (j.symm a))).trans
    simp only [f,Equiv.symm_apply_apply,← Finset.sum_mul,ProbDist.sum_one,one_mul]
    unfold floorLoss best at he
    simp_rw [hz] at he
    exact he.trans (sub_le_self _ hδ.le)

end Operational

open Lean in
run_cmd do
  for n in #[``Operational.one_full] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
