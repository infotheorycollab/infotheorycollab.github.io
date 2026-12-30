import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.PrimTags
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open CertGadget CertGadget.Enum CertIso
namespace Render

theorem p_relay : Primrec relay := Primrec.sumInr.comp Primrec.sumInl
theorem p_middle : Primrec middle := Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl)
theorem p_fork : Primrec fork :=
  Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl))
theorem p_dest : Primrec dest :=
  Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInr))

theorem p_links : Primrec links :=
  Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_map p_lanes ((Primrec.const origin).pair (p_relay.comp Primrec.snd)).to₂)
    (Primrec.list_map p_lanes ((p_relay.comp Primrec.snd).pair
      (p_middle.comp (Primrec.fst.comp Primrec.snd))).to₂))
    (Primrec.list_map p_outputs ((p_middle.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).pair
      (p_fork.comp Primrec.snd)).to₂))
    (Primrec.list_map p_outputs ((p_fork.comp Primrec.snd).pair
      (p_dest.comp (Primrec.snd.comp Primrec.snd))).to₂)

theorem p_requests : Primrec requests :=
  Primrec.list_map (p_receivers.comp Primrec.fst)
    ((p_dest.comp Primrec.snd).pair (Primrec.snd.comp Primrec.snd)).to₂

theorem p_graph : Primrec graph :=
  prim_render (s := fun _ _ => origin)
    (r := fun d x y => (x,y) ∈ links d) (t := fun d x y => (x,y) ∈ requests d)
    (prim_levels (d := fun _ => phase) p_tags (p_phase.comp Primrec.snd).to₂)
    (p_indices.comp Primrec.fst) (Primrec.const origin).to₂
    (CertRec.member.comp (p_links.comp (Primrec.fst.comp Primrec.fst))
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
    (CertRec.member.comp (p_requests.comp (Primrec.fst.comp Primrec.fst))
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))

end Render

open Lean in
run_cmd do
  for n in #[``Render.p_relay, ``Render.p_middle, ``Render.p_fork, ``Render.p_dest, ``Render.p_links, ``Render.p_requests, ``Render.p_graph] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
