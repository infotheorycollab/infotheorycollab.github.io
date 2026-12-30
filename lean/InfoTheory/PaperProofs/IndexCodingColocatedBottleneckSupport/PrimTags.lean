import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Rendering
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open CertGadget CertGadget.Enum CertIso
namespace Render

theorem p_count : Primrec count := Primrec.succ.comp Primrec.fst
theorem p_indices : Primrec indices := Primrec.list_range.comp p_count
theorem p_ports : Primrec ports := Primrec.list_cons.comp (Primrec.const none)
  (Primrec.list_map p_indices (Primrec.option_some.comp Primrec.snd).to₂)

theorem p_lanes : Primrec lanes :=
  prim_cross (p_ports.comp Primrec.fst) (Primrec.list_range.comp
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const none))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂

theorem p_receivers : Primrec receivers :=
  prim_cross (Primrec.const [false,true]) (p_indices.comp Primrec.fst).to₂

theorem p_hears : PrimrecPred (fun z : Design × Out => hears z.1.1 z.2) := by
  have hj : Primrec (fun z : Design × Out => z.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hi : Primrec (fun z : Design × Out => z.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hb : Primrec (fun z : Design × Out => z.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have he := Primrec.eq.comp hj (Primrec.option_some.comp hi)
  exact ((Primrec.eq.comp hb (Primrec.const false)).and he).or
    ((Primrec.eq.comp hb (Primrec.const true)).and
      ((Primrec.eq.comp hj (Primrec.const none)).or (he.not.and
        (CertRec.member.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (hi.pair (Primrec.option_getD_default.comp hj))))))

theorem p_outputs : Primrec outputs :=
  prim_filter (p := fun (d : Design) (z : Out) => hears d.1 z)
    (prim_cross p_lanes (p_receivers.comp (Primrec.fst.comp Primrec.fst)).to₂) p_hears

theorem p_tags : Primrec tags :=
  prim_plus (Primrec.const [()]) (prim_plus p_lanes
    (prim_plus (p_ports.comp Primrec.fst) (prim_plus p_outputs (p_receivers.comp Primrec.fst))))

theorem p_elim {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : A → C} {g : B → C} (hf : Primrec f) (hg : Primrec g) :
    Primrec (Sum.elim f g) :=
  prim_cases (f := fun _ => f) (g := fun _ => g) Primrec.id
    (hf.comp Primrec.snd).to₂ (hg.comp Primrec.snd).to₂

theorem p_phase : Primrec phase :=
  p_elim (Primrec.const 0) (p_elim (Primrec.const 1)
    (p_elim (Primrec.const 2) (p_elim (Primrec.const 3) (Primrec.const 4))))

end Render

open Lean in
run_cmd do
  for n in #[``Render.p_count, ``Render.p_indices, ``Render.p_ports, ``Render.p_lanes, ``Render.p_receivers, ``Render.p_hears, ``Render.p_outputs, ``Render.p_tags, ``Render.p_elim, ``Render.p_phase] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
