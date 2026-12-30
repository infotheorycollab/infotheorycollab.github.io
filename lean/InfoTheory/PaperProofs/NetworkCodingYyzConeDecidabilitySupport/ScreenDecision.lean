import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenLocal
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α] (g : Graph)

variable {G : α → Graph} {p : α → Point} {d e : α → ℕ} {δ r : α → ℝ}

set_option maxHeartbeats 1200000 in
theorem pr_flat (hg : Primrec G) (hp : Primrec p) (hd : At d δ) (hr : At e r) :
    PrimrecPred (fun a => flat (G a) (point (width (G a)) (p a)) (r a) (δ a)) := by
  let X := (α × ℕ) × ℕ
  have f : Primrec (fun z : X => z.1.1) := Primrec.fst.comp Primrec.fst
  have u : Primrec (fun z : X => z.1.2) := Primrec.snd.comp Primrec.fst
  have h : Primrec (fun z : X => G z.1.1) := hg.comp f
  have hn := prim_sources.comp hg
  have hv := prim_vertices.comp hg
  have h1 := at_point (P:=fun a j => j < sources (G a)) (prim_width.comp hg) hp
    (Primrec.nat_lt.comp Primrec.snd (hn.comp Primrec.fst))
  have h2 := At.sum (d:=fun a => (p a).2+1)
    (f:=fun a i => point (width (G a)) (p a) (single (G a) i)) hn
    (at_single (hg.comp Primrec.fst) (hp.comp Primrec.fst) Primrec.snd)
  unfold flat
  refine PrimrecPred.and (h2.le (h1.add hd)) (PrimrecPred.and ?_
    (PrimrecPred.and ?_ (PrimrecPred.and ?_ ?_)))
  · apply allLt hv
    apply allLt (hv.comp Primrec.fst)
    exact implies (prim_live h u Primrec.snd) (pr_holds h (hp.comp f) (hd.pull f) u
      (prim_slot h u Primrec.snd))
  · apply allLt hv
    apply allLt (hn.comp Primrec.fst)
    exact implies (prim_demand.comp (h.pair (u.pair Primrec.snd)))
      (pr_holds h (hp.comp f) (hd.pull f) u Primrec.snd)
  · apply allLt hn
    have hf : Primrec (fun z : α × ℕ => z.1) := Primrec.fst
    exact (hr.pull hf).le ((at_single (hg.comp hf) (hp.comp hf) Primrec.snd).add (hd.pull hf))
  · apply allLt hv
    apply allLt (hv.comp Primrec.fst)
    exact implies (prim_live h u Primrec.snd)
      ((at_single h (hp.comp f) (prim_slot h u Primrec.snd)).le (at_one.add (hd.pull f)))

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.pr_flat] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
