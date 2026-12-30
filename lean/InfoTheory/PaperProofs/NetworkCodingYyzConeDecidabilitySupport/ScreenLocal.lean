import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenFlatTest
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α] (g : Graph)

open Dag

variable {G : α → Graph} {v i : α → ℕ} {p : α → Point} {d : α → ℕ} {δ : α → ℝ}

lemma pr_sees (hg : Primrec G) (hv : Primrec v) (hi : Primrec i) :
    PrimrecPred fun a => sees (G a) (v a) (i a) := by
  unfold sees
  refine PrimrecPred.or ((Primrec.nat_lt.comp hi (prim_sources.comp hg)).and
    (Primrec.eq.comp (prim_source.comp hg hi) hv)) (someLt (prim_vertices.comp hg) ?_)
  exact (prim_live (hg.comp Primrec.fst) Primrec.snd (hv.comp Primrec.fst)).and
    (Primrec.eq.comp (prim_slot (hg.comp Primrec.fst) Primrec.snd (hv.comp Primrec.fst))
      (hi.comp Primrec.fst))

lemma at_single (hg : Primrec G) (hp : Primrec p) (hi : Primrec i) :
    At (fun a => (p a).2 + 1)
      (fun a => point (width (G a)) (p a) (single (G a) (i a))) :=
  at_point (P:=fun a j => j = i a) (prim_width.comp hg) hp
    (Primrec.eq.comp Primrec.snd (hi.comp Primrec.fst))

lemma pr_holds (hg : Primrec G) (hp : Primrec p) (hd : At d δ)
    (hv : Primrec v) (hi : Primrec i) :
    PrimrecPred (fun a => holds (G a) (point (width (G a)) (p a)) (δ a) (v a) (i a)) := by
  have he : Pred (fun a => sees (G a) (v a)) :=
    pr_sees (hg.comp Primrec.fst) (hv.comp Primrec.fst) Primrec.snd
  exact (at_point (P:=fun a j => j = i a ∨ sees (G a) (v a) j)
    (prim_width.comp hg) hp ((Primrec.eq.comp Primrec.snd (hi.comp Primrec.fst)).or he)).le
    ((at_point (prim_width.comp hg) hp he).add hd)

lemma At.pull {β : Type} [Primcodable β] {f : β → α} (hd : At d δ) (hf : Primrec f) :
    At (d ∘ f) (δ ∘ f) := by
  obtain ⟨hd,h,p,q,hp,hq,he⟩ := hd
  exact ⟨hd.comp hf,fun a => h _,p ∘ f,q ∘ f,hp.comp hf,hq.comp hf,fun _ => he _⟩

lemma at_one : At (fun _ : α => 1) (fun _ => 1) :=
  ⟨Primrec.const _,by simp,fun _ => 1,fun _ => 0,Primrec.const _,Primrec.const _,by simp⟩

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.pr_sees, ``Screening.at_single, ``Screening.pr_holds, ``Screening.At.pull, ``Screening.at_one] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
