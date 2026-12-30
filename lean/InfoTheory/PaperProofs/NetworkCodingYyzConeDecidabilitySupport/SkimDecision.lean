import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Skim
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenDecision
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenFlatten
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α] (g : Graph)

section
open Dag

variable (h : Space (width g)) (δ : ℝ)
def simple :=
  (∑ i ∈ range (CertRec.sources g), h (single g i)) ≤
    h (bitset (width g) (fun i => i < CertRec.sources g)) + δ ∧
  (∀ u < vertices g, ∀ v < vertices g, live g u v → holds g h δ u (slot g u v))

theorem simple_iff : simple g h δ ↔ (system (net g)).skim h δ := by
  rw [simple,System.skim,src_sum,src_eq]
  refine and_congr Iff.rfl (for_edges g _ _ ?_)
  intro a
  rw [slot_eq,holds_iff]
  change _ ↔ h (insert _ (inputs (net g) _)) ≤ h (inputs (net g) _) + δ
  rw [inputs_edge]

end

variable {G : α → Graph} {p : α → Point} {d : α → ℕ} {δ : α → ℝ}

set_option maxHeartbeats 1200000 in
theorem pr_simple (hg : Primrec G) (hp : Primrec p) (hd : At d δ) :
    PrimrecPred (fun a => simple (G a) (point (width (G a)) (p a)) (δ a)) := by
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
  unfold simple
  refine PrimrecPred.and (h2.le (h1.add hd)) ?_
  apply allLt hv
  apply allLt (hv.comp Primrec.fst)
  exact implies (prim_live h u Primrec.snd) (pr_holds h (hp.comp f) (hd.pull f) u
    (prim_slot h u Primrec.snd))

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.simple_iff, ``Screening.pr_simple] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
