import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SkimCover
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SkimDistance
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SkimDecision
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CloudPrefix
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetColPrim
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec Metric StrictLinearIipUndecidability
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α]

def test (g : Graph) (m j : ℕ) (L R : List Point) :=
  ∀ p ∈ L, simple g (point (width g) p) (((sources g:ℝ)+2)*System.mesh m) →
    ∃ q ∈ R, dist (point (width g) p) (point (width g) q) ≤ System.mesh j

lemma test_iff (g : Graph) (m j : ℕ) (L R : List Point) :
    test g m j L R ↔ (D g).fits (points g L) (points g R) m (System.mesh j) := by
  simp only [test,System.fits,points,D,Set.forall_mem_image,Set.mem_setOf_eq,
    Set.exists_mem_image,simple_iff,(Dag.counts (net g)).1]

lemma pr_slack {G : α → Graph} {m : α → ℕ} (hg : Primrec G) (hm : Primrec m) :
    At (fun x => m x+1) (fun x => ((sources (G x):ℝ)+2)*System.mesh (m x)) := by
  simpa [System.mesh,div_eq_mul_inv] using
    At.frac (Primrec.nat_add.comp (prim_sources.comp hg) (Primrec.const 2)) hm

set_option maxHeartbeats 1000000 in
theorem prim_test {G : α → Graph} {m j : α → ℕ} {L R : α → List Point}
    (hg : Primrec G) (hm : Primrec m) (hj : Primrec j) (hl : Primrec L) (hr : Primrec R) :
    PrimrecPred (fun a => test (G a) (m a) (j a) (L a) (R a)) := by
  unfold test
  apply CertGadget.allList hl
  have h : Primrec (fun z : α × Point => z.1) := Primrec.fst
  apply implies (pr_simple (hg.comp h) Primrec.snd (pr_slack (hg.comp h) (hm.comp h)))
  apply CertGadget.exList (hr.comp h)
  exact pr_close (prim_width.comp (hg.comp (h.comp Primrec.fst)))
    (Primrec.snd.comp Primrec.fst) Primrec.snd (hj.comp (h.comp Primrec.fst))

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.test_iff, ``Screening.pr_slack, ``Screening.prim_test] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
