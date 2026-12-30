import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenLimit
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenDecision
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.WeakComparison
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α] (g : Graph)

open StrictLinearIipUndecidability
abbrev Input := Graph × ℕ × ℕ
abbrev Trial := Input × ℕ

def threshold (x : Input) := (x.2.1+1:ℝ)/(x.2.2+1:ℝ)
def slack (x : Trial) := ((sources x.1.1:ℝ)+2)*System.mesh x.2

def fails (p : Point) (x : Trial) :=
  ¬ flat x.1.1 (point (width x.1.1) p) (threshold x.1) (slack x)


lemma prim_fails : PrimrecRel fails := by
  let X := Point × Trial
  have h : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hg := Primrec.fst.comp h
  have hk : Primrec (fun x : X => x.2.2) := Primrec.snd.comp Primrec.snd
  have hd : At (fun x : X => x.2.2+1) (fun x => slack x.2) := by
    have he : (fun x : X => slack x.2) =
        fun x => ((sources x.2.1.1 + 2 : ℕ):ℝ) / (x.2.2+1:ℝ) := by
      ext x
      simp [slack,System.mesh,div_eq_mul_inv]
    rw [he]
    exact At.frac (Primrec.nat_add.comp (prim_sources.comp hg) (Primrec.const 2)) hk
  have hr : At (fun x : X => x.2.1.2.2+1) (fun x => threshold x.2.1) := by
    have hq := Primrec.snd.comp h
    simpa [threshold] using At.frac (Primrec.succ.comp (Primrec.fst.comp hq))
      (Primrec.snd.comp hq)
  exact (pr_flat hg Primrec.fst hd hr).not

def reject (out : Graph × ℕ → List Point) (x : Trial) :=
  ¬ Cert.Nonlocal (net x.1.1) ∨ ∀ p ∈ out (x.1.1,x.2), fails p x

set_option maxHeartbeats 1100000 in
theorem search {out : Graph × ℕ → List Point} (ho : Computable out) :
    REPred (fun x => ∃ k, reject out (x,k)) := by
  have ht : Computable (fun x : Trial => (out (x.1.1,x.2),x)) :=
    (ho.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).pair Computable.id
  have hp : PrimrecPred (fun y : List Point × Trial =>
      ¬ Cert.Nonlocal (net y.2.1.1) ∨ ∀ p ∈ y.1, fails p y.2) :=
    (prim_nonlocal.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).not.or
      (prim_fails.forall_mem_list.comp Primrec.fst Primrec.snd)
  apply re_exists_nat (p:=reject out)
  exact (re_preimage hp.computablePred.to_re ht).of_eq (fun _ => Iff.rfl)

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.prim_fails, ``Screening.search] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
