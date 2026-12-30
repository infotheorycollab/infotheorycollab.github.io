import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.StableSearch
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.StablePrimitive
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open Render
namespace UpperCut

def unpack (n : ℕ) : Witness := (Encodable.decode n : Option Witness).getD default

theorem trial_prim : PrimrecPred (fun x : Query × Witness => good x.1 x.2) := by
  have hg : Primrec (fun x : Query × Witness => x.1.1) := Primrec.fst.comp Primrec.fst
  have hp : Primrec (fun x : Query × Witness => x.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hq : Primrec (fun x : Query × Witness => x.1.2.2+1) :=
    Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hd : Primrec (fun x : Query × Witness => (x.1.1,x.2)) := hg.pair Primrec.snd
  have ht := p_time.comp hd
  exact (p_valid.comp hd).and (Primrec.nat_lt.comp
    (CertRec.power.comp (Primrec.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (p_count.comp hg) ht) hq))
    (Primrec.nat_mul.comp (CertRec.power.comp (Primrec.const 2) (Primrec.nat_mul.comp hp ht))
      (CertRec.power.comp (p_size.comp hd) hq)))

/-- The strict upper cut uses only natural powers, without any
assumption about computability of the limiting rate. -/
theorem upper_re : REPred (fun x : Query => rate x.1 < (x.2.1:ℝ)/(x.2.2+1:ℝ)) := by
  have hp : Primrec unpack := Primrec.option_getD_default.comp Primrec.decode
  have h : PrimrecPred (fun x : Query × ℕ => good x.1 (unpack x.2)) :=
    trial_prim.comp (Primrec.fst.pair (hp.comp Primrec.snd))
  apply (re_exists_nat h.computablePred.to_re).of_eq
  rintro ⟨g,p,q⟩
  refine Iff.trans ?_ (trial_iff g p q)
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨_,hm⟩
  rintro ⟨w,hw⟩
  exact ⟨Encodable.encode w,by rw [unpack,Encodable.encodek]; exact hw⟩

end UpperCut

open Lean in
run_cmd do
  for n in #[``UpperCut.trial_prim, ``UpperCut.upper_re] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
