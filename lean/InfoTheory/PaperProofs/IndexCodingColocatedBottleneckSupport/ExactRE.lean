import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ExactSearch
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertRecMain
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
variable {V K t M b k m : ℕ} {N : MultiSourceDAG V K}
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertRec
open InfoTheory.PaperProofs.StrictLinearIipUndecidability

theorem prim_decodes : PrimrecPred decodes := by
  unfold decodes
  apply allLt (prim_vertices.comp Primrec.fst)
  apply allLt (prim_sources.comp (Primrec.fst.comp Primrec.fst))
  have h : Primrec (fun z : (Data × ℕ) × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
  apply implies (prim_demand.comp ((Primrec.fst.comp h).pair
    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))
  apply allLt (prim_count.comp h)
  apply allLt (prim_count.comp (h.comp Primrec.fst))
  exact implies (pv (h.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd
    (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
    (ps (h.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))

def trialExact (x : Query) (w : Table) :=
  0 < x.2.2 ∧ Nonlocal (net x.1) ∧ goodExact x.1 x.2.1 x.2.2 w

theorem prim_trialExact : PrimrecPred (fun z : Query × Table => trialExact z.1 z.2) := by
  have hd : Primrec (fun z : Query × Table => (z.1.1,z.2)) :=
    (Primrec.fst.comp Primrec.fst).pair Primrec.snd
  have hp : Primrec (fun z : Query × Table => z.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hq : Primrec (fun z : Query × Table => z.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have ht : PrimrecPred exactTable :=
    prim_distinct.and ((prim_sparse.and prim_localRule).and prim_decodes)
  exact (Primrec.nat_lt.comp (Primrec.const 0) hq).and
    ((prim_nonlocal.comp (Primrec.fst.comp Primrec.fst)).and
      ((ht.comp hd).and (Primrec.nat_lt.comp
        (power.comp (Primrec.const 2) (Primrec.nat_mul.comp hp (prim_block.comp hd)))
        (power.comp (prim_alphabet.comp hd) hq))))

theorem zero_lower_re : REPred (fun x : Query => 0 < x.2.2 ∧
    Nonlocal (net x.1) ∧ (x.2.1:ℝ)/x.2.2 < dagZeroErrorCapacity (net x.1)) := by
  have h : PrimrecPred (fun x : Query × ℕ => trialExact x.1 (unpack x.2)) :=
    prim_trialExact.comp (Primrec.fst.pair (prim_unpack.comp Primrec.snd))
  apply (re_exists_nat h.computablePred.to_re).of_eq
  intro x
  constructor
  · rintro ⟨n,hq,hg,hw⟩
    exact ⟨hq,hg,(search_iff hg hq).mp ⟨_,hw⟩⟩
  rintro ⟨hq,hg,hc⟩
  obtain ⟨w,hw⟩ := (search_iff hg hq).mpr hc
  exact ⟨Encodable.encode w,hq,hg,by rw [unpack,Encodable.encodek]; exact hw⟩

open Lean in
run_cmd do
  for n in #[``prim_decodes, ``trialExact, ``prim_trialExact, ``zero_lower_re] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
