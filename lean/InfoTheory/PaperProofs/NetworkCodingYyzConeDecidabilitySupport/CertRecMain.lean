import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertRecCoverage
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertRec
open Cert InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open scoped Classical
variable {α β : Type} [Primcodable α] [Primcodable β]

abbrev Query := Graph × ℕ × ℕ

def test (x : Query) (w : Table) :=
  0 < x.2.2 ∧ Nonlocal (net x.1) ∧ Good x.1 x.2.1 x.2.2 w

theorem prim_test : PrimrecPred (fun z : Query × Table => test z.1 z.2) := by
  have hd : Primrec (fun z : Query × Table => (z.1.1,z.2)) :=
    (Primrec.fst.comp Primrec.fst).pair Primrec.snd
  have hp : Primrec (fun z : Query × Table => z.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hq : Primrec (fun z : Query × Table => z.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact (Primrec.nat_lt.comp (Primrec.const 0) hq).and
    ((prim_nonlocal.comp (Primrec.fst.comp Primrec.fst)).and
    ((prim_distinct.comp hd).and (((prim_sparse.comp hd).and (prim_localRule.comp hd)).and
      (prim_passes hd hp hq))))

def unpack (n : ℕ) : Table := (Encodable.decode n : Option Table).getD default

theorem prim_unpack : Primrec unpack := Primrec.option_getD_default.comp Primrec.decode

theorem test_iff (x : Query) :
    (∃ n, test x (unpack n)) ↔ 0 < x.2.2 ∧ Nonlocal (net x.1) ∧
      (x.2.1:ℝ)/x.2.2 < dagAsympCapacity (net x.1) := by
  constructor
  · rintro ⟨n,hq,hg,h⟩
    exact ⟨hq,hg,(lower _ hg _ _ hq).mpr ((good_iff _ _ _).mp ⟨_,h⟩)⟩
  rintro ⟨hq,hg,h⟩
  obtain ⟨w,hw⟩ := (good_iff _ _ _).mpr ((lower _ hg _ _ hq).mp h)
  exact ⟨Encodable.encode w,hq,hg,by rw [unpack,Encodable.encodek]; exact hw⟩

theorem lower_re : REPred (fun x : Graph × ℕ × ℕ => 0 < x.2.2 ∧
    Nonlocal (net x.1) ∧ (x.2.1:ℝ)/x.2.2 < dagAsympCapacity (net x.1)) := by
  have h : PrimrecPred (fun x : Query × ℕ => test x.1 (unpack x.2)) :=
    prim_test.comp (Primrec.fst.pair (prim_unpack.comp Primrec.snd))
  exact (re_exists_nat h.computablePred.to_re).of_eq test_iff

open Lean in
run_cmd do
  for n in #[``Query, ``test, ``prim_test, ``unpack, ``prim_unpack, ``test_iff, ``lower_re] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertRec
end
