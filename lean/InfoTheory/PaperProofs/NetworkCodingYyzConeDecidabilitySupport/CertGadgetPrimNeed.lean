import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetNeed
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
open Cert InfoTheory.Problems.NetworkCodingCapacityDecidability
open CertRec CertIso Gadget
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Problems.LinearInformationInequalityDecidability
open Finset
open scoped Classical
variable {X Y A B : Type}

lemma prim_symbols : Primrec₂ symbols := by
  have p : PrimrecRel (fun i a : ℕ => a.testBit i = true) :=
    Primrec.eq.comp (bit.comp Primrec.snd Primrec.fst) (Primrec.const true)
  exact (Primrec.list_map (p.listFilter.comp (Primrec.list_range.comp Primrec.fst) Primrec.snd)
    (prim_letter.comp Primrec.snd).to₂).to₂.of_eq fun n a => by simp [symbols]

lemma prim_needs : Primrec₂ needs := by
  have k : Primrec (fun z : ℕ × Tag => z.2.1) := Primrec.fst.comp Primrec.snd
  have p : Primrec (fun z : ℕ × Tag => z.2.2) := Primrec.snd.comp Primrec.snd
  have a := Primrec.fst.comp p
  have i := Primrec.snd.comp p
  have m := prim_symbols.comp Primrec.fst a
  have f := prim_top.comp (Primrec.fst (β := Tag))
  have b := prim_sourceTag.comp a
  let test := fun t : ℕ => Primrec.eq.comp k (Primrec.const t)
  have l : Primrec (fun z : ℕ × Tag => [sourceTag z.2.2.1,mark 3 z.2.2,mark 4 z.2.2]) :=
    Primrec.list_cons.comp b (Primrec.list_cons.comp ((prim_mark 3).comp p)
      (Primrec.list_cons.comp ((prim_mark 4).comp p) (Primrec.const [])))
  have r : Primrec (fun z : ℕ × Tag => [mark 3 z.2.2,letter z.2.2.2,mark 5 z.2.2]) :=
    Primrec.list_cons.comp ((prim_mark 3).comp p) (Primrec.list_cons.comp (prim_letter.comp i)
      (Primrec.list_cons.comp ((prim_mark 5).comp p) (Primrec.const [])))
  exact (Primrec.ite (test 3) (Primrec.list_cons.comp b m)
    (Primrec.ite (test 5) (prim_symbols.comp Primrec.fst
      (prim_join Primrec.fst (p2.comp i) a))
    (Primrec.ite (test 6) (prim_symbols.comp Primrec.fst f)
    (Primrec.ite (test 7) (Primrec.list_cons.comp ((prim_partTag 2).comp a) m)
    (Primrec.ite (test 8) l (Primrec.ite (test 9) r
      (Primrec.list_cons.comp (prim_sourceTag.comp f) (Primrec.const [])))))))).to₂

lemma prim_target : Primrec₂ targetKey :=
  (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 9))
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (prim_top.comp Primrec.fst)).to₂

open Lean in
run_cmd do
  for n in #[``prim_symbols, ``prim_needs, ``prim_target] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end
