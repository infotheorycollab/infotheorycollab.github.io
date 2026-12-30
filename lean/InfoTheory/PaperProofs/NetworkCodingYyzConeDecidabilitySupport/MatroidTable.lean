import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Minimum
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetPromise
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetPrimitive
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.RowTable
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability CertGadget Finset CertRec
open InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped Classical
namespace NaturalMatroid
variable {α : Type} [Primcodable α]

abbrev Code := RationalEntropyCode
def entry (v : Code) (m : ℕ) := (v.1.atMask m).1 - (v.1.atMask m).2
def size (v : Code) (i : ℕ) := entry v (2^i)
def copiesOf (v : Code) :=
  (Enum.cross (List.range v.1.arity) (fun i => List.range (size v i))).dedup

def owner (v : Code) (i : ℕ) := ((copiesOf v).getD i (0,0)).1

def penalty (v : Code) (x a : ℕ) :=
  ∑ j ∈ range (copiesOf v).length,
    if x.testBit j = true ∧ a.testBit (owner v j) = false then 1 else 0

def rank (v : Code) (x : ℕ) :=
  minimum (2^v.1.arity) (fun a => entry v a + penalty v x a)

def table (v : Code) : Code :=
  (IneqCode.table ((copiesOf v).length - 1) (fun x => (rank v x,0)),0)

lemma prim_entry : Primrec₂ entry := by
  have h : Primrec (fun z : Code × ℕ => z.1.1.atMask z.2) :=
    IneqCode.prim_atMask.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact (Primrec.nat_sub.comp (Primrec.fst.comp h) (Primrec.snd.comp h)).to₂

lemma prim_copies : Primrec copiesOf :=
  prim_dedup.comp (prim_cross (Primrec.list_range.comp (IneqCode.prim_arity.comp Primrec.fst))
    (Primrec.list_range.comp (prim_entry.comp Primrec.fst (p2.comp Primrec.snd))).to₂)

lemma prim_owner : Primrec₂ owner :=
  (Primrec.fst.comp ((Primrec.list_getD (0,0)).comp
    (prim_copies.comp Primrec.fst) Primrec.snd)).to₂

lemma prim_penalty {v : α → Code} {x a : α → ℕ}
    (hv : Primrec v) (hx : Primrec x) (ha : Primrec a) :
    Primrec (fun y => penalty (v y) (x y) (a y)) := by
  unfold penalty
  apply Screening.prSum (Primrec.list_length.comp (prim_copies.comp hv))
  unfold Primrec₂
  exact Primrec.ite ((Primrec.eq.comp (Cutoff.prim_bit.comp
    (hx.comp Primrec.fst) Primrec.snd) (Primrec.const true)).and
    (Primrec.eq.comp (Cutoff.prim_bit.comp (ha.comp Primrec.fst)
      (prim_owner.comp (hv.comp Primrec.fst) Primrec.snd)) (Primrec.const false)))
      (Primrec.const 1) (Primrec.const 0)

lemma prim_rank : Primrec₂ rank := by
  unfold Primrec₂ rank
  apply prim_minimum (p2.comp (IneqCode.prim_arity.comp (Primrec.fst.comp Primrec.fst)))
  unfold Primrec₂
  have hv : Primrec (fun z : (Code × ℕ) × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
  exact Primrec.nat_add.comp (prim_entry.comp hv Primrec.snd)
    (prim_penalty hv (Primrec.snd.comp Primrec.fst) Primrec.snd)

theorem prim_table : Primrec table :=
  (IneqCode.prim_table (α:=Code)
    (Primrec.nat_sub.comp (Primrec.list_length.comp prim_copies) (Primrec.const 1))
    ((prim_rank.comp Primrec.fst Primrec.snd).pair (Primrec.const 0)).to₂).pair (Primrec.const 0)

end NaturalMatroid

open Lean in
run_cmd do
  for n in #[``NaturalMatroid.prim_copies, ``NaturalMatroid.prim_rank, ``NaturalMatroid.prim_table] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
