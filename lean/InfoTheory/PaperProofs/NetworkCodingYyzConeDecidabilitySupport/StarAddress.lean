import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.StarGraph
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Dag CertRec Screening Finset StrictLinearIipUndecidability
namespace Star
variable (n : ℕ)


open InfoTheory.Problems.LinearInformationInequalityDecidability

def used (m j : ℕ) :=
  ∃ i < n, m.testBit i = true ∧ slot (graph n) 0 (i+1) = j

def pick (m : ℕ) := ((address (width (graph n))).symm (bitset _ (used n m))).val

lemma selected (m : ℕ) :
    bitset (width (graph n)) (used n m) = (maskSubset n m).image (edgeAt n) := by
  ext j
  rw [mem_bitset,mem_image]
  constructor
  · rintro ⟨i,hi,hb,hj⟩
    exact ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,hb⟩,
      Fin.ext ((position n ⟨i,hi⟩).symm.trans hj)⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨i,i.isLt,(mem_filter.mp hi).2,position n i⟩

lemma prim_pick : Primrec₂ pick := by
  unfold Primrec₂ pick
  apply prim_address (prim_width.comp (prim_graph.comp Primrec.fst))
  apply someLt (Primrec.fst.comp Primrec.fst)
  let X := ((ℕ × ℕ) × ℕ) × ℕ
  have ha : Primrec (fun z : X => z.1.1) := Primrec.fst.comp Primrec.fst
  exact (Primrec.eq.comp (Cutoff.prim_bit.comp (Primrec.snd.comp ha) Primrec.snd)
    (Primrec.const true)).and
    (Primrec.eq.comp (prim_slot (prim_graph.comp (Primrec.fst.comp ha)) (Primrec.const 0)
      (Primrec.succ.comp Primrec.snd)) (Primrec.snd.comp Primrec.fst))

def extract (a : ℕ) (p : Point) : Point :=
  (IneqCode.table a (fun m => p.1.atMask (pick (a+1) m)),p.2)

lemma prim_extract : Primrec₂ extract := by
  unfold Primrec₂ extract
  refine Primrec.pair (IneqCode.prim_table (α:=ℕ × Point) Primrec.fst ?_)
    (Primrec.snd.comp Primrec.snd)
  exact (IneqCode.prim_atMask.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    (prim_pick.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).to₂

end Star

open Lean in
run_cmd do
  for n in #[``Star.selected, ``Star.prim_pick, ``Star.prim_extract] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
