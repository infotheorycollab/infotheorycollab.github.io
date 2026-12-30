import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetPromise
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SharedBits
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.WeakComparison
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability CertGadget Finset Gadget CertRec
open InfoTheory.Problems.LinearInformationInequalityDecidability
namespace Algorithm
abbrev Code := RationalEntropyCode

def valid (v : Code) := IsPolymatroid v.1.arity v.1.vector

/- Uniform version of the CertGadget test, including the one-variable case. -/
lemma valid_iff (v : RationalEntropyCode) :
    valid v ↔
      (v.1.atMask 0).1 = (v.1.atMask 0).2 ∧
      ∀ a < 2^v.1.arity, ∀ b < 2^v.1.arity, inequalities v.1 a b := by
  have he : realRank (q v) ∅ = 0 ↔ (v.1.atMask 0).1 = (v.1.atMask 0).2 := by
    simp [realRank,q,bits_empty,SignedCode.value,sub_eq_zero]
  rw [valid,← real_q,IsPolymatroid,he]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hm,hs⟩ a ha b hb
    have k := (rank_iff v (maskSubset _ a) (maskSubset _ b)).mpr
      ⟨hm _ _ subset_union_left,hs _ _⟩
    rwa [bits_mask ha,bits_mask hb] at k
  intro h
  have k (A B : Finset (Fin v.1.arity)) :=
    (rank_iff v A B).mp (h _ (bits_lt A) _ (bits_lt B))
  exact ⟨fun A B h => by simpa [union_eq_right.mpr h] using (k A B).1,fun A B => (k A B).2⟩

theorem prim_valid : PrimrecPred valid := by
  have hn : Primrec (fun v : RationalEntropyCode => v.1.arity) :=
    IneqCode.prim_arity.comp Primrec.fst
  have hz : Primrec (fun v : RationalEntropyCode => v.1.atMask 0) :=
    IneqCode.prim_atMask.comp Primrec.fst (Primrec.const 0)
  refine PrimrecPred.of_eq ?_ fun v => (valid_iff v).symm
  apply PrimrecPred.and (Primrec.eq.comp (Primrec.fst.comp hz) (Primrec.snd.comp hz))
  apply allLt (p2.comp hn)
  apply allLt ((p2.comp hn).comp Primrec.fst)
  exact prim_inequalities (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp Primrec.fst) Primrec.snd


lemma small_valid (v : Code) (hv : valid v) (hn : ¬ 2 ≤ v.1.arity) : AMEM v := by
  apply (AMEM_iff_numerator v).mpr
  have he : v.1.vector = v.1.vector univ • bitRay univ := by
    funext A
    rcases A.eq_empty_or_nonempty with h|h
    · simp [h,show v.1.vector ∅ = 0 from hv.1,bitRay]
    have ha : A = univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ,Fintype.card_fin]
      have := card_pos.mpr h
      omega)
    simp [bitRay,h,ha,show (univ : Finset (Fin v.1.arity)).Nonempty from ha ▸ h]
  rw [he]
  exact almostEntropic_smul (entropic_almostEntropic (r_mem_entropic univ))
    (Known.polymatroid_nonneg hv _)

end Algorithm

open Lean in
run_cmd do
  for n in #[``Algorithm.prim_valid, ``Algorithm.small_valid] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
