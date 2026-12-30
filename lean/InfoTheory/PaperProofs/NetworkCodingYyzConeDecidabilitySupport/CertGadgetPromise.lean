import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetBitOps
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

def below (a b : SignedCode) := a.1 + b.2 ≤ b.1 + a.2

lemma below_iff (a b : SignedCode) : below a b ↔ (a.value : ℝ) ≤ b.value := by
  rw [show ((a.value : ℝ) ≤ (b.value : ℝ)) ↔ a.value ≤ b.value by exact_mod_cast Iff.rfl]
  unfold below SignedCode.value
  omega

def inequalities (c : IneqCode) (a b : ℕ) :=
  let u := c.atMask (join c.arity a b)
  let i := c.atMask (meet c.arity a b)
  below (c.atMask a) u ∧ below (u.add i) ((c.atMask a).add (c.atMask b))

lemma rank_iff (v : RationalEntropyCode) (A B : Finset (Fin v.1.arity)) :
    inequalities v.1 (bits A) (bits B) ↔
    realRank (q v) A ≤ realRank (q v) (A ∪ B) ∧
      realRank (q v) (A ∪ B) + realRank (q v) (A ∩ B) ≤
      realRank (q v) A + realRank (q v) B := by
  simp [inequalities,below_iff,realRank,q,bits_union,bits_inter]

lemma promise_iff (v : RationalEntropyCode) :
    promise v ↔ 2 ≤ v.1.arity ∧
      (v.1.atMask 0).1 = (v.1.atMask 0).2 ∧
      ∀ a < 2^v.1.arity, ∀ b < 2^v.1.arity, inequalities v.1 a b := by
  have he : realRank (q v) ∅ = 0 ↔ (v.1.atMask 0).1 = (v.1.atMask 0).2 := by
    simp [realRank,q,bits_empty,SignedCode.value,sub_eq_zero]
  rw [promise,IsPolymatroid,he]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hm,hs⟩ a ha b hb
    have k := (rank_iff v (maskSubset _ a) (maskSubset _ b)).mpr
      ⟨hm _ _ subset_union_left,hs _ _⟩
    rwa [bits_mask ha,bits_mask hb] at k
  intro h
  have k (A B : Finset (Fin v.1.arity)) :=
    (rank_iff v A B).mp (h _ (bits_lt A) _ (bits_lt B))
  exact ⟨fun A B h => by simpa [union_eq_right.mpr h] using (k A B).1,fun A B => (k A B).2⟩

variable [Primcodable X]
lemma prim_below {a b : X → SignedCode} (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun x => below (a x) (b x) :=
  Primrec.nat_le.comp (Primrec.nat_add.comp (Primrec.fst.comp ha) (Primrec.snd.comp hb))
    (Primrec.nat_add.comp (Primrec.fst.comp hb) (Primrec.snd.comp ha))

lemma prim_inequalities {c : X → IneqCode} {a b : X → ℕ}
    (hc : Primrec c) (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun x => inequalities (c x) (a x) (b x) := by
  have hn := IneqCode.prim_arity.comp hc
  have u := IneqCode.prim_atMask.comp hc (prim_join hn ha hb)
  have i := IneqCode.prim_atMask.comp hc (prim_meet hn ha hb)
  have r := IneqCode.prim_atMask.comp hc ha
  exact (prim_below r u).and (prim_below (SignedCode.prim_add.comp u i)
    (SignedCode.prim_add.comp r (IneqCode.prim_atMask.comp hc hb)))

theorem prim_promise : PrimrecPred promise := by
  have hn : Primrec (fun v : RationalEntropyCode => v.1.arity) :=
    IneqCode.prim_arity.comp Primrec.fst
  have hz : Primrec (fun v : RationalEntropyCode => v.1.atMask 0) :=
    IneqCode.prim_atMask.comp Primrec.fst (Primrec.const 0)
  refine PrimrecPred.of_eq ?_ fun v => (promise_iff v).symm
  apply PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 2) hn)
  apply PrimrecPred.and (Primrec.eq.comp (Primrec.fst.comp hz) (Primrec.snd.comp hz))
  apply allLt (p2.comp hn)
  apply allLt ((p2.comp hn).comp Primrec.fst)
  exact prim_inequalities (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp Primrec.fst) Primrec.snd

open Lean in
run_cmd do
  for n in #[``below, ``below_iff, ``inequalities, ``rank_iff, ``promise_iff, ``prim_below, ``prim_inequalities, ``prim_promise] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end
