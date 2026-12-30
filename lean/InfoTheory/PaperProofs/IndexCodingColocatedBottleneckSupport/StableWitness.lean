import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.StableTable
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

theorem encode (g : Digraph) (t m : ℕ) (a : Fin (m+1) → TupleOf (count g) (t+1))
    (ha : Function.Injective a) (hs : ∀ k i j, Side (inst g) k (a i) (a j) → a i k = a j k) :
    ∃ w, valid (g,w) ∧ time (g,w) = t+1 ∧ size (g,w) = m+1 := by
  let f := fun i k => ((alphabet (t+1)).symm (a i k)).val
  let w : Witness := (t,m,List.ofFn fun i => List.ofFn (f i))
  have he (i : Fin (m+1)) (k : Fin (count g)) : row (g,w) i k = a i k := by
    have hread : read (g,w) i k = f i k := by
      unfold read w
      change ((List.ofFn fun i => List.ofFn (f i)).getD i.val []).getD k.val 0 % 2^(t+1) = _
      rw [CertRec.get_ofFn, CertRec.get_ofFn, Nat.mod_eq_of_lt
        ((alphabet (t+1)).symm (a i k)).isLt]
    exact (alphabet (t+1)).apply_eq_iff_eq_symm_apply.mpr (Fin.ext hread)
  have hr (i j : Fin (m+1)) (k : Fin (count g)) :
      same (g,w) i j k ↔ a i k = a j k := by rw [same_iff (g,w) i j k,he,he]; rfl
  refine ⟨w,?_,rfl,rfl⟩
  intro i hi j hj
  constructor
  · intro h
    exact congrArg Fin.val (ha (show a ⟨i,hi⟩ = a ⟨j,hj⟩ from
      funext fun k => (hr _ _ k).mp (h k k.isLt)))
  intro k hk h
  exact (hr ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩).mpr
    (hs _ _ _ fun l hl => (hr _ _ l).mp (h l l.isLt ((link_iff g _ l).mpr hl)))

theorem complete (g : Digraph) (t : ℕ) (ht : 0 < t) :
    ∃ w, valid (g,w) ∧ time (g,w) = t ∧ size (g,w) = alpha (inst g) t := by
  cases t with
  | zero => omega
  | succ t =>
    let S := maximumSet (inst g) (Word (t+1))
    have hp : 0 < S.card := independence_pos _ _
    let e := (Fintype.equivFinOfCardEq (show Fintype.card S = S.card-1+1 by
      rw [Fintype.card_coe];omega)).symm
    exact encode g t (S.card-1) (fun i => (e i).val)
      (Subtype.val_injective.comp e.injective)
      (fun k i j => maximum_stable (inst g) (Word (t+1)) k _ (e i).property _ (e j).property)
      |>.imp fun w hw => ⟨hw.1,hw.2.1,hw.2.2.trans (Nat.sub_add_cancel hp)⟩

end UpperCut

open Lean in
run_cmd do
  for n in #[``UpperCut.encode, ``UpperCut.complete] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
