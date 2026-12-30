import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetEnum
import Mathlib.Data.List.Sort
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
open Cert InfoTheory.Problems.NetworkCodingCapacityDecidability
open CertRec CertIso
open scoped Classical
variable {X Y A B : Type}

variable [DecidableEq A]
def levels (xs : List A) (depth : A → ℕ) :=
  ((List.range 16).flatMap (fun n => xs.filter (fun a => decide (depth a = n)))).dedup

lemma levels_enum {xs : List A} {f : X → A} (h : Enum f xs) (depth : A → ℕ)
    (hmax : ∀ x, depth (f x) < 16) : Enum f (levels xs depth) := by
  refine ⟨h.inj,fun a => ?_⟩
  simp only [levels,List.mem_dedup,List.mem_flatMap,List.mem_filter,decide_eq_true_eq,List.mem_range]
  constructor
  · exact fun ⟨_,_,ha,_⟩ => (h.mem _).mp ha
  rintro ⟨x,rfl⟩
  exact ⟨_,hmax x,h.at_mem x,rfl⟩

lemma level_order (xs : List A) (depth : A → ℕ) :
    (levels xs depth).Pairwise (fun a b => depth a ≤ depth b) := by
  apply List.Pairwise.sublist (List.dedup_sublist _)
  apply List.pairwise_flatMap.mpr
  constructor
  · intro n _
    apply List.pairwise_of_forall_mem_list
    intro a ha b hb
    rw [of_decide_eq_true (List.mem_filter.mp ha).2,of_decide_eq_true (List.mem_filter.mp hb).2]
  apply List.pairwise_lt_range.imp
  intro i j hij a ha b hb
  rw [of_decide_eq_true (List.mem_filter.mp ha).2,of_decide_eq_true (List.mem_filter.mp hb).2]
  exact hij.le

lemma earlier {xs : List A} {depth : A → ℕ} {a b : A} (ha : a ∈ levels xs depth)
    (hb : b ∈ levels xs depth) (hlt : depth a < depth b) :
    (levels xs depth).idxOf a < (levels xs depth).idxOf b := by
  let l := levels xs depth
  have hi : l.idxOf a < l.length := List.idxOf_lt_length_of_mem ha
  have hj : l.idxOf b < l.length := List.idxOf_lt_length_of_mem hb
  rcases lt_trichotomy (l.idxOf a) (l.idxOf b) with h|h|h
  · exact h
  · exact False.elim (hlt.ne (congrArg depth ((List.idxOf_inj ha).mp h)))
  have he := List.pairwise_iff_getElem.mp (level_order xs depth) _ _ hj hi h
  have e : depth (l.get ⟨_,hj⟩) ≤ depth (l.get ⟨_,hi⟩) := he
  rw [List.idxOf_get,List.idxOf_get] at e
  exact False.elim (hlt.not_ge e)

open Lean in
run_cmd do
  for n in #[``levels, ``levels_enum, ``level_order, ``earlier] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end
