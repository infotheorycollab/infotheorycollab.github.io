import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.DagSystem
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertRecCount
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α] (g : Graph)

def live (u v : ℕ) := u < v ∧ edge g u v

def tally (P : ℕ → ℕ → Prop) :=
  ∑ u ∈ range (vertices g), ∑ v ∈ range (vertices g),
    if live g u v then (if P u v then 1 else 0) else 0

def count := tally g (fun _ _ => True)

def slot (u v : ℕ) := sources g + tally g (fun a b => a < u ∨ a = u ∧ b < v)

open Dag

lemma tally_eq (P : ℕ → ℕ → Prop) :
    tally g P = ∑ a : Arc (net g),
      if P (tail (net g) a).val (tip (net g) a).val then 1 else 0 := by
  let V := vertices g
  let f (a : Fin V ×ₗ Fin V) := if P (ofLex a).1.val (ofLex a).2.val then 1 else 0
  change tally g P = ∑ a : Arc (net g), f a.val
  rw [← (active (net g)).sum_subtype (p := (· ∈ active (net g))) (by simp) f,
    active,sum_filter,← Equiv.sum_comp (toLex : Fin V × Fin V ≃ Fin V ×ₗ Fin V),
    Fintype.sum_prod_type,tally,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  apply if_congr _ rfl rfl
  change (i.val < j.val ∧ edge g i.val j.val) ↔
    (i.val < j.val ∧ decide (edge g i.val j.val) = true)
  simp only [decide_eq_true_eq]

lemma count_eq : count g = (active (net g)).card := by
  simp [count,tally_eq,Arc]

lemma slot_eq (a : Arc (net g)) :
    slot g (tail (net g) a).val (tip (net g) a).val = (e (net g) a).val := by
  let L := ((active (net g)).orderIsoOfFin rfl).symm
  rw [slot,tally_eq]
  change sources g + _ = sources g + (L a).val
  congr 1
  calc
    _ = ∑ b : Arc (net g), if L b < L a then 1 else 0 := by
      refine sum_congr rfl fun b _ => ?_
      have he : ( (tail (net g) b).val < (tail (net g) a).val ∨
          (tail (net g) b).val = (tail (net g) a).val ∧
          (tip (net g) b).val < (tip (net g) a).val ) ↔ L b < L a := by
        rw [L.lt_iff_lt]
        change _ ↔ b.val < a.val
        simp only [Prod.Lex.lt_iff,tail,tip,Fin.lt_def,Fin.ext_iff]
      split_ifs <;> simp_all only [not_true_eq_false,iff_false,iff_true] <;> tauto
    _ = ∑ i, if i < L a then 1 else 0 :=
      Equiv.sum_comp L.toEquiv (fun i => if i < L a then 1 else 0)
    _ = (L a).val := by
      rw [← sum_filter]
      simp [show (univ.filter (fun i => i < L a)) = Iio (L a) by ext; simp]

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.tally_eq, ``Screening.count_eq, ``Screening.slot_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
