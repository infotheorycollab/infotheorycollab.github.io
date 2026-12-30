import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Average
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Prod
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Real
variable {α β : Type} [Fintype α] [Fintype β]

theorem avg_equiv (e : α ≃ β) (f : β → ℝ) : avg (fun x => f (e x)) = avg f := by
  rw [avg,avg,Fintype.card_congr e,e.sum_comp]

theorem avg_pair (f : α × β → ℝ) :
    avg f = avg (fun i => avg (fun j => f (i,j))) := by
  unfold avg
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_assoc,← sum_mul]

theorem avg_one [DecidableEq α] (i : α) (f : Fin 2 → ℝ) :
    avg (fun a : α → Fin 2 => f (a i)) = avg f := by
  let e := Equiv.funSplitAt i (Fin 2)
  let F := fun p : Fin 2 × ({j // j ≠ i} → Fin 2) => f p.1
  change avg (fun a => F (e a)) = _
  rw [avg_equiv,avg_pair]
  exact avg_congr fun x => avg_const (α := {k : α // k ≠ i} → Fin 2) (f x)

theorem avg_two [DecidableEq α] {i j : α} (h : j ≠ i) (f : Fin 2 → Fin 2 → ℝ) :
    avg (fun a : α → Fin 2 => f (a i) (a j)) = avg (fun x => avg (f x)) := by
  let e := Equiv.funSplitAt i (Fin 2)
  let F := fun p : Fin 2 × ({j // j ≠ i} → Fin 2) => f p.1 (p.2 ⟨j,h⟩)
  change avg (fun a => F (e a)) = _
  rw [avg_equiv,avg_pair]
  exact avg_congr fun x => avg_one (α := {k : α // k ≠ i}) ⟨j,h⟩ (f x)

open Lean in
run_cmd do
  for n in #[``avg_equiv, ``avg_pair, ``avg_one, ``avg_two] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
