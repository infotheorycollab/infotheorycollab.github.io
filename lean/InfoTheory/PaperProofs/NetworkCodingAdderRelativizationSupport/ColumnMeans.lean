import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Column
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Real
variable {α β : Type} [Fintype α] [Fintype β]

theorem avg_first {x u : α} (h : u ≠ x) :
    avg (fun c : Column α β => matchBit (c.1 x) (c.1 u)) = 1/2 := by
  rw [avg_pair]
  simp only [avg_const]
  exact (avg_two h matchBit).trans avg_match

theorem avg_second {y v : β} (h : v ≠ y) :
    avg (fun c : Column α β => matchBit (c.2 y) (c.2 v)) = 1/2 := by
  rw [avg_pair]
  simp only [avg_const]
  exact (avg_two h matchBit).trans avg_match

theorem avg_joint {x u : α} {y v : β} (h : u ≠ x) (k : v ≠ y) (γ : ℝ) :
    avg (fun c : Column α β => tilt γ (c.1 x) (c.2 y) (c.1 u) (c.2 v)) =
      (2:ℝ)^(γ-3/2) := by
  rw [avg_pair]
  let F := fun i j => avg (fun b : β → Fin 2 => tilt γ i (b y) j (b v))
  apply (avg_two h F).trans
  rw [← avg_tilt]
  apply avg_congr
  intro i
  apply avg_congr
  exact fun j => avg_two k (fun a b => tilt γ i a j b)

theorem avg_signed (x : α) (y : β) (γ : ℝ) :
    avg (fun c : Column α β => tailFactor γ (c.1 x) (c.2 y)) ≤ exp (-2*γ^2) := by
  rw [avg_pair]
  let F := fun i => avg (fun b : β → Fin 2 => tailFactor γ i (b y))
  apply le_trans _ (avg_tail γ)
  apply le_of_eq
  apply (avg_one x F).trans
  exact avg_congr fun i => avg_one y (tailFactor γ i)

open Lean in
run_cmd do
  for n in #[``avg_first, ``avg_second, ``avg_joint, ``avg_signed] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
