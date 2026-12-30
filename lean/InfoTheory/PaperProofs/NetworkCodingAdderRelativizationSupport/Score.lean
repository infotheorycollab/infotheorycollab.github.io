import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.ColumnMeans
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Adder
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Real
variable {α β : Type} [Fintype α] [Fintype β]

abbrev Book (t : ℕ) (α β : Type) := Fin t → Column α β
variable {t : ℕ}

def first (w : Book t α β) (x : α) : Bits t := fun i => (w i).1 x
def second (w : Book t α β) (y : β) : Bits t := fun i => (w i).2 y

def tailCost (γ : ℝ) (w : Book t α β) (x : α) (y : β) :=
  ∏ i, tailFactor γ ((w i).1 x) ((w i).2 y)

def costA (w : Book t α β) (x u : α) :=
  ∏ i, matchBit ((w i).1 x) ((w i).1 u)

def costB (w : Book t α β) (y v : β) :=
  ∏ i, matchBit ((w i).2 y) ((w i).2 v)

def costAB (γ : ℝ) (w : Book t α β) (x : α) (y : β) (u : α) (v : β) :=
  ∏ i, tilt γ ((w i).1 x) ((w i).2 y) ((w i).1 u) ((w i).2 v)

def score (γ : ℝ) (w : Book t α β) (p : α × β) :=
  tailCost γ w p.1 p.2 +
    (∑ u ∈ univ.erase p.1, costA w p.1 u) +
    (∑ v ∈ univ.erase p.2, costB w p.2 v) +
    ∑ u ∈ univ.erase p.1, ∑ v ∈ univ.erase p.2, costAB γ w p.1 p.2 u v

theorem costA_nonneg (w : Book t α β) (x u : α) : 0 ≤ costA w x u :=
  prod_nonneg fun _ _ => by unfold matchBit; split <;> norm_num

theorem costB_nonneg (w : Book t α β) (y v : β) : 0 ≤ costB w y v :=
  prod_nonneg fun _ _ => by unfold matchBit; split <;> norm_num

theorem costAB_nonneg (γ : ℝ) (w : Book t α β) (x : α) (y : β) (u : α) (v : β) :
    0 ≤ costAB γ w x y u v :=
  prod_nonneg fun _ _ => by unfold tilt; split <;> positivity

theorem tail_nonneg (γ : ℝ) (w : Book t α β) (x : α) (y : β) :
    0 ≤ tailCost γ w x y :=
  prod_nonneg fun _ _ => (exp_pos _).le

open Lean in
run_cmd do
  for n in #[``Book, ``first, ``second, ``tailCost, ``costA, ``costB, ``costAB, ``score, ``costA_nonneg, ``costB_nonneg, ``costAB_nonneg, ``tail_nonneg] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
