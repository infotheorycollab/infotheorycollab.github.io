import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Rectangle
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LogMean
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Dialogue
variable {X Y L K : Type} [Fintype X] [Fintype Y] [Fintype K] {u : List Bool}

/-- Actual branch choices, including the common description at each end. -/
def traceWord : {s : List Bool} → Dialogue X Y L s → X → Y → List ℕ
  | _,.endAt _,_,_ => []
  | _,.left f k,x,y => (f x).val :: traceWord (k (f x)) x y
  | _,.right f k,x,y => (f y).val :: traceWord (k (f y)) x y

variable (c : Dialogue X Y L u) (p : ProbDist X) (g : X → K)

def cell (a : X → ℝ) (x : X) (y : Y) :=
  ∑ z, if traceWord c z y = traceWord c x y then p.pmf z * a z else 0

theorem cell_left {n : ℕ} (f : X → Fin n) (k : Fin n → Dialogue X Y L u)
    (a : X → ℝ) (x : X) (y : Y) :
    cell (.left f k) p a x y =
      (p.map f).pmf (f x) * cell (k (f x)) (Observe.posterior p f (f x)) a x y := by
  unfold cell
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : f z = f x
  · simp only [traceWord,h,List.cons.injEq,true_and,mul_ite,← mul_assoc,Observe.mass,
      ite_true,mul_zero]
  have h' : (f z).val ≠ (f x).val := fun he => h (Fin.ext he)
  simp only [traceWord,List.cons.injEq,h',false_and,ite_false,mul_ite,← mul_assoc,
    Observe.mass,h,zero_mul,mul_zero,ite_self]

theorem cell_right {n : ℕ} (f : Y → Fin n) (k : Fin n → Dialogue X Y L u)
    (a : X → ℝ) (x : X) (y : Y) :
    cell (.right f k) p a x y = cell (k (f y)) p a x y := by simp [cell,traceWord]

def conditionalLoss (x : X) (y : Y) :=
  -log2 (cell c p (fun z => if g z = g x then 1 else 0) x y /
    cell c p (fun _ => 1) x y)

theorem conditional_left {n : ℕ} (f : X → Fin n) (k : Fin n → Dialogue X Y L u)
    (x : X) (y : Y) (hx : 0 < p.pmf x) :
    conditionalLoss (.left f k) p g x y =
      conditionalLoss (k (f x)) (Observe.posterior p f (f x)) g x y := by
  unfold conditionalLoss
  rw [cell_left,cell_left,mul_div_mul_left _ _ (hx.trans_le (Decode.side_lower p f x)).ne']

theorem conditional_end (l : L) (x : X) (y : Y) :
    conditionalLoss (.endAt l) p g x y = -log2 ((p.map g).pmf (g x)) := by
  simp [conditionalLoss,cell,traceWord,p.sum_one,ProbDist.map,mul_ite]
end Dialogue
open Lean in
run_cmd do
  for n in #[``Dialogue.traceWord, ``Dialogue.cell, ``Dialogue.cell_left, ``Dialogue.cell_right, ``Dialogue.conditionalLoss, ``Dialogue.conditional_left, ``Dialogue.conditional_end] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
