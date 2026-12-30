import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Fork
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
namespace Dialogue
variable {A B I : Type} [Fintype A] [Fintype B]
    (p : ProbDist A) (q : ProbDist B)

theorem average_le {f g : A → B → ℝ} (h : ∀ x y, f x y ≤ g x y) :
    average p q f ≤ average p q g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h x y) (q.nonneg y)) (p.nonneg x)

theorem average_sum (s : Finset I) (f : I → A → B → ℝ) :
    average p q (fun x y => ∑ i ∈ s, f i x y) = ∑ i ∈ s, average p q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [average]
  | @insert i s hi ih =>
    simp only [sum_insert hi,average_add,ih]

theorem average_scale (c : ℝ) (f : A → B → ℝ) :
    average p q (fun x y => c * f x y) = c * average p q f := by
  simp only [average,mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
end Dialogue
open Lean in
run_cmd do
  for n in #[``Dialogue.average_le, ``Dialogue.average_sum, ``Dialogue.average_scale] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
