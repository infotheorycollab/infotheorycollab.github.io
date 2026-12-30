import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Rectangle
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

variable {L : Type} {u : List Bool}
namespace Dialogue

variable (c : Dialogue X Y L u) (p : ProbDist X) (q : ProbDist Y)

theorem expect_le {F G : ProbDist X → ProbDist Y → L → ℝ}
    (h : ∀ a b l, F a b l ≤ G a b l) :
    expect F c p q ≤ expect G c p q := by
  induction c generalizing p q with
  | endAt l => exact h _ _ _
  | left f k ih =>
    rw [expect,expect]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i _ _) ((p.map f).nonneg i)
  | right g k ih =>
    rw [expect,expect]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i _ _) ((q.map g).nonneg i)

theorem expect_add (F G : ProbDist X → ProbDist Y → L → ℝ) :
    expect (fun a b l => F a b l + G a b l) c p q =
      expect F c p q + expect G c p q := by
  induction c generalizing p q with
  | endAt l => rfl
  | left f k ih => simp only [expect,ih,mul_add,sum_add_distrib]
  | right g k ih => simp only [expect,ih,mul_add,sum_add_distrib]

theorem expect_sum {I : Type} [Fintype I] (F : I → ProbDist X → ProbDist Y → L → ℝ) :
    expect (fun a b l => ∑ i, F i a b l) c p q =
      ∑ i, expect (F i) c p q := by
  induction c generalizing p q with
  | endAt l => rfl
  | left f k ih =>
    simp only [expect,ih,mul_sum]
    rw [sum_comm]
  | right g k ih =>
    simp only [expect,ih,mul_sum]
    rw [sum_comm]
end Dialogue
open Lean in
run_cmd do
  for n in #[``Dialogue.expect_le, ``Dialogue.expect_add, ``Dialogue.expect_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
