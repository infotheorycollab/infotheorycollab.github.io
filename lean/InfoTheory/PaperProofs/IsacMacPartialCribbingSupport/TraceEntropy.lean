import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.TraceWord
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Dialogue
variable {X Y L K : Type} [Fintype X] [Fintype Y] [Fintype K] {u : List Bool}

theorem conditional_right {n : ℕ} (f : Y → Fin n) (k : Fin n → Dialogue X Y L u)
    (p : ProbDist X) (g : X → K) (x : X) (y : Y) :
    conditionalLoss (.right f k) p g x y = conditionalLoss (k (f y)) p g x y := by
  unfold conditionalLoss
  rw [cell_right,cell_right]

theorem trace_entropy (c : Dialogue X Y L u) (p : ProbDist X) (q : ProbDist Y) (g : X → K) :
    expect (fun a _ _ => shannonEntropy (a.map g)) c p q =
      average p q (conditionalLoss c p g) := by
  induction c generalizing p q with
  | endAt l =>
    simp only [expect,average,conditional_end,← sum_mul,q.sum_one,one_mul]
    rw [← project_mean p g (fun i => -log2 ((p.map g).pmf i))]
    simp only [mul_neg,sum_neg_distrib,Decode.entropy_log,neg_neg]
  | left f k ih =>
    rw [expect]
    simp_rw [ih]
    unfold average
    rw [observe_sum p f (fun i x => ∑ y, q.pmf y *
      conditionalLoss (k i) (Observe.posterior p f i) g x y)]
    refine sum_congr rfl fun x _ => ?_
    rcases (p.nonneg x).eq_or_lt with hx|hx
    · rw [← hx,zero_mul,zero_mul]
    simp_rw [conditional_left p g f k x _ hx]
  | right f k ih =>
    rw [expect]
    simp_rw [ih]
    rw [interchange p q]
    refine Eq.trans (sum_congr rfl (fun i _ =>
      congrArg ((q.map f).pmf i * ·) (interchange _ _ _))) ?_
    simp only [conditional_right]
    exact observe_sum q f fun i y => ∑ x, p.pmf x * conditionalLoss (k i) p g x y
end Dialogue
open Lean in
run_cmd do
  for n in #[``Dialogue.conditional_right, ``Dialogue.trace_entropy] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
