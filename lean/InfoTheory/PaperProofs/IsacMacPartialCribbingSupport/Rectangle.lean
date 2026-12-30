import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Dialogue
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

variable {L : Type} {u : List Bool}
namespace Dialogue

theorem observe_sum {n : ℕ} (p : ProbDist X) (f : X → Fin n)
    (G : Fin n → X → ℝ) :
    ∑ i, (p.map f).pmf i * ∑ x, (Observe.posterior p f i).pmf x * G i x =
      ∑ x, p.pmf x * G (f x) x := by
  simp only [mul_sum,← mul_assoc,Observe.mass,ite_mul,zero_mul]
  rw [sum_comm]
  simp

def average (p : ProbDist X) (q : ProbDist Y) (g : X → Y → ℝ) :=
  ∑ x, p.pmf x * ∑ y, q.pmf y * g x y

theorem interchange (p : ProbDist X) (q : ProbDist Y) (g : X → Y → ℝ) :
    average p q g = average q p (fun y x => g x y) := by
  simp only [average,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

/-- Conditional on a public path the two private records have product law.
The identity also covers paths of zero probability, without dividing by their mass. -/
theorem rectangle (c : Dialogue X Y L u) (p : ProbDist X) (q : ProbDist Y)
    (g : L → X → Y → ℝ) :
    expect (fun a b l => average a b (g l)) c p q =
      average p q (fun x y => g (label c x y) x y) := by
  induction c generalizing p q with
  | endAt l => simp [expect,label]
  | left f k ih =>
    rw [expect]
    simp_rw [ih,label]
    exact observe_sum p f fun i x => ∑ y, q.pmf y * g (label (k i) x y) x y
  | right f k ih =>
    rw [expect]
    simp_rw [ih,label]
    rw [interchange p q]
    refine Eq.trans (sum_congr rfl (fun i _ =>
      congrArg ((q.map f).pmf i * ·) (interchange _ _ _))) ?_
    exact observe_sum q f fun i y => ∑ x, p.pmf x * g (label (k i) x y) x y
end Dialogue
open Lean in
run_cmd do
  for n in #[``Dialogue.observe_sum, ``Dialogue.average, ``Dialogue.interchange, ``Dialogue.rectangle] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
