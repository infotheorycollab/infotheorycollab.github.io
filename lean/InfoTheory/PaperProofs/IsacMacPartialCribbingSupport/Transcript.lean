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

theorem evaluate_run (c : Dialogue X Y L u) (p : ProbDist X) (q : ProbDist Y)
    (F : ProbDist X → ProbDist Y → L → Point) :
    Conversation.evaluate F (run c p q) =
    (expect (fun a b l => (F a b l).1) c p q,
     expect (fun a b l => (F a b l).2.1) c p q,
     expect (fun a b l => (F a b l).2.2.1) c p q,
     expect (fun a b l => (F a b l).2.2.2) c p q) := by
  induction c generalizing p q with
  | endAt l => simp [run,Conversation.evaluate,expect]
  | left f k ih =>
    ext <;> simp [run,Conversation.evaluate,expect,ih,mix,Observe.split,
      Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd]
  | right f k ih =>
    ext <;> simp [run,Conversation.evaluate,expect,ih,mix,Observe.split,
      Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd]

theorem risk_avg (p : ProbDist X) (q : ProbDist Y) (d : X → Y → D → ℝ) (r : X → D) :
    risk p q d r = average p q (fun x y => d x y (r x)) := by
  simp only [risk,average,mul_sum,mul_assoc]

theorem coordinate [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]
    (c : Dialogue X Y L u) (p : ProbDist X) (q : ProbDist Y)
    (f : X → A) (g : Y → B) (d : A → B → D → ℝ) (e : B → A → E → ℝ)
    (r : L → X → D) (s : L → Y → E) :
    ∃ z, Turns d e u (p.map f) (q.map g) z ∧
      z.1 = expect (fun a _ _ => shannonEntropy (a.map f)) c p q ∧
      z.2.1 = expect (fun _ b _ => shannonEntropy (b.map g)) c p q ∧
      z.2.2.1 ≤ average p q (fun x y => d (f x) (g y) (r (label c x y) x)) ∧
      z.2.2.2 ≤ average p q (fun x y => e (g y) (f x) (s (label c x y) y)) := by
  obtain ⟨z,hz,h⟩ := Conversation.simulate (run c p q) f g d e r s
  rw [evaluate_run] at h
  refine ⟨z,hz,h.1,h.2.1,h.2.2.1.trans_eq ?_,h.2.2.2.trans_eq ?_⟩
  · simp only [Conversation.projected,risk_avg]
    exact rectangle c p q (fun l x y => d (f x) (g y) (r l x))
  · simp only [Conversation.projected,risk_avg]
    have he (a : ProbDist X) (b : ProbDist Y) (l : L) :
        average b a (fun y x => e (g y) (f x) (s l y)) =
        average a b (fun x y => e (g y) (f x) (s l y)) := interchange _ _ _
    simp_rw [he]
    exact rectangle c p q (fun l x y => e (g y) (f x) (s l y))
end Dialogue
open Lean in
run_cmd do
  for n in #[``Dialogue.evaluate_run, ``Dialogue.risk_avg, ``Dialogue.coordinate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
