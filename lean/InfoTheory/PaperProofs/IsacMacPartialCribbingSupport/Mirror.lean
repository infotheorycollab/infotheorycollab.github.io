import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.TraceEntropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Dialogue
variable {X Y L K : Type} [Fintype X] [Fintype Y] [Fintype K] {u : List Bool}

def mirror : {s : List Bool} → Dialogue X Y L s → Dialogue Y X L (s.map Bool.not)
  | _,.endAt l => .endAt l
  | _,.left f k => .right f (fun i => mirror (k i))
  | _,.right f k => .left f (fun i => mirror (k i))

theorem mirror_word (c : Dialogue X Y L u) (x : X) (y : Y) :
    traceWord c.mirror y x = traceWord c x y := by
  induction c <;> simp_all [mirror,traceWord]

theorem mirror_expect (c : Dialogue X Y L u) (p : ProbDist X) (q : ProbDist Y)
    (F : ProbDist Y → ProbDist X → L → ℝ) :
    expect F c.mirror q p = expect (fun a b => F b a) c p q := by
  induction c generalizing p q <;> simp_all [mirror,expect]

theorem trace_right (c : Dialogue X Y L u) (p : ProbDist X) (q : ProbDist Y) (g : Y → K) :
    expect (fun _ b _ => shannonEntropy (b.map g)) c p q =
      average q p (conditionalLoss c.mirror q g) := by
  rw [← trace_entropy,mirror_expect]
end Dialogue
open Lean in
run_cmd do
  for n in #[``Dialogue.mirror, ``Dialogue.mirror_word, ``Dialogue.mirror_expect, ``Dialogue.trace_right] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
