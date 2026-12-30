import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Mirror
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Cancel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
namespace Dialogue
variable {X Y L K : Type} [Fintype X] [Fintype Y] [Fintype K] {u : List Bool}

/-- All messages originating at the first terminal. With full cribbing
these are the physical input word followed by the common description. -/
def sent : {s : List Bool} → Dialogue X Y L s → X → Y → List ℕ
  | _,.endAt _,_,_ => []
  | _,.left f k,x,y => (f x).val :: sent (k (f x)) x y
  | _,.right f k,x,y => sent (k (f y)) x y

theorem sent_iff (c : Dialogue X Y L u) (x z : X) (y : Y) :
    sent c z y = sent c x y ↔ traceWord c z y = traceWord c x y := by
  induction c with
  | endAt => simp [sent,traceWord]
  | right f k ih => simp [sent,traceWord,ih]
  | left f k ih =>
    by_cases h : f z = f x
    · simp [sent,traceWord,h,ih]
    have hn : (f z).val ≠ (f x).val := fun e => h (Fin.ext e)
    simp [sent,traceWord,hn]

/-- Log loss of the posterior of g(X) given Y and the observed word v(X,Y).
The independent private records have priors p and q. -/
def uncertainty {Z : Type} (p : ProbDist X) (q : ProbDist Y) (v : X → Y → Z) (g : X → K) :=
  average p q fun x y =>
    -log2 ((∑ z, if v z y = v x y then p.pmf z * (if g z = g x then 1 else 0) else 0) /
      ∑ z, if v z y = v x y then p.pmf z else 0)

theorem sent_entropy (c : Dialogue X Y L u) (p : ProbDist X) (q : ProbDist Y) (g : X → K) :
    uncertainty p q c.sent g =
      expect (fun a _ _ => shannonEntropy (a.map g)) c p q := by
  rw [trace_entropy]
  simp only [average,uncertainty,conditionalLoss,cell,sent_iff,mul_one]

def disclosure (c : Dialogue X Y L u) (p : ProbDist X) (q : ProbDist Y) (g : X → K) :=
  shannonEntropy (p.map g) - uncertainty p q c.sent g

end Dialogue
namespace Xor.Frame
open Dialogue
variable {n : ℕ} {K : Type} [Fintype K] (F : Frame n)

theorem first_debit (f : F.M → K) :
    disclosure F.c F.left F.right (Prod.map id f) = F.spent₁ f := by
  rw [disclosure,sent_entropy]
  rfl

theorem second_debit (g : F.N → K) :
    disclosure F.c.mirror F.right F.left (Prod.map id g) = F.spent₂ g := by
  rw [disclosure,sent_entropy,mirror_expect]
  rfl
end Xor.Frame
open Lean in
run_cmd do
  for n in #[``Dialogue.sent, ``Dialogue.sent_iff, ``Dialogue.uncertainty, ``Dialogue.sent_entropy, ``Dialogue.disclosure, ``Xor.Frame.first_debit, ``Xor.Frame.second_debit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
