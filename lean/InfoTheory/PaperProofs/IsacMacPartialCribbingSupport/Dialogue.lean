import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Observe
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

/-- An alternating transcript tree with a fixed schedule. Each emitted symbol
depends only on the preceding transcript and the speaking terminal's record. -/
inductive Dialogue (X Y L : Type) : List Bool → Type where
  | endAt (l : L) : Dialogue X Y L []
  | left {u : List Bool} {n : ℕ} (f : X → Fin n) (k : Fin n → Dialogue X Y L u) :
      Dialogue X Y L (false :: u)
  | right {u : List Bool} {n : ℕ} (g : Y → Fin n) (k : Fin n → Dialogue X Y L u) :
      Dialogue X Y L (true :: u)

variable {L : Type} {u : List Bool}
namespace Dialogue

def label : {s : List Bool} → Dialogue X Y L s → X → Y → L
  | _,.endAt l,_,_ => l
  | _,.left f k,x,y => label (k (f x)) x y
  | _,.right g k,x,y => label (k (g y)) x y

def run : {s : List Bool} → Dialogue X Y L s →
    (p : ProbDist X) → (q : ProbDist Y) → Conversation X Y L s p q
  | _,.endAt l,p,q => .stop p q l
  | _,.left f k,p,q => .left (Observe.split p f)
      (fun i => run (k i) (Observe.posterior p f i) q)
  | _,.right g k,p,q => .right (Observe.split q g)
      (fun i => run (k i) p (Observe.posterior q g i))

def expect (F : ProbDist X → ProbDist Y → L → ℝ) :
    {s : List Bool} → Dialogue X Y L s → ProbDist X → ProbDist Y → ℝ
  | _,.endAt l,p,q => F p q l
  | _,.left f k,p,q => ∑ i, (p.map f).pmf i * expect F (k i) (Observe.posterior p f i) q
  | _,.right g k,p,q => ∑ i, (q.map g).pmf i * expect F (k i) p (Observe.posterior q g i)

def charge (b : Bool) :
    {s : List Bool} → Dialogue X Y L s → ProbDist X → ProbDist Y → ℝ
  | _,.endAt _,_,_ => 0
  | _,.left f k,p,q => (if b then 0 else shannonEntropy (p.map f)) +
      ∑ i, (p.map f).pmf i * charge b (k i) (Observe.posterior p f i) q
  | _,.right g k,p,q => (if b then shannonEntropy (q.map g) else 0) +
      ∑ i, (q.map g).pmf i * charge b (k i) p (Observe.posterior q g i)

theorem budget (b : Bool) (c : Dialogue X Y L u) (p : ProbDist X) (q : ProbDist Y) :
    charge b c p q + expect (fun a d _ => if b then shannonEntropy d else shannonEntropy a) c p q =
      if b then shannonEntropy q else shannonEntropy p := by
  induction c generalizing p q with
  | endAt l => simp [charge,expect]
  | left f k ih =>
    rw [charge,expect,add_assoc,← sum_add_distrib]
    simp_rw [← mul_add,ih]
    cases b
    · exact (Observe.chain p f).symm
    · simp [← sum_mul,ProbDist.sum_one]
  | right g k ih =>
    rw [charge,expect,add_assoc,← sum_add_distrib]
    simp_rw [← mul_add,ih]
    cases b
    · simp [← sum_mul,ProbDist.sum_one]
    · exact (Observe.chain q g).symm
end Dialogue
open Lean in
run_cmd do
  for n in #[``Dialogue.label, ``Dialogue.run, ``Dialogue.expect, ``Dialogue.charge, ``Dialogue.budget] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
