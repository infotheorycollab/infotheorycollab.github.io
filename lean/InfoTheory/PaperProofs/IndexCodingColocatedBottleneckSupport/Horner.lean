import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Confusion
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.Input
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace RootGap
abbrev Coeff := SignedCode
abbrev Poly := List Coeff

def times (a b : Coeff) : Coeff :=
  (a.1*b.1+a.2*b.2,a.1*b.2+a.2*b.1)

theorem val_times (a b : Coeff) : (times a b).value = a.value*b.value := by
  simp only [times,SignedCode.value,Nat.cast_add,Nat.cast_mul]
  ring

/-- Coefficient lists are in ascending order. -/
def evalAt (P : Poly) (x : ℝ) := P.foldr (fun c v => (c.value:ℝ)+x*v) 0

@[simp] theorem eval_nil (x : ℝ) : evalAt [] x = 0 := rfl
@[simp] theorem eval_cons (c : Coeff) (P : Poly) (x : ℝ) :
    evalAt (c::P) x = c.value+x*evalAt P x := rfl

def carry (k : Coeff) (P : Poly) : Coeff × Poly :=
  P.foldr (fun c z => (c,c.add (times k z.1) :: z.2)) ((0,0),[])

def linear (k c : Coeff) (P : Poly) : Poly :=
  c.add (times k (carry k P).1) :: (carry k P).2

def shift (k : Coeff) (P : Poly) : Poly := P.foldr (linear k) []

theorem eval_linear (k c : Coeff) (P : Poly) (u : ℝ) :
    evalAt (linear k c P) u = c.value + (k.value+u)*evalAt P u := by
  induction P generalizing c with
  | nil => simp [linear,carry,times,SignedCode.value,SignedCode.add]
  | cons b P ih =>
    change evalAt (c.add (times k b) :: linear k b P) u = _
    rw [eval_cons,ih,eval_cons,SignedCode.value_add,val_times]
    push_cast
    ring

theorem eval_shift (k : Coeff) (P : Poly) (u : ℝ) :
    evalAt (shift k P) u = evalAt P (k.value+u) := by
  induction P with
  | nil => rfl
  | cons b P ih =>
    change evalAt (linear k b (shift k P)) u = _
    rw [eval_linear,ih,eval_cons]

end RootGap

open Lean in
run_cmd do
  for n in #[``RootGap.times, ``RootGap.val_times, ``RootGap.evalAt, ``RootGap.carry, ``RootGap.linear, ``RootGap.shift, ``RootGap.eval_linear, ``RootGap.eval_shift] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
