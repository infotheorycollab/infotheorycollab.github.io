import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.PublicIndex
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.SpeakerBudget
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Affordable
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Dialogue Record
open scoped Classical
namespace Xor
/-- Conditional on the public auxiliaries, each private record consists of
the state word and a private draw (strategy and random compression table).
The final two symbols expose the common descriptions. -/
structure Frame (n : ℕ) where
  M : Type
  N : Type
  L : Type
  [fm : Fintype M]
  [fn : Fintype N]
  m : ProbDist M
  q : ProbDist N
  u : List Bool
  len : u.length = 2*n+2
  c : Dialogue (Record M Bool n) (Record N Bool n) L u
  r : Fin n → L → Record M Bool n → Bool × Bool
  s : Fin n → L → Record N Bool n → Bool × Bool

namespace Frame
attribute [instance] fm fn
variable {n : ℕ} (F : Frame n)

def left := source fair n F.m
def right := source fair n F.q

def loss₁ := (∑ i, average F.left F.right (fun x y =>
    andLoss (x.1 i) (y.1 i) (F.r i (label F.c x y) x))) / n
def loss₂ := (∑ i, average F.left F.right (fun x y =>
    andLoss (y.1 i) (x.1 i) (F.s i (label F.c x y) y))) / n

def residual₁ := expect (fun x _ _ => privateEntropy x) F.c F.left F.right
def residual₂ := expect (fun _ y _ => privateEntropy y) F.c F.left F.right
def debit₁ := charge false F.c F.left F.right
def debit₂ := charge true F.c F.left F.right

def available₁ := ((n:ℝ) - F.debit₁ + shannonEntropy F.m - F.residual₁) / n
def available₂ := ((n:ℝ) - F.debit₂ + shannonEntropy F.q - F.residual₂) / n

theorem project [NeZero n] :
    ∃ z, protocol andLoss andLoss (2*n+2) fair fair z ∧
      F.available₁ ≤ z.1 ∧ F.available₂ ≤ z.2.1 ∧
      z.2.2.1 ≤ F.loss₁ ∧ z.2.2.2 ≤ F.loss₂ := by
  obtain ⟨z,hz,hx,hy,hd,he⟩ := random_coordinate F.c fair fair F.m F.q andLoss andLoss F.r F.s
  rw [F.len] at hz
  have a := speaker1 F.c fair fair F.m F.q
  have b := speaker2 F.c fair fair F.m F.q
  simp only [fair_entropy,mul_one] at a b
  refine ⟨z,hz,?_,?_,hd,he⟩
  · rw [hx]
    unfold available₁ debit₁ residual₁ left right
    exact div_le_div_of_nonneg_right (by linarith only [a]) (by positivity)
  · rw [hy]
    unfold available₂ debit₂ residual₂ left right
    exact div_le_div_of_nonneg_right (by linarith only [b]) (by positivity)
end Frame
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.Frame.left, ``Xor.Frame.right, ``Xor.Frame.loss₁, ``Xor.Frame.loss₂, ``Xor.Frame.residual₁, ``Xor.Frame.residual₂, ``Xor.Frame.debit₁, ``Xor.Frame.debit₂, ``Xor.Frame.available₁, ``Xor.Frame.available₂, ``Xor.Frame.project] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
