import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Raise
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set
namespace Xor

def stay (a : ProbDist Bool) : Split a where
  n := 1
  w := ProbDist.uniform
  row := fun _ => a
  mean _ := by simp [ProbDist.uniform]

theorem pad {a b : ProbDist Bool} {z : Point} (l : List Bool)
    (h : Turns andLoss andLoss [] a b z) : Turns andLoss andLoss l a b z := by
  induction l with
  | nil => exact h
  | cons s l ih =>
    have hm : mix (ProbDist.uniform (α := Fin 1)) (fun _ => z) = z := by
      simp [mix,ProbDist.uniform]
    rw [← hm]
    cases s
    · exact Turns.left (stay a) (z := fun _ => z) (fun _ => ih)
    exact Turns.right (stay b) (z := fun _ => z) (fun _ => ih)

theorem stop (l : List Bool) (u : Param) :
    Turns andLoss andLoss l (coin lo) (coin u) (0,binary u,0,0) := by
  apply pad
  let g := fun _ : Bool => (false,false)
  have h := Turns.leaf (d := andLoss) (e := andLoss) (coin lo) (coin u) g g
  rw [entropy_bit,entropy_bit] at h
  have hk : binary (prob (coin lo)) = 0 := by change binary 0 = 0; simp [binary]
  have hx : risk (coin lo) (coin u) andLoss g = 0 := by
    simp [risk,g,andLoss,coin,lo,ProbDist.bernoulli]
  have hy : risk (coin u) (coin lo) andLoss g = 0 := by
    simp [risk,g,andLoss,coin,lo,ProbDist.bernoulli]
  rw [hk,hx,hy] at h
  exact h

theorem finish :
    Turns andLoss andLoss [] (coin hi) (coin hi) (0,0,0,0) := by
  let g := fun _ : Bool => (true,true)
  have h := Turns.leaf (d := andLoss) (e := andLoss) (coin hi) (coin hi) g g
  rw [entropy_bit] at h
  have hk : binary (prob (coin hi)) = 0 := by change binary 1 = 0; simp [binary]
  have hx : risk (coin hi) (coin hi) andLoss g = 0 := by
    simp [risk,g,andLoss,coin,hi,ProbDist.bernoulli]
  rw [hk,hx] at h
  exact h

end Xor
open Lean in
run_cmd do
  for n in #[``Xor.pad, ``Xor.stop, ``Xor.finish] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
