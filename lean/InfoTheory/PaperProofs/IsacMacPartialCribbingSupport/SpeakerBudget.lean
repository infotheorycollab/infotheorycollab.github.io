import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.RecordLaw
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

namespace Dialogue
open Record
variable {M N L : Type} [Fintype M] [Fintype N] {n : ℕ} {u : List Bool}
variable (c : Dialogue (Record M A n) (Record N B n) L u)

theorem speaker1 (a : ProbDist A) (b : ProbDist B) (m : ProbDist M) (k : ProbDist N) :
    let p := source a n m
    let q := source b n k
    shannonEntropy m - expect (fun x y _ => privateEntropy x) c p q +
      (n * shannonEntropy a -
        ∑ j : Fin n, expect (fun x y _ => shannonEntropy (x.map (symbol j))) c p q)
      ≤ charge false c p q := by
  intro p q
  have hb := budget false c p q
  simp only [Bool.false_eq_true,↓reduceIte] at hb
  have hr := expect_le c p q
    (F:=fun x y _ => shannonEntropy x)
    (G:=fun x y _ => privateEntropy x + ∑ j : Fin n, shannonEntropy (x.map (symbol j)))
    (fun x y _ => Record.residual x)
  rw [expect_add,expect_sum c p q (fun j x y _ => shannonEntropy (x.map (symbol j)))] at hr
  have hp : shannonEntropy p = n * shannonEntropy a + shannonEntropy m := prior _ _
  linarith only [hb,hr,hp]

theorem speaker2 (a : ProbDist A) (b : ProbDist B) (m : ProbDist M) (k : ProbDist N) :
    let p := source a n m
    let q := source b n k
    shannonEntropy k - expect (fun x y _ => privateEntropy y) c p q +
      (n * shannonEntropy b -
        ∑ j : Fin n, expect (fun x y _ => shannonEntropy (y.map (symbol j))) c p q)
      ≤ charge true c p q := by
  intro p q
  have hb := budget true c p q
  simp only [Bool.false_eq_true,↓reduceIte] at hb
  have hr := expect_le c p q
    (F:=fun x y _ => shannonEntropy y)
    (G:=fun x y _ => privateEntropy y + ∑ j : Fin n, shannonEntropy (y.map (symbol j)))
    (fun x y _ => Record.residual y)
  rw [expect_add,expect_sum c p q (fun j x y _ => shannonEntropy (y.map (symbol j)))] at hr
  have hp : shannonEntropy q = n * shannonEntropy b + shannonEntropy k := prior _ _
  linarith only [hb,hr,hp]
end Dialogue
open Lean in
run_cmd do
  for n in #[``Dialogue.speaker1, ``Dialogue.speaker2] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
