import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LeafCloud
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

namespace Protocol
variable {d : A → B → D → ℝ} {e : B → A → E → ℝ}
    {a : ProbDist A} {b : ProbDist B} {z : Point} {t : ℕ}

theorem tree_hull {u : List Bool} (h : Turns d e u a b z) :
    (a.pmf,b.pmf,z) ∈ convexHull ℝ (leaves d e) := by
  induction h with
  | leaf a b f g =>
    exact subset_convexHull ℝ (leaves d e) ⟨a,b,_,Turns.leaf a b f g,rfl⟩
  | @left a b l s z k ih =>
    exact combine s.w s.row (fun _ => b) z ih a b s.mean
      (fun y => by rw [← sum_mul,s.w.sum_one,one_mul])
  | @right a b l s z k ih =>
    exact combine s.w (fun _ => a) s.row z ih a b
      (fun x => by rw [← sum_mul,s.w.sum_one,one_mul]) s.mean

theorem public_hull (h : protocol d e t a b z) :
    (a.pmf,b.pmf,z) ∈ convexHull ℝ (leaves d e) := by
  obtain ⟨n,w,g,ht,rfl⟩ := h
  refine combine w (fun _ => a) (fun _ => b) g ?_ a b ?_ ?_
  · intro i
    obtain ⟨_,_,h⟩ := ht i
    exact tree_hull h
  · intro x
    rw [← sum_mul,w.sum_one,one_mul]
  · intro y
    rw [← sum_mul,w.sum_one,one_mul]
end Protocol
open Lean in
run_cmd do
  for n in #[``Protocol.tree_hull, ``Protocol.public_hull] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
