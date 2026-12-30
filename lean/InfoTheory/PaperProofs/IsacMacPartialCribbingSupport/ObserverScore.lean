import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.CrossEntropy
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LeafSupport
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Dialogue Record Known.Operational Bridge
open scoped Classical
namespace Xor
variable {M N L K : Type} [Fintype M] [Fintype N] [Fintype K] {n : ℕ}

/-- Observer knows the transcript, the opposite private record and the
state word. It can therefore compute the receiver's output and the
opposite private description, even if the receiver sees less. -/
abbrev Observer (N L K : Type) [Fintype K] (n : ℕ) :=
  L → Record N Bool n → (Fin n → Bool) → ProbDist K

def logLoss (f : M → K) (Q : Observer N L K n) (l : L)
    (x : Record M Bool n) (y : Record N Bool n) :=
  -log2 ((Q l y x.1).pmf (f x.2))

theorem leaf_score (p : ProbDist (Record M Bool n)) (q : ProbDist (Record N Bool n))
    (f : M → K) (Q : Observer N L K n) (l : L)
    (h : ∀ x y, 0 < p.pmf x → 0 < q.pmf y → 0 < (Q l y x.1).pmf (f x.2)) :
    privateEntropy (keep f p) ≤ average p q (logLoss f Q l) := by
  rw [interchange]
  have hm : (keep f p).fst = p.map Prod.fst := by
    rw [← map_fst_eq_fst,keep,map_comp_eq]
    rfl
  rw [privateEntropy,condEntropy,shannonEntropy_swap,snd_map_swap,hm]
  unfold average
  conv_lhs => rw [← one_mul (_ - _),← q.sum_one,sum_mul]
  refine sum_le_sum fun y _ => ?_
  rcases (q.nonneg y).eq_or_lt with hy|hy
  · simp [← hy]
  apply mul_le_mul_of_nonneg_left _ hy.le
  exact conditional_score p Prod.fst (fun x => f x.2) (Q l y) (fun x hx => h x y hx hy)

namespace Frame
variable (F : Frame n)

def gain₁ (f : F.M → K) (Q : Observer F.N F.L K n) :=
  shannonEntropy (F.m.map f) -
    average F.left F.right (fun x y => logLoss f Q (label F.c x y) x y)

def gain₂ (g : F.N → K) (Q : Observer F.M F.L K n) :=
  shannonEntropy (F.q.map g) -
    average F.left F.right (fun x y => logLoss g Q (label F.c x y) y x)

theorem gain₁_le (f : F.M → K) (Q : Observer F.N F.L K n)
    (h : ∀ x y, 0 < F.left.pmf x → 0 < F.right.pmf y →
      0 < (Q (label F.c x y) y x.1).pmf (f x.2)) : F.gain₁ f Q ≤ F.revealed₁ f := by
  unfold gain₁ revealed₁
  apply sub_le_sub_left
  rw [← rectangle F.c F.left F.right (logLoss f Q)]
  exact expect_on F.c F.left F.right (fun l x y => 0 < (Q l y x.1).pmf (f x.2)) h
    (fun p q l hl => leaf_score p q f Q l hl)

theorem gain₂_le (g : F.N → K) (Q : Observer F.M F.L K n)
    (h : ∀ x y, 0 < F.left.pmf x → 0 < F.right.pmf y →
      0 < (Q (label F.c x y) x y.1).pmf (g y.2)) : F.gain₂ g Q ≤ F.revealed₂ g := by
  unfold gain₂ revealed₂
  apply sub_le_sub_left
  rw [← rectangle F.c F.left F.right (fun l x y => logLoss g Q l y x)]
  refine expect_on F.c F.left F.right (fun l x y => 0 < (Q l x y.1).pmf (g y.2)) h ?_
  intro p q l hl
  rw [interchange]
  exact leaf_score q p g Q l (fun y x hy hx => hl x y hx hy)
end Frame
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.Observer, ``Xor.logLoss, ``Xor.leaf_score, ``Xor.Frame.gain₁, ``Xor.Frame.gain₂, ``Xor.Frame.gain₁_le, ``Xor.Frame.gain₂_le] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
